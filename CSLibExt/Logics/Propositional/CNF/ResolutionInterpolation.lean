/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.ResolutionProof

/-!
# Interpolants from resolution refutations

McMillan's construction labels an existing resolution proof in topological order, using the parent
indices of the proof to share labels. An input from the left CNF is labelled by the disjunction of
its common literals; any other input is labelled true. Resolving on a left-only variable combines
the two parent labels by disjunction, and any other resolution combines them by conjunction.

See K. L. McMillan, [Interpolation and SAT-based model checking][mcmillan], section 2,
Definition 2 and Theorem 2. The circuit uses the repository's checked, list-labelled resolution
proofs, so the construction does not need a separate resolution rule or a new CNF syntax.

[mcmillan]: https://doi.org/10.1007/978-3-540-45069-6_1
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF.ResolutionInterpolation

/-- A gate of the interpolation circuit. A literal row is a disjunction, including false for the
empty row. A binary gate refers to the positions of its two inputs. -/
inductive Gate where
  /-- The constant true, used for input clauses not drawn from the left formula. -/
  | top
  /-- The disjunction of a row of signed input variables. -/
  | literalRow (literals : CNFClause)
  /-- Disjunction of two earlier gates. -/
  | disj (left right : Nat)
  /-- Conjunction of two earlier gates. -/
  | conj (left right : Nat)
  deriving DecidableEq, Repr

/-- An array of gates. References count positions from zero. The intended output of a nonempty
circuit is its last gate. -/
abbrev Circuit := Array Gate

namespace Gate

/-- A gate occupies one slot; a literal row additionally stores its literal occurrences. Each
binary gate stores two indices, regardless of the size of the subcircuits they refer to. -/
def size : Gate → Nat
  | .literalRow c => 1 + c.length
  | _ => 1

end Gate

namespace Circuit

/-- Evaluate one indexed gate. Missing gates and non-backward binary references evaluate to false.
In a circuit of a checked proof, each reference of a binary gate is to an earlier gate. -/
def evalAt (c : Circuit) (a : Nat → Bool) (i : Nat) : Bool :=
  match c[i]? with
  | none => false
  | some .top => true
  | some (.literalRow ls) => ls.any (fun l => a l.1 == l.2)
  | some (.disj j k) =>
      if j < i ∧ k < i then evalAt c a j || evalAt c a k else false
  | some (.conj j k) =>
      if j < i ∧ k < i then evalAt c a j && evalAt c a k else false
termination_by i

/-- Evaluate the final gate; the empty circuit evaluates to false. The recursive semantics does
not prescribe a memoized circuit evaluator. -/
def eval (c : Circuit) (a : Nat → Bool) : Bool := c.evalAt a (c.size - 1)

/-- Number of gate slots and stored literal occurrences in the circuit. -/
def storageSize (c : Circuit) : Nat := (c.toList.map Gate.size).sum

/-- Variable names used anywhere in the circuit, including in gates shared by several parents. -/
def inputVars (c : Circuit) : Finset Nat :=
  c.toList.foldr (fun g vars => match g with
    | .literalRow ls => ls.vars ∪ vars
    | _ => vars) ∅

end Circuit

/-- The left membership, common-variable and left-only tests determine the label of a proof step.
Separating these tables from the gate construction makes the cost of classification explicit. -/
def gateOf (isLeft : CNFClause → Bool) (common leftOnly : Nat → Bool) : ResolutionStep → Gate
  | .leaf c => if isLeft c then .literalRow (c.filter (fun l => common l.1)) else .top
  | .resolve x j k _ => if leftOnly x then .disj j k else .conj j k

/-- Label the proof in its original order. Binary gates point directly to the two indices in
the proof, instead of inserting copies of the parent circuits. -/
def extractWith (isLeft : CNFClause → Bool) (common leftOnly : Nat → Bool)
    (p : ResolutionProof) : Circuit :=
  p.map (gateOf isLeft common leftOnly)

/-- Extract the circuit with the left-clause membership and variable classifications determined by
`A` and `B`. The variable supports of the two input CNFs are computed once. -/
def extract (A B : CNF) (p : ResolutionProof) : Circuit :=
  let a := A.vars
  let b := B.vars
  extractWith (fun c => decide (c ∈ A))
    (fun x => decide (x ∈ a ∧ x ∈ b)) (fun x => decide (x ∈ a ∧ x ∉ b)) p

@[simp] theorem size_extractWith (isLeft : CNFClause → Bool) (common leftOnly : Nat → Bool)
    (p : ResolutionProof) : (extractWith isLeft common leftOnly p).size = p.size := by
  simp [extractWith]

@[simp] theorem size_extract (A B : CNF) (p : ResolutionProof) :
    (extract A B p).size = p.size := by
  simp [extract]

private theorem gateOf_size_le (isLeft : CNFClause → Bool) (common leftOnly : Nat → Bool)
    (s : ResolutionStep) : (gateOf isLeft common leftOnly s).size ≤ 1 + s.clause.length := by
  cases s with
  | leaf c =>
    simp only [gateOf, ResolutionStep.clause]
    split <;> simp [Gate.size, List.length_filter_le]
  | resolve x j k c =>
    simp only [gateOf, ResolutionStep.clause]
    split <;> simp [Gate.size]

/-- With occurrences counted in the original clause rows, the circuit stores at most one gate
slot per proof step plus at most one input occurrence for each original literal occurrence. -/
theorem storageSize_extractWith (isLeft : CNFClause → Bool) (common leftOnly : Nat → Bool)
    (p : ResolutionProof) :
    (extractWith isLeft common leftOnly p).storageSize ≤
      p.size + (p.toList.map (fun s => s.clause.length)).sum := by
  simp only [extractWith, Circuit.storageSize, Array.toList_map, List.map_map,
    ← Array.length_toList]
  generalize p.toList = steps
  induction steps with
  | nil => simp
  | cons step steps ih =>
    have h := gateOf_size_le isLeft common leftOnly step
    simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply] at *
    omega

/-- The circuit for `A` and `B` has at most `N + L` gate slots and literal occurrences, where
`N` is the number of proof steps and `L` the sum of the stored clause lengths. -/
theorem storageSize_extract (A B : CNF) (p : ResolutionProof) :
    (extract A B p).storageSize ≤ p.size + (p.toList.map (fun s => s.clause.length)).sum :=
  storageSize_extractWith _ _ _ _

/-- Label-construction cost in the unit-cost lookup model: one visit to each step (including its
left-membership or pivot test), plus one visit to each literal in a left input clause (including its
common-variable test). This counts the traversal, not the cost of building or querying the lookup
structures. In particular, the convenience wrapper `extract` uses list membership and need not
have constant-time lookups. -/
def extractionVisits (isLeft : CNFClause → Bool) (p : ResolutionProof) : Nat :=
  (p.toList.map fun s => match s with
    | .leaf c => if isLeft c then 1 + c.length else 1
    | .resolve _ _ _ _ => 1).sum

/-- In the lookup model, label construction visits at most `N + L` steps and literals. This
counts shared construction, not evaluation or unfolding the circuit as a formula tree. -/
theorem extractionVisits_le (isLeft : CNFClause → Bool) (p : ResolutionProof) :
    extractionVisits isLeft p ≤ p.size + (p.toList.map (fun s => s.clause.length)).sum := by
  simp only [extractionVisits, ← Array.length_toList]
  generalize p.toList = steps
  induction steps with
  | nil => simp
  | cons s ss ih =>
    simp only [ResolutionStep.clause] at ih
    cases s with
    | leaf c =>
      by_cases h : isLeft c = true
      · simp only [List.map_cons, List.sum_cons, List.length_cons, ResolutionStep.clause,
          ite_eq_left h]
        omega
      · simp only [List.map_cons, List.sum_cons, List.length_cons, ResolutionStep.clause,
          ite_eq_right h]
        omega
    | resolve x j k c =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ResolutionStep.clause]
      omega

private def LeftOnly (A B : CNF) (x : Nat) : Prop := x ∈ A.vars ∧ x ∉ B.vars

private def PartSat (a : Nat → Bool) (keep : Nat → Prop) (c : CNFClause) : Prop :=
  ∃ l ∈ c, keep l.1 ∧ CNFLiteral.Satisfies a l

private theorem var_mem_of_literal {F : CNF} {c : CNFClause} {l : Nat × Bool}
    (hc : c ∈ F) (hl : l ∈ c) : l.1 ∈ F.vars :=
  CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩

private theorem partSat_resolvent {a : Nat → Bool} {keep : Nat → Prop} {x : Nat}
    {c d : CNFClause} (hc : PartSat a keep c) (hd : PartSat a keep d) :
    PartSat a keep (CNFClause.resolvent x c d) := by
  obtain ⟨l, hcl, hl, hvl⟩ := hc
  obtain ⟨m, hdm, hm, hvm⟩ := hd
  by_cases h : l = (x, true)
  · by_cases h' : m = (x, false)
    · subst l; subst m
      simp only [CNFLiteral.satisfies_def] at hvl hvm
      exact False.elim (Bool.noConfusion (hvl.symm.trans hvm))
    · exact ⟨m, CNFClause.mem_resolvent.mpr (.inr ⟨hdm, h'⟩), hm, hvm⟩
  · exact ⟨l, CNFClause.mem_resolvent.mpr (.inl ⟨hcl, h⟩), hl, hvl⟩

private theorem partSat_resolvent_left {a : Nat → Bool} {keep : Nat → Prop} {x : Nat}
    {c d : CNFClause} (hx : ¬ keep x) (hc : PartSat a keep c) :
    PartSat a keep (CNFClause.resolvent x c d) := by
  obtain ⟨l, hcl, hl, hvl⟩ := hc
  refine ⟨l, CNFClause.mem_resolvent.mpr (.inl ⟨hcl, ?_⟩), hl, hvl⟩
  rintro rfl
  exact hx hl

private theorem partSat_resolvent_right {a : Nat → Bool} {keep : Nat → Prop} {x : Nat}
    {c d : CNFClause} (hx : ¬ keep x) (hd : PartSat a keep d) :
    PartSat a keep (CNFClause.resolvent x c d) := by
  obtain ⟨l, hdl, hl, hvl⟩ := hd
  refine ⟨l, CNFClause.mem_resolvent.mpr (.inr ⟨hdl, ?_⟩), hl, hvl⟩
  rintro rfl
  exact hx hl

private theorem partSat_or {a : Nat → Bool} {keep : Nat → Prop} {x : Nat}
    {c d : CNFClause} {U V : Prop} (hc : U ∨ PartSat a keep c) (hd : V ∨ PartSat a keep d) :
    (U ∨ V) ∨ PartSat a keep (CNFClause.resolvent x c d) := by
  rcases hc with h | hc
  · exact .inl (.inl h)
  rcases hd with h | hd
  · exact .inl (.inr h)
  exact .inr (partSat_resolvent hc hd)

private theorem partSat_and {a : Nat → Bool} {keep : Nat → Prop} {x : Nat}
    {c d : CNFClause} {U V : Prop} (hx : ¬ keep x)
    (hc : U ∨ PartSat a keep c) (hd : V ∨ PartSat a keep d) :
    (U ∧ V) ∨ PartSat a keep (CNFClause.resolvent x c d) := by
  rcases hc with h | hc
  · rcases hd with h' | hd
    · exact .inl ⟨h, h'⟩
    · exact .inr (partSat_resolvent_right hx hd)
  · exact .inr (partSat_resolvent_left hx hc)

private theorem evalAt_extract_leaf {A B : CNF} {p : ResolutionProof} {a : Nat → Bool}
    {i : Nat} {c : CNFClause} (hs : p[i]? = some (.leaf c)) :
    (extract A B p).evalAt a i = if c ∈ A then
      (c.filter (fun l => decide (l.1 ∈ A.vars ∧ l.1 ∈ B.vars))).any (fun l => a l.1 == l.2)
      else true := by
  rw [Circuit.evalAt]
  by_cases h : c ∈ A <;> simp [extract, extractWith, gateOf, hs, h]

private theorem evalAt_extract_resolve {A B : CNF} {p : ResolutionProof} {a : Nat → Bool}
    {i x j k : Nat} {c : CNFClause} (hs : p[i]? = some (.resolve x j k c))
    (hj : j < i) (hk : k < i) :
    (extract A B p).evalAt a i =
      if x ∈ A.vars ∧ x ∉ B.vars then
        (extract A B p).evalAt a j || (extract A B p).evalAt a k
      else (extract A B p).evalAt a j && (extract A B p).evalAt a k := by
  conv_lhs => rw [Circuit.evalAt]
  by_cases h : x ∈ A.vars ∧ x ∉ B.vars
  · simp only [extract, extractWith, Array.getElem?_map, hs, Option.map_some, gateOf,
      decide_eq_true_eq, ite_eq_left h, ite_eq_left (And.intro hj hk)]
  · simp only [extract, extractWith, Array.getElem?_map, hs, Option.map_some, gateOf,
      decide_eq_true_eq, ite_eq_right h, ite_eq_left (And.intro hj hk)]

private theorem leaf_invariants {A B : CNF} {p : ResolutionProof} {a : Nat → Bool}
    {i : Nat} {c : CNFClause} (hs : p[i]? = some (.leaf c)) (hc : c ∈ A ++ B) :
    (A.Satisfies a → (extract A B p).evalAt a i = true ∨ PartSat a (LeftOnly A B) c) ∧
    (B.Satisfies a → (extract A B p).evalAt a i = false ∨
      PartSat a (fun x => ¬ LeftOnly A B x) c) := by
  rw [evalAt_extract_leaf hs]
  by_cases hA : c ∈ A
  · rw [ite_eq_left hA]
    constructor
    · intro h
      obtain ⟨l, hl, hv⟩ := h c hA
      have hAl := var_mem_of_literal hA hl
      by_cases hBl : l.1 ∈ B.vars
      · exact .inl (List.any_eq_true.mpr ⟨l, List.mem_filter.mpr
          ⟨hl, decide_eq_true ⟨hAl, hBl⟩⟩, beq_iff_eq.mpr hv⟩)
      · exact .inr ⟨l, hl, ⟨hAl, hBl⟩, hv⟩
    · intro _
      cases h : (c.filter (fun l => decide (l.1 ∈ A.vars ∧ l.1 ∈ B.vars))).any
        (fun l => a l.1 == l.2) with
      | false => exact .inl rfl
      | true =>
        obtain ⟨l, hl, hv⟩ := List.any_eq_true.mp h
        obtain ⟨hlc, hvars⟩ := List.mem_filter.mp hl
        exact .inr ⟨l, hlc, fun hloc => hloc.2 (of_decide_eq_true hvars).2, beq_iff_eq.mp hv⟩
  · rw [ite_eq_right hA]
    refine ⟨fun _ => .inl rfl, ?_⟩
    intro h
    have hB := (List.mem_append.mp hc).resolve_left hA
    obtain ⟨l, hl, hv⟩ := h c hB
    exact .inr ⟨l, hl, fun hloc => hloc.2 (var_mem_of_literal hB hl), hv⟩

private theorem step_invariants (A B : CNF) (p : ResolutionProof) (a : Nat → Bool)
    (hall : ∀ i, i < p.size → p.stepValid (A ++ B) i = true) (i : Nat) (hi : i < p.size) :
    (A.Satisfies a → (extract A B p).evalAt a i = true ∨ PartSat a (LeftOnly A B) (p.clauseAt i)) ∧
    (B.Satisfies a → (extract A B p).evalAt a i = false ∨
      PartSat a (fun x => ¬ LeftOnly A B x) (p.clauseAt i)) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hv := hall i hi
    cases hs : p[i]? with
    | none => simp [ResolutionProof.stepValid, hs] at hv
    | some s =>
      cases s with
      | leaf c =>
        simp only [ResolutionProof.stepValid, hs, decide_eq_true_eq] at hv
        simpa only [ResolutionProof.clauseAt, hs, Option.map_some, Option.getD_some,
          ResolutionStep.clause] using leaf_invariants hs hv
      | resolve x j k c =>
        simp only [ResolutionProof.stepValid, hs, Bool.and_eq_true, decide_eq_true_eq] at hv
        rcases hv with ⟨⟨⟨⟨hj, hk⟩, _⟩, _⟩, hc⟩
        simp only [ResolutionProof.clauseAt, hs, Option.map_some, Option.getD_some,
          ResolutionStep.clause]
        rw [hc, evalAt_extract_resolve hs hj hk]
        have jl := ih j hj (hj.trans hi)
        have kr := ih k hk (hk.trans hi)
        by_cases hx : x ∈ A.vars ∧ x ∉ B.vars
        · rw [ite_eq_left hx, Bool.or_eq_true_iff, Bool.or_eq_false_iff]
          exact ⟨fun h => partSat_or (jl.1 h) (kr.1 h),
            fun h => partSat_and (fun h' => h' hx) (jl.2 h) (kr.2 h)⟩
        · rw [ite_eq_right hx, Bool.and_eq_true_iff, Bool.and_eq_false_iff]
          exact ⟨fun h => partSat_and hx (jl.1 h) (kr.1 h),
            fun h => partSat_or (jl.2 h) (kr.2 h)⟩

/-- Every variable mentioned by the extracted circuit occurs in both inputs. Only literal-row
labels introduce variables, and their literals pass the common-variable test. -/
theorem inputVars_extract_subset (A B : CNF) (p : ResolutionProof) :
    (extract A B p).inputVars ⊆ A.vars ∩ B.vars := by
  simp only [extract, extractWith, Circuit.inputVars, Array.toList_map]
  generalize p.toList = steps
  induction steps with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.foldr_cons]
    cases s with
    | leaf c =>
      by_cases h : c ∈ A
      · simp only [gateOf, decide_eq_true_eq, ite_eq_left h]
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨b, hb⟩ := CNFClause.mem_vars.mp hx
          have hcommon : decide (x ∈ A.vars ∧ x ∈ B.vars) = true :=
            (List.mem_filter.mp hb).2
          exact Finset.mem_inter.mpr (of_decide_eq_true hcommon)
        · exact ih hx
      · simpa only [gateOf, decide_eq_true_eq, ite_eq_right h] using ih
    | resolve x j k c =>
      by_cases h : x ∈ A.vars ∧ x ∉ B.vars
      · simpa only [gateOf, decide_eq_true_eq, ite_eq_left h] using ih
      · simpa only [gateOf, decide_eq_true_eq, ite_eq_right h] using ih

/-- McMillan interpolation: for a checked refutation of `A ++ B`, every model of `A` makes the
output true and every model of `B` makes it false. Together with `inputVars_extract_subset`, this
is the interpolant property. -/
theorem extract_correct {A B : CNF} {p : ResolutionProof} (h : p.check (A ++ B) [] = true) :
    (∀ a, A.Satisfies a → (extract A B p).eval a = true) ∧
      (∀ a, B.Satisfies a → (extract A B p).eval a = false) := by
  simp only [ResolutionProof.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hne, hall⟩, hlast⟩, _⟩ := h
  have hvalid i (hi : i < p.size) := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  have hi : p.size - 1 < p.size := by omega
  have inv (a : Nat → Bool) := step_invariants A B p a hvalid (p.size - 1) hi
  simp only [hlast, PartSat, List.not_mem_nil, false_and, exists_const, or_false] at inv
  simpa only [Circuit.eval, size_extract] using
    And.intro (fun a => (inv a).1) (fun a => (inv a).2)

end Cslib.Logic.LegacyPL.CNF.ResolutionInterpolation
