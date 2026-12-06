/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.Basic

/-!
# Finite descriptions, register renaming, and structural run traces

Infrastructure for the reduction of language containment of register automata to universality
(`CSLibExt.Computability.Automata.Register.InclusionReduction`).

## Main definitions

* `Cslib.Automata.Register.QFFormula.renameRegs`: rename the register variables of a guard along a
  map `Fin r → Fin N`.
* `Cslib.Automata.Register.ListDesc`: a finite description of a register automaton (finite sets
  of initial and accepting states and a list of transition rules), with its semantics
  `ListDesc.toRA`.
* `Cslib.Automata.Register.RegisterAutomaton.Trace`: a structural (inductive) description of the
  sequence of configurations visited by a run.

## Main results

* `QFFormula.evalPartial_renameRegs`: partial evaluation commutes with renaming.
* `RegisterAutomaton.isAcceptingRunTrace_iff`: the index-based accepting run traces of `Basic`
  are exactly the structural traces from an initial configuration ending in an accepting state.
* `RegisterAutomaton.IsUnambiguous.trace_eq` and `RegisterAutomaton.isUnambiguous_of_trace`:
  unambiguity phrased with structural traces.
* `RegisterAutomaton.IsDeterministic.isUnambiguous`: every DRA is a URA.
-/

@[expose] public section

namespace Cslib.Automata.Register

/-! ### Renaming register variables in guards -/

namespace QFFormula

variable {Sig : ℕ → Type*} {Atom : Type*} {r N : ℕ}

/-- Rename the register variables of a quantifier-free formula along `f`; the input-atom variable
`none` is kept. -/
def renameRegs (f : Fin r → Fin N) : QFFormula Sig r → QFFormula Sig N
  | .top => .top
  | .bot => .bot
  | .eq u v => .eq (u.map f) (v.map f)
  | .rel R args => .rel R fun j => (args j).map f
  | .neg φ => .neg (renameRegs f φ)
  | .and φ ψ => .and (renameRegs f φ) (renameRegs f ψ)
  | .or φ ψ => .or (renameRegs f φ) (renameRegs f ψ)

theorem mem_usedRegs_renameRegs (f : Fin r → Fin N) (φ : QFFormula Sig r) (i : Fin N) :
    i ∈ (renameRegs f φ).usedRegs ↔ ∃ j ∈ φ.usedRegs, f j = i := by
  induction φ with
  | top | bot => simp [renameRegs, usedRegs]
  | eq u v =>
    cases u <;> cases v <;> simp [renameRegs, usedRegs, eq_comm]
  | rel R args =>
    simp only [renameRegs, usedRegs, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      cases hak : args k with
      | none => simp [hak] at hk
      | some j =>
        simp only [hak, Option.map_some, Option.mem_toFinset, Option.mem_def,
          Option.some.injEq] at hk
        exact ⟨j, ⟨k, by simp [hak]⟩, hk⟩
    · rintro ⟨j, ⟨k, hk⟩, rfl⟩
      refine ⟨k, ?_⟩
      cases hak : args k with
      | none => simp [hak] at hk
      | some j' =>
        simp only [hak, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hk
        simp [hk]
  | neg φ ih => simpa [renameRegs, usedRegs] using ih
  | and φ ψ ih₁ ih₂ =>
    simp only [renameRegs, usedRegs, Finset.mem_union, ih₁, ih₂]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, Or.inl hj, rfl⟩
      · exact ⟨j, Or.inr hj, rfl⟩
    · rintro ⟨j, hj | hj, rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩
  | or φ ψ ih₁ ih₂ =>
    simp only [renameRegs, usedRegs, Finset.mem_union, ih₁, ih₂]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨j, Or.inl hj, rfl⟩
      · exact ⟨j, Or.inr hj, rfl⟩
    · rintro ⟨j, hj | hj, rfl⟩
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨j, hj, rfl⟩

private theorem evalVar_map (f : Fin r → Fin N) (reg : Fin N → Atom) (x : Atom)
    (u : Option (Fin r)) :
    evalVar reg x (u.map f) = evalVar (reg ∘ f) x u := by
  cases u <;> rfl

theorem evalTotal_renameRegs (M : RelStructure Sig Atom) (f : Fin r → Fin N) (reg : Fin N → Atom)
    (x : Atom) (φ : QFFormula Sig r) :
    evalTotal M reg x (renameRegs f φ) ↔ evalTotal M (reg ∘ f) x φ := by
  induction φ with
  | top | bot => rfl
  | eq u v => simp only [renameRegs, evalTotal, evalVar_map]
  | rel R args => simp only [renameRegs, evalTotal, evalVar_map]
  | neg φ ih => exact not_congr ih
  | and φ ψ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact or_congr ih₁ ih₂

/-- Partial evaluation commutes with renaming of register variables. -/
theorem evalPartial_renameRegs (M : RelStructure Sig Atom) (f : Fin r → Fin N)
    (a : Fin N → Option Atom) (x : Atom) (φ : QFFormula Sig r) :
    evalPartial M a x (renameRegs f φ) ↔ evalPartial M (a ∘ f) x φ := by
  unfold evalPartial
  rw [evalTotal_renameRegs]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h j hj
    exact h (f j) ((mem_usedRegs_renameRegs f φ (f j)).mpr ⟨j, hj, rfl⟩)
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := (mem_usedRegs_renameRegs f φ i).mp hi
    exact h j hj

theorem evalPartial_neg_iff (M : RelStructure Sig Atom) (a : Fin r → Option Atom) (x : Atom)
    (φ : QFFormula Sig r) :
    evalPartial M a x (.neg φ) ↔
      (∀ i ∈ φ.usedRegs, (a i).isSome) ∧ ¬evalPartial M a x φ := by
  unfold evalPartial
  simp only [usedRegs, evalTotal]
  constructor
  · rintro ⟨hd, hn⟩
    exact ⟨hd, fun h => hn h.2⟩
  · rintro ⟨hd, hn⟩
    exact ⟨hd, fun h => hn ⟨hd, h⟩⟩

theorem not_evalPartial_neg_of_evalPartial {M : RelStructure Sig Atom}
    {a : Fin r → Option Atom} {x : Atom} {φ : QFFormula Sig r} (h : evalPartial M a x φ) :
    ¬evalPartial M a x (.neg φ) := fun hn => ((evalPartial_neg_iff M a x φ).mp hn).2 h

theorem evalPartial_eq_input_iff (M : RelStructure Sig Atom) (a : Fin r → Option Atom)
    (x : Atom) (i : Fin r) :
    evalPartial M a x (.eq none (some i)) ↔ a i = some x := by
  unfold evalPartial
  simp only [usedRegs, Option.toFinset_none, Option.toFinset_some, Finset.empty_union,
    Finset.mem_singleton, forall_eq, evalTotal, evalVar]
  cases a i <;> simp [eq_comm]

theorem evalPartial_and_iff (M : RelStructure Sig Atom) (a : Fin r → Option Atom) (x : Atom)
    (φ ψ : QFFormula Sig r) :
    evalPartial M a x (.and φ ψ) ↔ evalPartial M a x φ ∧ evalPartial M a x ψ := by
  unfold evalPartial
  simp only [usedRegs, Finset.mem_union, evalTotal]
  constructor
  · rintro ⟨hd, h₁, h₂⟩
    exact ⟨⟨fun i hi => hd i (Or.inl hi), h₁⟩, ⟨fun i hi => hd i (Or.inr hi), h₂⟩⟩
  · rintro ⟨⟨hd₁, h₁⟩, ⟨hd₂, h₂⟩⟩
    exact ⟨fun i hi => hi.elim (hd₁ i) (hd₂ i), h₁, h₂⟩

end QFFormula

/-! ### Finite list-based descriptions of register automata -/

/-- A finite description of a register automaton: finite sets of initial and accepting states and a
list of transition rules. This is the data on which the containment-to-universality reduction
computes. -/
structure ListDesc (Sig : ℕ → Type*) (S Q : Type*) (r : ℕ) where
  /-- Initial control states. -/
  init : Finset Q
  /-- Accepting control states. -/
  accept : Finset Q
  /-- Transition rules. -/
  rules : List (TransitionRule Q S Sig r)

namespace ListDesc

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {r : ℕ}

/-- The register automaton over `M` described by a `ListDesc`. -/
def toRA (M : RelStructure Sig Atom) (D : ListDesc Sig S Q r) : RegisterAutomaton M S Q r where
  init := {q | q ∈ D.init}
  accept := {q | q ∈ D.accept}
  rules := {t | t ∈ D.rules}
  rules_finite := D.rules.finite_toSet

variable {M : RelStructure Sig Atom}

@[simp]
theorem mem_toRA_init (D : ListDesc Sig S Q r) (q : Q) : q ∈ (D.toRA M).init ↔ q ∈ D.init :=
  Iff.rfl

@[simp]
theorem mem_toRA_accept (D : ListDesc Sig S Q r) (q : Q) :
    q ∈ (D.toRA M).accept ↔ q ∈ D.accept := Iff.rfl

@[simp]
theorem mem_toRA_rules (D : ListDesc Sig S Q r) (t : TransitionRule Q S Sig r) :
    t ∈ (D.toRA M).rules ↔ t ∈ D.rules := Iff.rfl

end ListDesc

/-! ### Structural run traces -/

namespace RegisterAutomaton

variable {Sig : ℕ → Type*} {Atom S Q : Type*} {M : RelStructure Sig Atom} {r : ℕ}

/-- `A.Trace c w cs`: reading `w` from `c`, the automaton visits the configurations `cs` (the
configuration after each letter, so `cs.length = w.length`). -/
inductive Trace (A : RegisterAutomaton M S Q r) :
    Config Q Atom r → List (S × Atom) → List (Config Q Atom r) → Prop
  | nil (c : Config Q Atom r) : Trace A c [] []
  | cons {c c₁ : Config Q Atom r} {p : S × Atom} {w : List (S × Atom)}
      {cs : List (Config Q Atom r)} :
      A.Step c p c₁ → Trace A c₁ w cs → Trace A c (p :: w) (c₁ :: cs)

/-- The configuration reached at the end of a trace `cs` started at `c`. -/
def lastConfig (c : Config Q Atom r) (cs : List (Config Q Atom r)) : Config Q Atom r :=
  (c :: cs).getLast (List.cons_ne_nil _ _)

@[simp]
theorem lastConfig_nil (c : Config Q Atom r) : lastConfig c [] = c := rfl

@[simp]
theorem lastConfig_cons (c c₁ : Config Q Atom r) (cs : List (Config Q Atom r)) :
    lastConfig c (c₁ :: cs) = lastConfig c₁ cs := by
  simp [lastConfig]

theorem trace_nil_iff {A : RegisterAutomaton M S Q r} {c : Config Q Atom r}
    {cs : List (Config Q Atom r)} : A.Trace c [] cs ↔ cs = [] := by
  constructor
  · rintro ⟨⟩
    rfl
  · rintro rfl
    exact .nil c

theorem trace_cons_iff {A : RegisterAutomaton M S Q r} {c : Config Q Atom r} {p : S × Atom}
    {w : List (S × Atom)} {cs : List (Config Q Atom r)} :
    A.Trace c (p :: w) cs ↔ ∃ c₁ cs', cs = c₁ :: cs' ∧ A.Step c p c₁ ∧ A.Trace c₁ w cs' := by
  constructor
  · rintro (_ | ⟨hs, ht⟩)
    exact ⟨_, _, rfl, hs, ht⟩
  · rintro ⟨c₁, cs', rfl, hs, ht⟩
    exact .cons hs ht

theorem Trace.length_eq {A : RegisterAutomaton M S Q r} {c : Config Q Atom r}
    {w : List (S × Atom)} {cs : List (Config Q Atom r)} (h : A.Trace c w cs) :
    cs.length = w.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A trace yields a run to its last configuration. -/
theorem Trace.run {A : RegisterAutomaton M S Q r} {c : Config Q Atom r}
    {w : List (S × Atom)} {cs : List (Config Q Atom r)} (h : A.Trace c w cs) :
    A.Run c w (lastConfig c cs) := by
  induction h with
  | nil c => exact .nil c
  | cons hs _ ih => simpa using Run.cons hs ih

/-- Every run is witnessed by a trace. -/
theorem exists_trace_of_run {A : RegisterAutomaton M S Q r} {c c' : Config Q Atom r}
    {w : List (S × Atom)} (h : A.Run c w c') : ∃ cs, A.Trace c w cs ∧ lastConfig c cs = c' := by
  induction h with
  | nil c => exact ⟨[], .nil c, rfl⟩
  | cons hs _ ih =>
    obtain ⟨cs, ht, hl⟩ := ih
    exact ⟨_ :: cs, .cons hs ht, by simpa using hl⟩

theorem mem_configLang_iff_trace (A : RegisterAutomaton M S Q r) (c : Config Q Atom r)
    (w : List (S × Atom)) :
    w ∈ A.configLang c ↔ ∃ cs, A.Trace c w cs ∧ (lastConfig c cs).state ∈ A.accept := by
  constructor
  · rintro ⟨c', hr, hacc⟩
    obtain ⟨cs, ht, rfl⟩ := exists_trace_of_run hr
    exact ⟨cs, ht, hacc⟩
  · rintro ⟨cs, ht, hacc⟩
    exact ⟨_, ht.run, hacc⟩

theorem mem_configLang_nil (A : RegisterAutomaton M S Q r) (c : Config Q Atom r) :
    [] ∈ A.configLang c ↔ c.state ∈ A.accept := by
  constructor
  · rintro ⟨c', hr, hacc⟩
    cases hr
    exact hacc
  · intro h
    exact ⟨c, .nil c, h⟩

theorem mem_configLang_cons (A : RegisterAutomaton M S Q r) (c : Config Q Atom r)
    (p : S × Atom) (w : List (S × Atom)) :
    p :: w ∈ A.configLang c ↔ ∃ c₁, A.Step c p c₁ ∧ w ∈ A.configLang c₁ := by
  constructor
  · rintro ⟨c', hr, hacc⟩
    cases hr with
    | cons hs hr => exact ⟨_, hs, c', hr, hacc⟩
  · rintro ⟨c₁, hs, c', hr, hacc⟩
    exact ⟨c', .cons hs hr, hacc⟩

theorem mem_language_iff_configLang (A : RegisterAutomaton M S Q r) (w : List (S × Atom)) :
    w ∈ A.language ↔ ∃ q₀ ∈ A.init, w ∈ A.configLang (Config.init q₀) := by
  rw [mem_language_iff]
  rfl

/-- Index-based step conditions along `c :: cs` are equivalent to a structural trace. -/
theorem trace_iff_getElem {A : RegisterAutomaton M S Q r} {c : Config Q Atom r}
    {w : List (S × Atom)} {cs : List (Config Q Atom r)} :
    A.Trace c w cs ↔ ∃ hlen : cs.length = w.length, ∀ (i : ℕ) (hi : i < w.length),
      A.Step ((c :: cs)[i]'(by simp; omega)) (w[i]'hi) ((c :: cs)[i + 1]'(by simp; omega)) := by
  induction w generalizing c cs with
  | nil =>
    rw [trace_nil_iff]
    constructor
    · rintro rfl
      exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · rintro ⟨hlen, -⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | cons p w ih =>
    rw [trace_cons_iff]
    constructor
    · rintro ⟨c₁, cs', rfl, hs, ht⟩
      obtain ⟨hlen, hsteps⟩ := ih.mp ht
      refine ⟨by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => simpa using hs
      | succ i => simpa using hsteps i (by simpa using hi)
    · rintro ⟨hlen, hsteps⟩
      cases cs with
      | nil => simp at hlen
      | cons c₁ cs' =>
        have h0 := hsteps 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
        refine ⟨c₁, cs', rfl, h0, ih.mpr ⟨by simpa using hlen, ?_⟩⟩
        intro i hi
        have hi' := hsteps (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at hi'
        exact hi'

/-- The run traces of `Basic` are the structural traces from an initial configuration. -/
theorem isRunTrace_iff {A : RegisterAutomaton M S Q r} {w : List (S × Atom)}
    {cs : List (Config Q Atom r)} :
    A.IsRunTrace w cs ↔
      ∃ q₀ ∈ A.init, ∃ cs', cs = Config.init q₀ :: cs' ∧ A.Trace (Config.init q₀) w cs' := by
  constructor
  · rintro ⟨hlen, ⟨q₀, hq₀, h0⟩, hsteps⟩
    cases cs with
    | nil => simp at hlen
    | cons c cs' =>
      simp only [List.getElem_cons_zero] at h0
      subst h0
      exact ⟨q₀, hq₀, cs', rfl, trace_iff_getElem.mpr ⟨by simpa using hlen, hsteps⟩⟩
  · rintro ⟨q₀, hq₀, cs', rfl, ht⟩
    obtain ⟨hlen, hsteps⟩ := trace_iff_getElem.mp ht
    exact ⟨by simp [hlen], ⟨q₀, hq₀, rfl⟩, hsteps⟩

theorem getElem_length_sub_one_cons (c : Config Q Atom r) (cs : List (Config Q Atom r)) :
    (c :: cs)[(c :: cs).length - 1]'(by simp) = lastConfig c cs := by
  simp only [lastConfig]
  rw [List.getLast_eq_getElem]

/-- Accepting run traces are structural traces from an initial configuration ending in an
accepting state. -/
theorem isAcceptingRunTrace_iff {A : RegisterAutomaton M S Q r} {w : List (S × Atom)}
    {cs : List (Config Q Atom r)} :
    A.IsAcceptingRunTrace w cs ↔
      ∃ q₀ ∈ A.init, ∃ cs', cs = Config.init q₀ :: cs' ∧ A.Trace (Config.init q₀) w cs' ∧
        (lastConfig (Config.init q₀) cs').state ∈ A.accept := by
  unfold IsAcceptingRunTrace
  rw [isRunTrace_iff]
  constructor
  · rintro ⟨⟨q₀, hq₀, cs', rfl, ht⟩, _hpos, hacc⟩
    refine ⟨q₀, hq₀, cs', rfl, ht, ?_⟩
    rwa [getElem_length_sub_one_cons] at hacc
  · rintro ⟨q₀, hq₀, cs', rfl, ht, hacc⟩
    refine ⟨⟨q₀, hq₀, cs', rfl, ht⟩, by simp, ?_⟩
    rwa [getElem_length_sub_one_cons]

/-- Unambiguity, read on structural traces: two accepting traces of the same word start in the
same initial state and visit the same configurations. -/
theorem IsUnambiguous.trace_eq {A : RegisterAutomaton M S Q r} (h : A.IsUnambiguous)
    {q₀ q₀' : Q} (hq₀ : q₀ ∈ A.init) (hq₀' : q₀' ∈ A.init) {w : List (S × Atom)}
    {cs cs' : List (Config Q Atom r)} (ht : A.Trace (Config.init q₀) w cs)
    (ht' : A.Trace (Config.init q₀') w cs')
    (hacc : (lastConfig (Config.init q₀) cs).state ∈ A.accept)
    (hacc' : (lastConfig (Config.init q₀') cs').state ∈ A.accept) :
    q₀ = q₀' ∧ cs = cs' := by
  have hEq := h w _ _ (isAcceptingRunTrace_iff.mpr ⟨q₀, hq₀, cs, rfl, ht, hacc⟩)
    (isAcceptingRunTrace_iff.mpr ⟨q₀', hq₀', cs', rfl, ht', hacc'⟩)
  obtain ⟨h1, h2⟩ := List.cons_eq_cons.mp hEq
  exact ⟨congrArg Config.state h1, h2⟩

/-- A sufficient condition for unambiguity phrased with structural traces. -/
theorem isUnambiguous_of_trace {A : RegisterAutomaton M S Q r}
    (h : ∀ q₀ ∈ A.init, ∀ q₀' ∈ A.init, ∀ (w : List (S × Atom)) (cs cs' : List (Config Q Atom r)),
      A.Trace (Config.init q₀) w cs → A.Trace (Config.init q₀') w cs' →
      (lastConfig (Config.init q₀) cs).state ∈ A.accept →
      (lastConfig (Config.init q₀') cs').state ∈ A.accept →
      (Config.init q₀ : Config Q Atom r) = Config.init q₀' ∧ cs = cs') :
    A.IsUnambiguous := by
  intro w cs₁ cs₂ h₁ h₂
  obtain ⟨q₀, hq₀, cs, rfl, ht, hacc⟩ := isAcceptingRunTrace_iff.mp h₁
  obtain ⟨q₀', hq₀', cs', rfl, ht', hacc'⟩ := isAcceptingRunTrace_iff.mp h₂
  obtain ⟨h1, h2⟩ := h q₀ hq₀ q₀' hq₀' w cs cs' ht ht' hacc hacc'
  rw [h1, h2]

/-- In a deterministic register automaton, a word has at most one trace from each configuration. -/
theorem Trace.eq_of_isDeterministic {A : RegisterAutomaton M S Q r} (h : A.IsDeterministic)
    {c : Config Q Atom r} {w : List (S × Atom)} {cs cs' : List (Config Q Atom r)}
    (ht : A.Trace c w cs) (ht' : A.Trace c w cs') : cs = cs' := by
  induction ht generalizing cs' with
  | nil => exact (trace_nil_iff.mp ht').symm
  | cons hs _ ih =>
    obtain ⟨c₁', cs'', rfl, hs', ht''⟩ := trace_cons_iff.mp ht'
    obtain rfl := step_unique_of_isDeterministic h hs hs'
    rw [ih ht'']

/-- Every deterministic register automaton is unambiguous. -/
theorem IsDeterministic.isUnambiguous {A : RegisterAutomaton M S Q r} (h : A.IsDeterministic) :
    A.IsUnambiguous := by
  apply isUnambiguous_of_trace
  intro q₀ hq₀ q₀' hq₀' w cs cs' ht ht' _ _
  obtain ⟨q, -, huniq⟩ := h.1
  obtain rfl : q₀ = q₀' := (huniq q₀ hq₀).trans (huniq q₀' hq₀').symm
  exact ⟨rfl, ht.eq_of_isDeterministic h ht'⟩

end RegisterAutomaton

end Cslib.Automata.Register
