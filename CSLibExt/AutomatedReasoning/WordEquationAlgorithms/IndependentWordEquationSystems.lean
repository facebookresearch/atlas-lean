/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.StringConstraints.WordEquations
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ENat.Lattice

/-!
# Independent systems of constant-free word equations

A system is a set of equations, possibly infinite. A solution assigns a finite
word to each variable; empty assignments are allowed. Independence is a
semantic condition on the set of solutions, not a bounded satisfiability test.

See [Karhumäki and Saarela, §2–4](https://arxiv.org/abs/1506.02913v1) and
[Holub and Žemlička, §2 and §4](https://arxiv.org/abs/1403.1951v2).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

open StringConstraints

variable {α V ι : Type*}

/-- An ordinary equation in variables only, with an empty type of constants. -/
abbrev Equation (V : Type*) := WordEq Empty V

/-- Interpret a pair of variable words as an ordinary constant-free equation. -/
def Equation.ofWords (u v : List V) : Equation V := ⟨u.map Sum.inr, v.map Sum.inr⟩

/-- View a constant-free equation over an arbitrary alphabet of constants.
There are no constant symbols to translate, and every variable is kept. -/
def Equation.over (e : Equation V) (α : Type*) : WordEq α V :=
  ⟨e.lhs.map (Sum.map Empty.elim id), e.rhs.map (Sum.map Empty.elim id)⟩

/-- A substitution satisfies a constant-free equation through ordinary word-equation semantics. -/
def Equation.SatisfiedBy (e : Equation V) (σ : V → List α) : Prop :=
  (e.over α).Satisfies σ

/-- A substitution satisfies the constant-free equation formed from `u` and `v` exactly when
concatenating the variable images along `u` and along `v` gives the same word. -/
@[simp] theorem Equation.satisfiedBy_ofWords (σ : V → List α) (u v : List V) :
    (ofWords u v).SatisfiedBy σ ↔ u.flatMap σ = v.flatMap σ := by
  simp [ofWords, SatisfiedBy, over, WordEq.Satisfies, evalWord, List.flatMap_map,
    List.map_map, Function.comp_def]

/-- The length of an equation counts the variable occurrences on both sides. -/
def Equation.symbolLength (e : Equation V) : Nat := e.lhs.length + e.rhs.length

/-- The total number of occurrences of `x` on the two sides. -/
def Equation.occurrences [DecidableEq V] (e : Equation V) (x : V) : Nat :=
  e.lhs.count (.inr x) + e.rhs.count (.inr x)

/-- A trivial equation has identical sides. -/
def Equation.IsTrivial (e : Equation V) : Prop := e.lhs = e.rhs

/-- In a balanced equation, each variable has the same count on each side. -/
def Equation.IsBalanced [DecidableEq V] (e : Equation V) : Prop :=
  ∀ x : V, e.lhs.count (.inr x) = e.rhs.count (.inr x)

/-- A substitution is periodic if every image is a power of one common word.
The base word may be empty, and the exponents may be zero. -/
def IsPeriodicSubstitution (σ : V → List α) : Prop :=
  ∃ t : List α, ∀ x, ∃ n : Nat, σ x = (List.replicate n t).flatten

/-- A system includes each equation at most once and need not be finite. -/
abbrev System (V : Type*) := Set (Equation V)

/-- A substitution solves a system if it solves every equation in it. -/
def Solves (S : System V) (σ : V → List α) : Prop := ∀ e ∈ S, e.SatisfiedBy σ

/-- Two systems are equivalent over the chosen alphabet if they have the same solutions. -/
def Equivalent (α : Type*) (S T : System V) : Prop :=
  ∀ σ : V → List α, Solves S σ ↔ Solves T σ

/-- A system is independent over the chosen alphabet if no proper subsystem
has the same solutions. -/
def Independent (α : Type*) (S : System V) : Prop :=
  ∀ T ⊂ S, ¬ Equivalent α S T

/-- A system has a nonperiodic solution if it admits a satisfying substitution
whose images are not all powers of any single word. -/
def HasNonperiodicSolution (α : Type*) (S : System V) : Prop :=
  ∃ σ : V → List α, Solves S σ ∧ ¬ IsPeriodicSubstitution σ

/-- Passing to a subsystem preserves satisfaction. -/
theorem Solves.mono {S T : System V} {σ : V → List α} (h : Solves S σ) (hT : T ⊆ S) :
    Solves T σ := fun e he => h e (hT he)

/-- Adjoining an equation `e` to a system `A` leaves the solutions over `α` unchanged
exactly when no substitution solves `A` but fails `e`. -/
private theorem equivalent_insert_iff (α : Type*) (A : System V) (e : Equation V) :
    Equivalent α (insert e A) A ↔ ¬ ∃ σ : V → List α, Solves A σ ∧ ¬ e.SatisfiedBy σ := by
  constructor
  · rintro h ⟨σ, hσ, hfail⟩
    exact hfail ((h σ).2 hσ e (Set.mem_insert _ _))
  · intro hw σ
    refine ⟨fun hσ => hσ.mono (Set.subset_insert _ _), fun hσ => Set.forall_insert_of_forall hσ ?_⟩
    by_contra hfail
    exact hw ⟨σ, hσ, hfail⟩

/-- Independence is equivalent to having, for every equation, a substitution
that solves all the other equations but fails that equation. This holds also
for infinite systems. -/
theorem independent_iff_witness (α : Type*) (S : System V) :
    Independent α S ↔ ∀ e ∈ S, ∃ σ : V → List α, Solves (S \ {e}) σ ∧ ¬ e.SatisfiedBy σ := by
  constructor
  · intro h e he
    by_contra hw
    have hsub : S \ {e} ⊂ S :=
      (Set.ssubset_iff_of_subset Set.sdiff_subset).2 ⟨e, he, by simp⟩
    have hEq := (equivalent_insert_iff α (S \ {e}) e).2 hw
    rw [Set.insert_sdiff_self_of_mem he] at hEq
    exact h _ hsub hEq
  · intro h T hT hEq
    obtain ⟨e, he, heT⟩ := Set.exists_of_ssubset hT
    obtain ⟨σ, hσ, hfail⟩ := h e he
    apply hfail
    apply (hEq σ).2 _ e he
    exact hσ.mono (fun d hd => ⟨hT.le hd, by rintro rfl; exact heT hd⟩)

/-- No equation with identical sides belongs to an independent system. -/
theorem Independent.not_trivial {S : System V} (hS : Independent α S) {e : Equation V}
    (he : e ∈ S) : ¬ e.IsTrivial := by
  obtain ⟨σ, _, hfail⟩ := (independent_iff_witness α S).1 hS e he
  intro ht
  apply hfail
  exact congrArg (fun w => evalWord σ (w.map (Sum.map Empty.elim id))) ht

/-- Equations at all indices strictly before `i`. Use `Fin n` for a finite
sequence and `Nat` for an infinite sequence. -/
def before [LinearOrder ι] (es : ι → Equation V) (i : ι) : System V :=
  {e | ∃ j < i, es j = e}

/-- Equations at all indices up to and including `i`. -/
def through [LinearOrder ι] (es : ι → Equation V) (i : ι) : System V :=
  insert (es i) (before es i)

/-- A sequence is a decreasing chain when adjoining each equation, including
the first, changes the solution set of the preceding system. -/
def IsDecreasingChain [LinearOrder ι] (α : Type*) (es : ι → Equation V) : Prop :=
  ∀ i, ¬ Equivalent α (through es i) (before es i)

/-- A sequence is a decreasing chain exactly when every step, including the
first, has a substitution satisfying all earlier equations but not the new one. -/
theorem isDecreasingChain_iff_witness [LinearOrder ι] (α : Type*) (es : ι → Equation V) :
    IsDecreasingChain α es ↔ ∀ i, ∃ σ : V → List α,
      Solves (before es i) σ ∧ ¬ (es i).SatisfiedBy σ := by
  simp only [IsDecreasingChain, through, equivalent_insert_iff, not_not]

/-- An injective enumeration of an independent system is a decreasing chain
in any index order. In particular this applies to finite and infinite sequences. -/
theorem Independent.isDecreasingChain [LinearOrder ι] {es : ι → Equation V}
    (h : Independent α (Set.range es)) (hinj : Function.Injective es) :
    IsDecreasingChain α es := by
  apply (isDecreasingChain_iff_witness α es).2
  intro i
  obtain ⟨σ, hσ, hf⟩ := (independent_iff_witness α _).1 h (es i) ⟨i, rfl⟩
  refine ⟨σ, hσ.mono ?_, hf⟩
  rintro e ⟨j, hji, rfl⟩
  refine ⟨⟨j, rfl⟩, ?_⟩
  exact fun he => (ne_of_lt hji) (hinj (Set.mem_singleton_iff.mp he))

/-- Compactness over an alphabet means that each system has a finite equivalent subsystem. -/
def HasCompactness (α V : Type*) : Prop :=
  ∀ S : System V, ∃ F : Finset (Equation V), (F : System V) ⊆ S ∧ Equivalent α S F

/-- If compactness holds, an independent system is finite. This is a
consequence of the compactness hypothesis, not a proof of compactness. -/
theorem Independent.finite_of_compactness {S : System V} (hS : Independent α S)
    (hc : HasCompactness α V) : S.Finite := by
  obtain ⟨F, hF, heq⟩ := hc S
  refine F.finite_toSet.subset ?_
  intro e he
  by_contra hn
  exact hS F ((Set.ssubset_iff_of_subset hF).2 ⟨e, he, hn⟩) heq

/-- Size bounds are finite, `↑(⊤ : ℕ∞)` for unbounded finite sizes, or the
outer `⊤` for an actually infinite example. The order places these last two
values strictly above every natural size, in that order. -/
abbrev SizeLimit := WithTop ℕ∞

/-- Take the supremum of the attainable finite sizes unless an infinite
example exists. An empty set of sizes has supremum zero. -/
noncomputable def sizeLimit (sizes : Set Nat) (hasInfinite : Prop) : SizeLimit := by
  classical
  exact if hasInfinite then ⊤ else ↑(⨆ n : sizes, (n.val : ℕ∞))

/-- The outer top records actual existence of an infinite example, not mere
unboundedness of finite examples. -/
@[simp] theorem sizeLimit_eq_top_iff (sizes : Set Nat) (hasInfinite : Prop) :
    sizeLimit sizes hasInfinite = ⊤ ↔ hasInfinite := by
  classical
  by_cases h : hasInfinite <;> simp [sizeLimit, h]

/-- The inner top records sizes that are unbounded, with no infinite example. -/
theorem sizeLimit_eq_unbounded_iff (sizes : Set Nat) (hasInfinite : Prop) :
    sizeLimit sizes hasInfinite = (↑(⊤ : ℕ∞) : SizeLimit) ↔
      ¬ hasInfinite ∧ ¬ BddAbove sizes := by
  classical
  have hs : Set.range ((↑) : sizes → Nat) = sizes := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  by_cases h : hasInfinite
  · simp [sizeLimit, h]
  · simpa [sizeLimit, h, hs] using (ENat.iSup_natCast_eq_top (f := fun n : sizes => n.val))

/-- Bound the sizes of independent systems over variables `V` with solutions over alphabet `α`.
When `requireNonperiodic` is true, only systems admitting a nonperiodic solution qualify.
The result is `⊤` if an infinite system qualifies, `↑(⊤ : ℕ∞)` if the finite sizes are
unbounded but no infinite system qualifies, and otherwise the supremum of the finite sizes
(zero if none qualify). For `V = Fin n` and at least two letters in `α`, the unprimed and
primed bounds correspond to `requireNonperiodic = false` and `true`, respectively. -/
noncomputable def independentSize (α V : Type*) (requireNonperiodic : Bool) : SizeLimit :=
  let good := fun S : System V => Independent α S ∧
    (requireNonperiodic = true → HasNonperiodicSolution α S)
  sizeLimit {n | ∃ S : System V, good S ∧ S.encard = (n : ℕ∞)}
    (∃ S : System V, good S ∧ S.Infinite)

/-- Maximal length of decreasing chains; finite chains have indices `Fin n`,
and an infinite chain uses `Nat` indices. -/
noncomputable def decreasingSize (α V : Type*) : SizeLimit :=
  sizeLimit {n | ∃ es : Fin n → Equation V, IsDecreasingChain α es}
    (∃ es : Nat → Equation V, IsDecreasingChain α es)

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
