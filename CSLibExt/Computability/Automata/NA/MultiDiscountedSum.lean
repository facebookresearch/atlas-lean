/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max

/-!
# Discounted-sum automata with multiple discount factors

A transition carries a rational weight and an independent rational discount factor greater than
one. In a run, a weight is multiplied by the inverse factors on the *strictly earlier*
transitions. Finite runs use a finite sum; infinite runs use a convergent real series. The value
of a word is the infimum over its runs, with value `⊤` when there is no run. All runs count;
there is no final-state or infinite-word acceptance condition.

## References

* U. Boker and G. Hefetz, *Discounted-Sum Automata with Multiple Discount Factors*, CSL 2021,
  Definition 1, <https://doi.org/10.4230/LIPIcs.CSL.2021.12>.
* U. Boker and G. Hefetz, *On the Comparison of Discounted-Sum Automata with Multiple Discount
  Factors*, FoSSaCS 2023, Definition 1 and Section 3, <https://arxiv.org/abs/2301.04086v2>.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Automata

/-- A finite nondeterministic automaton with a rational weight and a rational discount factor
strictly greater than one on each of its actual transitions. -/
structure MultiDiscountedSum (State Symbol : Type*) [Finite State] [Finite Symbol] where
  /-- The unweighted transition relation and initial states. -/
  toNA : NA State Symbol
  /-- The rational weight of a transition. -/
  weight : {e : State × Symbol × State // toNA.Tr e.1 e.2.1 e.2.2} → ℚ
  /-- The rational discount factor applied to every later weight. -/
  discount : {e : State × Symbol × State // toNA.Tr e.1 e.2.1 e.2.2} → ℚ
  /-- Every discount factor is strictly greater than one. -/
  one_lt_discount : ∀ e, 1 < discount e

namespace MultiDiscountedSum

variable {State Symbol : Type*} [Finite State] [Finite Symbol]
variable (A : MultiDiscountedSum State Symbol)

/-- A source, a symbol, and a target satisfying the automaton's transition relation. -/
abbrev Edge := {e : State × Symbol × State // A.toNA.Tr e.1 e.2.1 e.2.2}

/-- A finite run from an initial state, with its full list of states so different
runs on the same word can have different values. -/
structure FiniteRun (word : List Symbol) where
  /-- The initial state. -/
  first : State
  /-- The terminal state, with no acceptance condition. -/
  last : State
  /-- The states visited, including both endpoints. -/
  states : List State
  /-- The run starts in an initial state. -/
  initial : first ∈ A.toNA.start
  /-- The list of states gives an execution with these labels and endpoints. -/
  execution : A.toNA.toLTS.Execution first word last states

/-- An infinite run from an initial state, with its sequence of states. -/
structure InfiniteRun (word : ωSequence Symbol) where
  /-- The states visited along the infinite run. -/
  states : ωSequence State
  /-- The initial-state condition and the transition condition at every index. -/
  run : A.toNA.Run word states

variable {A}

/-- The transition of a finite run at a position of its word. -/
def FiniteRun.edge {word : List Symbol} (r : A.FiniteRun word) (i : Fin word.length) : A.Edge :=
  ⟨(r.states[i.val]'(by have := r.execution.length; omega), word[i.val],
    r.states[i.val + 1]'(by have := r.execution.length; omega)), r.execution.trans _ i.isLt⟩

/-- The transition of an infinite run at index `i`. -/
def InfiniteRun.edge {word : ωSequence Symbol} (r : A.InfiniteRun word) (i : ℕ) : A.Edge :=
  ⟨(r.states i, word i, r.states (i + 1)), r.run.trans i⟩

/-- The finite-run value is the sum of its transition weights, each divided by the product
of the discount factors on strictly earlier transitions. The first weight is undiscounted. -/
noncomputable def FiniteRun.value {word : List Symbol} (r : A.FiniteRun word) : ℝ :=
  ∑ i : Fin word.length, (A.weight (r.edge i) : ℝ) *
    ∏ j : Fin i.val, (A.discount (r.edge (j.castLE i.isLt.le)) : ℝ)⁻¹

/-- The term at index `i` of an infinite run's series is the weight at `i` divided by the
product of the discount factors at indices `j < i`. The discount at `i` is not included. -/
noncomputable def InfiniteRun.term {word : ωSequence Symbol} (r : A.InfiniteRun word) (i : ℕ) : ℝ :=
  (A.weight (r.edge i) : ℝ) * ∏ j ∈ Finset.range i, (A.discount (r.edge j) : ℝ)⁻¹

private theorem exists_upper_bound {α : Type*} [Finite α] (f : α → ℝ) (b : ℝ) :
    ∃ m, b ≤ m ∧ (∀ a, f a ≤ m) ∧ (m = b ∨ ∃ a, m = f a) := by
  classical
  let := Fintype.ofFinite α
  let s := insert b (Finset.univ.image f)
  have hb : b ∈ s := Finset.mem_insert_self _ _
  let m := s.max' ⟨b, hb⟩
  refine ⟨m, s.le_max' b hb, fun a ↦ s.le_max' (f a) ?_, ?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a))
  · simpa only [s, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, eq_comm] using
      (s.max'_mem ⟨b, hb⟩)

/-- Every infinite run has a summable series. The finite transition set gives a uniform
geometric bound on the discount products and a uniform bound on the absolute weights. -/
theorem InfiniteRun.summable_term {word : ωSequence Symbol} (r : A.InfiniteRun word) :
    Summable r.term := by
  classical
  have hlt (e : A.Edge) : 1 < (A.discount e : ℝ) := by exact_mod_cast A.one_lt_discount e
  have hnonneg (e : A.Edge) : 0 ≤ (A.discount e : ℝ)⁻¹ :=
    inv_nonneg.mpr (zero_le_one.trans (hlt e).le)
  obtain ⟨q, hq₀, hq, hq'⟩ := exists_upper_bound (fun e : A.Edge ↦ (A.discount e : ℝ)⁻¹) 0
  have hq₁ : q < 1 := by
    rcases hq' with rfl | ⟨e, rfl⟩
    · exact zero_lt_one
    · exact inv_lt_one_of_one_lt₀ (hlt e)
  obtain ⟨M, _, hM, _⟩ := exists_upper_bound (fun e : A.Edge ↦ |(A.weight e : ℝ)|) 0
  apply ((summable_geometric_of_lt_one hq₀ hq₁).mul_left M).of_norm_bounded
  intro i
  have hp₀ : 0 ≤ ∏ j ∈ Finset.range i, (A.discount (r.edge j) : ℝ)⁻¹ :=
    Finset.prod_nonneg fun j _ ↦ hnonneg (r.edge j)
  have hp : (∏ j ∈ Finset.range i, (A.discount (r.edge j) : ℝ)⁻¹) ≤ q ^ i := by
    simpa only [Finset.prod_const, Finset.card_range] using
      (Finset.prod_le_prod₀ (s := Finset.range i) (g := fun _ ↦ q)
        (fun j _ ↦ hnonneg (r.edge j)) (fun j _ ↦ hq (r.edge j)))
  rw [InfiniteRun.term, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp₀]
  exact mul_le_mul (hM (r.edge i)) hp hp₀ (le_trans (abs_nonneg _) (hM (r.edge i)))

/-- The sum of the convergent discounted series of an infinite run. -/
noncomputable def InfiniteRun.value {word : ωSequence Symbol} (r : A.InfiniteRun word) : ℝ :=
  ∑' i, r.term i

variable (A)

/-- The infimum of the run values on a finite word (`⊤` if there are no runs). -/
noncomputable def finiteValue (word : List Symbol) : EReal :=
  ⨅ r : A.FiniteRun word, (r.value : EReal)

/-- The infimum of the run values on an infinite word (`⊤` if there are no runs). -/
noncomputable def infiniteValue (word : ωSequence Symbol) : EReal :=
  ⨅ r : A.InfiniteRun word, (r.value : EReal)

/-- The empty word has value zero when there is an initial state. -/
theorem finiteValue_nil (h : A.toNA.start.Nonempty) : A.finiteValue [] = 0 := by
  obtain ⟨q, hq⟩ := h
  let r : A.FiniteRun [] := ⟨q, q, [q], hq, .refl q⟩
  have hr (s : A.FiniteRun []) : s.value = 0 := by simp [FiniteRun.value]
  refine le_antisymm ?_ (le_iInf fun s ↦ by simp [hr s])
  simpa [finiteValue, hr r] using
    (iInf_le (fun s : A.FiniteRun [] ↦ (s.value : EReal)) r)

/-- Every discount factor of an integral automaton is an integer. -/
def IsIntegral : Prop := ∀ e : A.Edge, ∃ n : ℤ, A.discount e = n

/-- A deterministic automaton has exactly one initial state and at most one
successor for each state and letter. Transitions need not be total. -/
def IsDeterministic : Prop :=
  (∃! q, q ∈ A.toNA.start) ∧ ∀ q a s t, A.toNA.Tr q a s → A.toNA.Tr q a t → s = t

/-- `A.HasConstantDiscount factor` means `1 < factor` and every transition of `A` has discount
factor `factor`. The strict bound applies even when there are no transitions. -/
def HasConstantDiscount (factor : ℚ) : Prop := 1 < factor ∧ ∀ e : A.Edge, A.discount e = factor

/-- The two kinds of words for which discounted-sum semantics are defined. -/
inductive WordLength where
  /-- A list of letters, including the empty list. -/
  | finite
  /-- An infinite sequence of letters. -/
  | infinite

/-- The type of words of the specified kind. -/
def WordLength.Word (kind : WordLength) (Symbol : Type*) : Type _ :=
  match kind with
  | .finite => List Symbol
  | .infinite => ωSequence Symbol

/-- The value of a word, using the semantics corresponding to its kind. -/
noncomputable def value : (kind : WordLength) → kind.Word Symbol → EReal
  | .finite, word => A.finiteValue word
  | .infinite, word => A.infiniteValue word

variable {State' : Type*} [Finite State']

/-- `A.ContainsNonStrictly B kind` means `A.value kind w ≤ B.value kind w` for every word
`w` of the given kind. In the containment convention of Boker and Hefetz (CSL 2021,
footnote 3), this says that `B` is contained in `A`. -/
def ContainsNonStrictly (B : MultiDiscountedSum State' Symbol) (kind : WordLength) : Prop :=
  ∀ word : kind.Word Symbol, A.value kind word ≤ B.value kind word

/-- `A.ContainsStrictly B kind` means `A.value kind w < B.value kind w` for every word `w`
of the given kind. With the same convention, `B` is strictly contained in `A`. -/
def ContainsStrictly (B : MultiDiscountedSum State' Symbol) (kind : WordLength) : Prop :=
  ∀ word : kind.Word Symbol, A.value kind word < B.value kind word

/-- Equivalence compares values by equality on every word of the given kind. -/
def Equivalent (B : MultiDiscountedSum State' Symbol) (kind : WordLength) : Prop :=
  ∀ word : kind.Word Symbol, A.value kind word = B.value kind word

end MultiDiscountedSum
end Cslib.Automata
