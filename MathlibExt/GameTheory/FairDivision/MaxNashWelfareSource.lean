/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import MathlibExt.GameTheory.FairDivision.Indivisible
public import MathlibExt.GameTheory.FairDivision.MaxNashWelfare

import MathlibExt.GameTheory.FairDivision.MaxNashWelfareEF1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible

@[expose] public section

/-!
# The two-stage maximum Nash welfare solution of Caragiannis et al.

This file formalizes the maximum Nash welfare (MNW) solution exactly as the source
specifies it, and proves the source theorem (existence, EF1 and Pareto optimality)
for that solution.

## Source

I. Caragiannis, D. Kurokawa, H. Moulin, A. D. Procaccia, N. Shah and J. Wang,
"The unreasonable fairness of maximum Nash welfare", Proc. 17th ACM Conference on
Economics and Computation (EC 2016), Section 3; journal version in ACM Transactions on
Economics and Computation 7(3), Article 12, 2019, Definition 3.1, Algorithm 1 (p. 12:8)
and Theorem 3.2.

Algorithm 1 of the journal version runs in two stages:

1. choose `S ∈ argmax |T|` over the sets `T` of players that some allocation of all goods
   makes simultaneously positive;
2. choose `A* ∈ argmax ∏_{i ∈ S} v_i(A_i)` over the allocations of all goods to the
   players of `S`, and give every player outside `S` the empty bundle.

The source says its results hold independently of how the tie between several largest
sets `S` is broken. Theorem 3.2: every MNW allocation is EF1 and Pareto optimal for
additive (nonnegative) valuations.

## Relation to `IsMaxNashWelfare`

`IsMaxNashWelfare` (file `MaxNashWelfare`) compares positive-agent products globally,
across *different* positive supports of the same maximum size. The source compares
products only among allocations into the one set `S` chosen in stage 1. The two notions
differ in both directions, already for nonnegative item weights:

* `twoStageGap_isSourceMaxNashWelfareFor` and `twoStageGap_not_isMaxNashWelfare`: with
  two agents valuing one good at `1` and `2`, giving the good to the agent who values it
  at `1` is a legitimate source outcome (stage 1 may choose `S = {0}`), but it is not a
  global maximizer;
* an `IsMaxNashWelfare` allocation may leave goods that every positive agent values at
  zero with an outsider, which the source never does; when every allocation has zero
  value for everyone, every allocation is `IsMaxNashWelfare` while the source has no
  outcome at all unless there are no goods (see the test module).

For nonnegative item weights they agree when some allocation gives every agent positive
value (`isSourceMaxNashWelfareFor_univ_iff`), and an `IsMaxNashWelfare` allocation that
keeps all goods inside its positive set is a source outcome
(`isSourceMaxNashWelfareFor_of_isMaxNashWelfare`).

## Hypotheses

The Lean selectors accept arbitrary real weights; the source assumes nonnegative additive
valuations. The positivity, rescaling and fairness guarantees below use nonnegative item
weights. These guarantees need not extend to signed weights: with two agents
who value their own good at `1` and the other good at `-3`, the full set is the largest
positive set, swapping the goods maximizes the product over it, and the swap has no
positive agent and is not Pareto optimal (see the test module). For arbitrary real weights,
a largest simultaneously positive set exists if there is at least one agent. For each such
set `S`, stage 2 has a maximizer if `S` is nonempty or there are no goods.

## Entirely worthless goods

For at least one agent and nonnegative item weights, `∅` is a largest simultaneously
positive set exactly when every good is worthless to every agent
(`isLargestPositiveSet_empty_iff`). With signed weights `∅` can be largest without all
weights being zero (for example, a single good worth `-1`). When `∅` is largest, stage 2
asks for an allocation of all goods to no player, which exists only when there are no
goods; for nonnegative item weights, a source outcome exists exactly when some agent values
some good positively or there are no goods (`exists_isSourceMaxNashWelfare_iff`). The
literal source solution is undefined otherwise. `IsCompletedSourceMaxNashWelfare` is the
natural completion: when `∅` is largest, every allocation is selected. For nonnegative
item weights every bundle is then worth zero to every agent, so every allocation is EF1
and Pareto optimal.

## Proof method

Fix nonnegative item weights and a source outcome `(S, A)`. Multiplying the valuations of
the agents in `S` by one common constant `K ≥ 1` (`scaleOn`) changes neither EF1 nor Pareto
optimality
(`isEF1_scale_iff`, `isParetoOptimal_scale_iff`). For `K` large enough, every rival
allocation whose positive set misses a member of `S` loses at least one factor `K`,
so `A` becomes a global `IsMaxNashWelfare` allocation for the rescaled valuations
(`IsSourceMaxNashWelfareFor.exists_isMaxNashWelfare_scaleOn`). The existing theorems
`isEF1_of_isMaxNashWelfare` and `isParetoOptimal_of_isMaxNashWelfare` then transfer back.
-/

/-! ### Stage 1: largest simultaneously positive sets -/

/-- A set `T` of agents is simultaneously positive if some allocation of all goods gives
every member of `T` positive value. -/
def IsSimultaneouslyPositive {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (T : Finset ι) : Prop :=
  ∃ A : γ → ι, ∀ i ∈ T, 0 < value v A i

/-- Stage 1 of the source: `S` is a simultaneously positive set of maximum cardinality. -/
def IsLargestPositiveSet {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (S : Finset ι) : Prop :=
  IsSimultaneouslyPositive v S ∧ ∀ T, IsSimultaneouslyPositive v T → T.card ≤ S.card

/-- The source MNW solution for a fixed stage-1 choice `S`: `S` is a largest
simultaneously positive set, `A` gives every good to a member of `S` (so agents outside
`S` receive the empty bundle), and `A` maximizes `∏_{i ∈ S} v_i(A_i)` among all
allocations of the goods to members of `S`. -/
def IsSourceMaxNashWelfareFor {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (S : Finset ι) (A : γ → ι) : Prop :=
  IsLargestPositiveSet v S ∧ (∀ g, A g ∈ S) ∧
    ∀ B : γ → ι, (∀ g, B g ∈ S) → ∏ i ∈ S, value v B i ≤ ∏ i ∈ S, value v A i

/-- An allocation is a source MNW allocation if the source solution can select it for some
choice of largest simultaneously positive set. -/
def IsSourceMaxNashWelfare {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι) : Prop :=
  ∃ S, IsSourceMaxNashWelfareFor v S A

/-- The natural completion of the source solution: a source MNW allocation, or any
allocation when `∅` is a largest simultaneously positive set. For at least one agent and
nonnegative item weights, `∅` is largest exactly when every good is worthless to every
agent (`isLargestPositiveSet_empty_iff`); for signed weights it can be largest otherwise. -/
def IsCompletedSourceMaxNashWelfare {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    (v : ι → γ → ℝ) (A : γ → ι) : Prop :=
  IsSourceMaxNashWelfare v A ∨ IsLargestPositiveSet v ∅

/-! ### Basic facts -/

/-- With nonnegative weights every bundle value is nonnegative. -/
theorem value_nonneg_of_forall_nonneg {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) (A : γ → ι) (i : ι) : 0 ≤ value v A i :=
  Finset.sum_nonneg fun g _ => hv i g

/-- With nonnegative weights a larger own bundle is worth at least as much. -/
theorem value_mono_of_bundle_subset {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A B : γ → ι} {i : ι}
    (h : bundle A i ⊆ bundle B i) : value v A i ≤ value v B i :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun g _ _ => hv i g

/-- If every good goes to a member of `S`, every agent outside `S` has the empty bundle. -/
theorem bundle_eq_empty_of_forall_mem {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {A : γ → ι} {S : Finset ι} (hA : ∀ g, A g ∈ S) {i : ι} (hi : i ∉ S) :
    bundle A i = ∅ := by
  ext g
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  intro h
  exact hi (h ▸ hA g)

/-- The positive set of any allocation is simultaneously positive. -/
theorem isSimultaneouslyPositive_positiveAgents {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] (v : ι → γ → ℝ) (B : γ → ι) :
    IsSimultaneouslyPositive v (positiveAgents v B) :=
  ⟨B, fun i hi => (mem_positiveAgents v B i).mp hi⟩

/-- A simultaneously positive set has at most as many agents as there are goods. -/
theorem IsSimultaneouslyPositive.card_le {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} {T : Finset ι} (h : IsSimultaneouslyPositive v T) :
    T.card ≤ Fintype.card γ := by
  obtain ⟨W, hW⟩ := h
  have hsub : T ⊆ Finset.univ.image W := by
    intro i hi
    have hp := hW i hi
    by_contra hni
    have hb : bundle W i = ∅ := by
      ext g
      simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro hg
      exact hni (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hg⟩)
    rw [value, hb, bundleValue_empty] at hp
    exact lt_irrefl 0 hp
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq Finset.card_univ))

/-- The positive set of any allocation is no larger than a largest positive set. -/
theorem IsLargestPositiveSet.card_positiveAgents_le {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] {v : ι → γ → ℝ} {S : Finset ι} (hS : IsLargestPositiveSet v S)
    (B : γ → ι) : (positiveAgents v B).card ≤ S.card :=
  hS.2 _ (isSimultaneouslyPositive_positiveAgents v B)

/-- For at least one agent and arbitrary real weights, a largest simultaneously positive set
exists. -/
theorem exists_isLargestPositiveSet {ι γ : Type*} [Finite ι] [Fintype γ] [DecidableEq ι]
    [Nonempty ι] (v : ι → γ → ℝ) : ∃ S, IsLargestPositiveSet v S := by
  have := Fintype.ofFinite ι
  classical
  have hne : (Finset.univ.filter (IsSimultaneouslyPositive v)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨fun _ => Classical.arbitrary ι, by simp⟩⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  exact ⟨S, (Finset.mem_filter.mp hS).2,
    fun T hT => hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩

/-- For nonnegative item weights, if `∅` is a largest simultaneously positive set, every good
is worthless to every agent. -/
theorem IsLargestPositiveSet.eq_zero_of_empty {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) (h : IsLargestPositiveSet v ∅) :
    ∀ i g, v i g = 0 := by
  intro i g
  by_contra hne
  have hpos : 0 < v i g := lt_of_le_of_ne (hv i g) (Ne.symm hne)
  have hsp : IsSimultaneouslyPositive v {i} := by
    refine ⟨fun _ => i, fun j hj => ?_⟩
    rw [Finset.mem_singleton.mp hj]
    have hb : bundle (fun _ : γ => i) i = Finset.univ := by
      ext x
      simp [bundle]
    unfold value bundleValue
    rw [hb]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ => hv i x) (Finset.mem_univ g))
  have hc := h.2 _ hsp
  simp at hc

/-- **Entirely worthless goods.** For at least one agent and nonnegative weights, the
largest simultaneously positive set is empty exactly when every good is worthless to every
agent. -/
theorem isLargestPositiveSet_empty_iff {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    [Nonempty ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) :
    IsLargestPositiveSet v ∅ ↔ ∀ i g, v i g = 0 := by
  refine ⟨IsLargestPositiveSet.eq_zero_of_empty hv, fun h0 => ?_⟩
  refine ⟨⟨fun _ => Classical.arbitrary ι, by simp⟩, fun T hT => ?_⟩
  obtain ⟨W, hW⟩ := hT
  rw [Finset.card_empty, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro i hi
  have := hW i hi
  simp [value, bundleValue, h0] at this

/-! ### Redirecting goods into `S` -/

/-- Send every good that `B` gives to an agent outside `S` to the fixed agent `s`. -/
def redirectInto {ι γ : Type*} [DecidableEq ι] (S : Finset ι) (s : ι) (B : γ → ι) :
    γ → ι :=
  fun g => if B g ∈ S then B g else s

/-- If the fallback agent `s` belongs to `S`, a redirected allocation gives every good to a
member of `S`. -/
theorem redirectInto_mem {ι γ : Type*} [DecidableEq ι] {S : Finset ι} {s : ι}
    (hs : s ∈ S) (B : γ → ι) (g : γ) : redirectInto S s B g ∈ S := by
  unfold redirectInto
  split_ifs with h
  · exact h
  · exact hs

/-- Redirecting never removes a good from the bundle of a member of `S`. -/
theorem bundle_subset_redirectInto {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {S : Finset ι} {s : ι} (B : γ → ι) {i : ι} (hi : i ∈ S) :
    bundle B i ⊆ bundle (redirectInto S s B) i := by
  intro g hg
  simp only [bundle, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  simp [redirectInto, hg, hi]

/-- For nonnegative item weights, redirecting into `S` weakly raises the product of the
values of the members of `S`. -/
theorem prod_le_prod_redirectInto {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {S : Finset ι} {s : ι} (B : γ → ι) :
    ∏ i ∈ S, value v B i ≤ ∏ i ∈ S, value v (redirectInto S s B) i :=
  Finset.prod_le_prod₀ (fun i _ => value_nonneg_of_forall_nonneg hv B i)
    (fun _ hi => value_mono_of_bundle_subset hv (bundle_subset_redirectInto B hi))

/-! ### Structure of a source outcome -/

/-- For nonnegative item weights, in a source outcome `A` maximizes the product over `S`
against every allocation, not only against allocations into `S`. -/
theorem IsSourceMaxNashWelfareFor.prod_le {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {S : Finset ι} {A : γ → ι}
    (h : IsSourceMaxNashWelfareFor v S A) (B : γ → ι) :
    ∏ i ∈ S, value v B i ≤ ∏ i ∈ S, value v A i := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  exact (prod_le_prod_redirectInto hv (s := s) B).trans (h.2.2 _ (redirectInto_mem hs B))

/-- For nonnegative item weights, in a source outcome every member of `S` has positive
value. -/
theorem IsSourceMaxNashWelfareFor.value_pos {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {S : Finset ι} {A : γ → ι}
    (h : IsSourceMaxNashWelfareFor v S A) : ∀ i ∈ S, 0 < value v A i := by
  obtain ⟨W, hW⟩ := h.1.1
  have hprod : 0 < ∏ i ∈ S, value v A i :=
    lt_of_lt_of_le (Finset.prod_pos hW) (h.prod_le hv W)
  intro i hi
  rcases (value_nonneg_of_forall_nonneg hv A i).lt_or_eq with h' | h'
  · exact h'
  · rw [Finset.prod_eq_zero hi h'.symm] at hprod
    exact absurd hprod (lt_irrefl 0)

/-- For nonnegative item weights, in a source outcome the positive agents are exactly the
members of `S`. -/
theorem IsSourceMaxNashWelfareFor.positiveAgents_eq {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {S : Finset ι} {A : γ → ι}
    (h : IsSourceMaxNashWelfareFor v S A) : positiveAgents v A = S := by
  ext i
  rw [mem_positiveAgents]
  refine ⟨fun hi => ?_, h.value_pos hv i⟩
  by_contra hni
  rw [value, bundle_eq_empty_of_forall_mem h.2.1 hni, bundleValue_empty] at hi
  exact lt_irrefl 0 hi

/-! ### Existence -/

/-- **Existence for every stage-1 choice.** For arbitrary real weights and *any* largest
simultaneously positive set `S` (any tie-breaking), the source's stage 2 has a solution,
provided `S` is nonempty or there are no goods. -/
theorem IsLargestPositiveSet.exists_isSourceMaxNashWelfareFor {ι γ : Type*} [Finite ι]
    [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ} {S : Finset ι}
    (hS : IsLargestPositiveSet v S) (hne : S.Nonempty ∨ IsEmpty γ) :
    ∃ A, IsSourceMaxNashWelfareFor v S A := by
  classical
  have := Fintype.ofFinite ι
  have hB0 : ∃ B : γ → ι, ∀ g, B g ∈ S := by
    rcases hne with ⟨s, hs⟩ | hγ
    · exact ⟨fun _ => s, fun _ => hs⟩
    · exact ⟨fun g => (hγ.false g).elim, fun g => (hγ.false g).elim⟩
  obtain ⟨B0, hB0⟩ := hB0
  have hF : ((Finset.univ : Finset (γ → ι)).filter (fun B => ∀ g, B g ∈ S)).Nonempty :=
    ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image _ (fun B => ∏ i ∈ S, value v B i) hF
  exact ⟨A, hS, (Finset.mem_filter.mp hA).2,
    fun B hB => hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)⟩

/-- For arbitrary real weights, the source solution with stage-1 choice `S = ∅` selects some
allocation exactly when `∅` is a largest simultaneously positive set and there are no
goods. -/
theorem exists_isSourceMaxNashWelfareFor_empty_iff {ι γ : Type*} [Finite ι] [Fintype γ]
    [DecidableEq ι] (v : ι → γ → ℝ) :
    (∃ A, IsSourceMaxNashWelfareFor v ∅ A) ↔ IsLargestPositiveSet v ∅ ∧ IsEmpty γ := by
  constructor
  · rintro ⟨A, hS, hA, -⟩
    exact ⟨hS, ⟨fun g => by simpa using hA g⟩⟩
  · rintro ⟨hS, hγ⟩
    exact hS.exists_isSourceMaxNashWelfareFor (Or.inr hγ)

/-- **Exact domain of the literal source solution.** For at least one agent and nonnegative
item weights, a source MNW allocation exists exactly when some agent values some good
positively or there are no goods. -/
theorem exists_isSourceMaxNashWelfare_iff {ι γ : Type*} [Finite ι] [Fintype γ]
    [DecidableEq ι] [Nonempty ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) :
    (∃ A, IsSourceMaxNashWelfare v A) ↔ (∃ i g, 0 < v i g) ∨ IsEmpty γ := by
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨A, S, h⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact Or.inr ((exists_isSourceMaxNashWelfareFor_empty_iff v).mp ⟨A, h⟩).2
    · left
      have hp := h.value_pos hv i hi
      by_contra hno
      simp only [not_exists, not_lt] at hno
      have hle : value v A i ≤ 0 :=
        Finset.sum_nonpos fun g _ => hno i g
      exact absurd hp (not_lt.mpr hle)
  · intro hcase
    obtain ⟨S, hS⟩ := exists_isLargestPositiveSet v
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rcases hcase with ⟨i, g, hpos⟩ | hγ
      · exact absurd (hS.eq_zero_of_empty hv i g) (ne_of_gt hpos)
      · obtain ⟨A, hA⟩ := hS.exists_isSourceMaxNashWelfareFor (Or.inr hγ)
        exact ⟨A, _, hA⟩
    · obtain ⟨A, hA⟩ := hS.exists_isSourceMaxNashWelfareFor (Or.inl hne)
      exact ⟨A, S, hA⟩

/-- For at least one agent and arbitrary real weights, the completed solution selects some
allocation. -/
theorem exists_isCompletedSourceMaxNashWelfare {ι γ : Type*} [Finite ι] [Fintype γ]
    [DecidableEq ι] [Nonempty ι] (v : ι → γ → ℝ) :
    ∃ A, IsCompletedSourceMaxNashWelfare v A := by
  have := Fintype.ofFinite ι
  obtain ⟨S, hS⟩ := exists_isLargestPositiveSet (γ := γ) v
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => Classical.arbitrary ι, Or.inr hS⟩
  · obtain ⟨A, hA⟩ := hS.exists_isSourceMaxNashWelfareFor (Or.inl hne)
    exact ⟨A, Or.inl ⟨S, hA⟩⟩

/-! ### Positive per-agent rescaling -/

/-- Multiply the valuation of every agent in `S` by `K`; agents outside `S` keep theirs. -/
def scaleOn {ι γ : Type*} [DecidableEq ι] (S : Finset ι) (K : ℝ) (v : ι → γ → ℝ) :
    ι → γ → ℝ :=
  fun i g => (if i ∈ S then K else 1) * v i g

/-- Rescaling agent `i`'s weights by `c i` rescales its bundle values by `c i`. -/
theorem bundleValue_scale {ι γ : Type*} (c : ι → ℝ) (v : ι → γ → ℝ) (i : ι)
    (B : Finset γ) : bundleValue (fun i g => c i * v i g) i B = c i * bundleValue v i B := by
  unfold bundleValue
  rw [Finset.mul_sum]

/-- Rescaling agent `i`'s weights by `c i` rescales its own value by `c i`. -/
theorem value_scale {ι γ : Type*} [Fintype γ] [DecidableEq ι] (c : ι → ℝ)
    (v : ι → γ → ℝ) (A : γ → ι) (i : ι) :
    value (fun i g => c i * v i g) A i = c i * value v A i :=
  bundleValue_scale c v i _

/-- EF1 is invariant under positive per-agent rescaling of the valuations. -/
theorem isEF1_scale_iff {ι γ : Type*} [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    {v : ι → γ → ℝ} {A : γ → ι} (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    IsEF1 (fun i g => c i * v i g) A ↔ IsEF1 v A := by
  constructor
  · intro h i j hne
    obtain ⟨g, hg, hle⟩ := h i j hne
    rw [bundleValue_scale, value_scale] at hle
    exact ⟨g, hg, le_of_mul_le_mul_left hle (hc i)⟩
  · intro h i j hne
    obtain ⟨g, hg, hle⟩ := h i j hne
    refine ⟨g, hg, ?_⟩
    rw [bundleValue_scale, value_scale]
    exact mul_le_mul_of_nonneg_left hle (hc i).le

/-- Pareto optimality is invariant under positive per-agent rescaling of the valuations. -/
theorem isParetoOptimal_scale_iff {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} {A : γ → ι} (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    IsParetoOptimal (fun i g => c i * v i g) A ↔ IsParetoOptimal v A := by
  constructor
  · rintro h ⟨B, hle, j, hlt⟩
    refine h ⟨B, fun i => ?_, j, ?_⟩
    · rw [value_scale, value_scale]
      exact mul_le_mul_of_nonneg_left (hle i) (hc i).le
    · rw [value_scale, value_scale]
      exact mul_lt_mul_of_pos_left hlt (hc j)
  · rintro h ⟨B, hle, j, hlt⟩
    refine h ⟨B, fun i => ?_, j, ?_⟩
    · have := hle i
      rw [value_scale, value_scale] at this
      exact le_of_mul_le_mul_left this (hc i)
    · have := hlt
      rw [value_scale, value_scale] at this
      exact lt_of_mul_lt_mul_left this (hc j).le

/-- Positive rescaling does not change which agents have positive value. -/
theorem positiveAgents_scale {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (c : ι → ℝ) (hc : ∀ i, 0 < c i) (B : γ → ι) :
    positiveAgents (fun i g => c i * v i g) B = positiveAgents v B := by
  ext i
  rw [mem_positiveAgents, mem_positiveAgents, value_scale]
  exact ⟨fun h => pos_of_mul_pos_right h (hc i).le, fun h => mul_pos (hc i) h⟩

/-- Positive rescaling multiplies the positive-agent product by the product of the scale
factors over the positive agents. -/
theorem positiveWelfare_scale {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (c : ι → ℝ) (hc : ∀ i, 0 < c i) (B : γ → ι) :
    positiveWelfare (fun i g => c i * v i g) B =
      (∏ i ∈ positiveAgents v B, c i) * positiveWelfare v B := by
  unfold positiveWelfare
  rw [positiveAgents_scale c hc B, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => value_scale c v B i

/-- **Rescaling bridge.** For nonnegative item weights and a source outcome `(S, A)`, there
is a common factor `K ≥ 1` on the valuations of the agents in `S` for which `A` is a global
`IsMaxNashWelfare` allocation. -/
theorem IsSourceMaxNashWelfareFor.exists_isMaxNashWelfare_scaleOn {ι γ : Type*} [Fintype ι]
    [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {S : Finset ι}
    {A : γ → ι} (h : IsSourceMaxNashWelfareFor v S A) :
    ∃ K : ℝ, 1 ≤ K ∧ IsMaxNashWelfare (scaleOn S K v) A := by
  classical
  have hP : 0 < ∏ i ∈ S, value v A i := Finset.prod_pos (h.value_pos hv)
  obtain ⟨Bmax, -, hBmax⟩ := Finset.exists_max_image (Finset.univ : Finset (γ → ι))
    (positiveWelfare v) ⟨A, Finset.mem_univ _⟩
  obtain ⟨K, hK1, hMK⟩ : ∃ K : ℝ, 1 ≤ K ∧
      positiveWelfare v Bmax ≤ K * ∏ i ∈ S, value v A i := by
    refine ⟨max 1 (positiveWelfare v Bmax / ∏ i ∈ S, value v A i), le_max_left _ _, ?_⟩
    have hd := le_max_right 1 (positiveWelfare v Bmax / ∏ i ∈ S, value v A i)
    rwa [div_le_iff₀ hP] at hd
  refine ⟨K, hK1, ?_⟩
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hK1
  obtain ⟨c, hcdef⟩ : ∃ c : ι → ℝ, c = fun i => if i ∈ S then K else 1 := ⟨_, rfl⟩
  have hcpos : ∀ i, 0 < c i := by
    intro i
    rw [hcdef]
    dsimp only
    split_ifs
    · exact hKpos
    · exact one_pos
  have hscale : scaleOn S K v = fun i g => c i * v i g := by
    rw [hcdef]
    rfl
  have hprodc : ∀ T : Finset ι, ∏ i ∈ T, c i = K ^ (T ∩ S).card := by
    intro T
    rw [hcdef, Finset.prod_ite_mem, Finset.prod_const]
  have hposA := h.positiveAgents_eq hv
  have hWA : positiveWelfare v A = ∏ i ∈ S, value v A i := by
    unfold positiveWelfare
    rw [hposA]
  rw [hscale]
  intro B
  rw [positiveAgents_scale c hcpos, positiveAgents_scale c hcpos, hposA]
  refine ⟨h.1.card_positiveAgents_le B, fun hcard => ?_⟩
  rw [positiveWelfare_scale c hcpos, positiveWelfare_scale c hcpos, hposA,
    hprodc (positiveAgents v B), hprodc S, Finset.inter_self, hWA]
  have hWB0 : 0 ≤ positiveWelfare v B := (positiveWelfare_pos v B).le
  by_cases hTS : positiveAgents v B = S
  · rw [hTS, Finset.inter_self]
    have hle : positiveWelfare v B ≤ ∏ i ∈ S, value v A i := by
      have := h.prod_le hv B
      unfold positiveWelfare
      rwa [hTS]
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg hKpos.le _)
  · have hlt : (positiveAgents v B ∩ S).card < S.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.inter_subset_right, fun hsub => hTS ?_⟩
      have hST : S ⊆ positiveAgents v B := fun x hx => (Finset.mem_inter.mp (hsub hx)).1
      exact (Finset.eq_of_subset_of_card_le hST hcard.le).symm
    have hWB : positiveWelfare v B ≤ positiveWelfare v Bmax := hBmax B (Finset.mem_univ _)
    have hpow : 0 ≤ K ^ (positiveAgents v B ∩ S).card := pow_nonneg hKpos.le _
    calc K ^ (positiveAgents v B ∩ S).card * positiveWelfare v B
        ≤ K ^ (positiveAgents v B ∩ S).card * (K * ∏ i ∈ S, value v A i) :=
          mul_le_mul_of_nonneg_left (hWB.trans hMK) hpow
      _ = K ^ ((positiveAgents v B ∩ S).card + 1) * ∏ i ∈ S, value v A i := by ring
      _ ≤ K ^ S.card * ∏ i ∈ S, value v A i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 (by omega)) hP.le

/-! ### Theorem 3.2 for the source solution -/

/-- The scale factors of `scaleOn` are positive for `K ≥ 1`. -/
theorem scaleOn_factor_pos {ι : Type*} [DecidableEq ι] (S : Finset ι) {K : ℝ} (hK : 1 ≤ K)
    (i : ι) : 0 < (if i ∈ S then K else 1 : ℝ) := by
  split_ifs
  · exact lt_of_lt_of_le one_pos hK
  · exact one_pos

/-- **Theorem 3.2 (EF1), source form.** For nonnegative item weights, every
allocation selected by the two-stage source solution, for any choice of largest
simultaneously positive set, is EF1. -/
theorem IsSourceMaxNashWelfareFor.isEF1 {ι γ : Type*} [Finite ι] [Fintype γ]
    [DecidableEq γ] [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g)
    {S : Finset ι} {A : γ → ι} (h : IsSourceMaxNashWelfareFor v S A) : IsEF1 v A := by
  have := Fintype.ofFinite ι
  obtain ⟨K, hK1, hMNW⟩ := h.exists_isMaxNashWelfare_scaleOn hv
  have hv' : ∀ i g, 0 ≤ scaleOn S K v i g :=
    fun i g => mul_nonneg (scaleOn_factor_pos S hK1 i).le (hv i g)
  exact (isEF1_scale_iff _ (scaleOn_factor_pos S hK1)).mp (isEF1_of_isMaxNashWelfare hv' hMNW)

/-- **Theorem 3.2 (Pareto optimality), source form.** For nonnegative item weights, every
allocation selected by the two-stage source solution, for any choice of largest
simultaneously positive set, is Pareto optimal. -/
theorem IsSourceMaxNashWelfareFor.isParetoOptimal {ι γ : Type*} [Finite ι] [Fintype γ]
    [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {S : Finset ι} {A : γ → ι}
    (h : IsSourceMaxNashWelfareFor v S A) : IsParetoOptimal v A := by
  have := Fintype.ofFinite ι
  obtain ⟨K, hK1, hMNW⟩ := h.exists_isMaxNashWelfare_scaleOn hv
  have hv' : ∀ i g, 0 ≤ scaleOn S K v i g :=
    fun i g => mul_nonneg (scaleOn_factor_pos S hK1 i).le (hv i g)
  exact (isParetoOptimal_scale_iff _ (scaleOn_factor_pos S hK1)).mp
    (isParetoOptimal_of_isMaxNashWelfare _ hv' hMNW)

/-- Theorem 3.2 for `IsSourceMaxNashWelfare`: for nonnegative item weights, every source MNW
allocation is EF1. -/
theorem IsSourceMaxNashWelfare.isEF1 {ι γ : Type*} [Finite ι] [Fintype γ]
    [DecidableEq γ] [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι}
    (h : IsSourceMaxNashWelfare v A) : IsEF1 v A :=
  h.elim fun _ hS => hS.isEF1 hv

/-- Theorem 3.2 for `IsSourceMaxNashWelfare`: for nonnegative item weights, every source MNW
allocation is Pareto optimal. -/
theorem IsSourceMaxNashWelfare.isParetoOptimal {ι γ : Type*} [Finite ι] [Fintype γ]
    [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι}
    (h : IsSourceMaxNashWelfare v A) : IsParetoOptimal v A :=
  h.elim fun _ hS => hS.isParetoOptimal hv

/-- If every good is worthless to every agent, every allocation is EF1. -/
theorem isEF1_of_forall_eq_zero {ι γ : Type*} [Fintype γ] [DecidableEq γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (h0 : ∀ i g, v i g = 0) (A : γ → ι) : IsEF1 v A := by
  rintro i j ⟨g, hg⟩
  exact ⟨g, hg, by simp [bundleValue, value, h0]⟩

/-- If every good is worthless to every agent, every allocation is Pareto optimal. -/
theorem isParetoOptimal_of_forall_eq_zero {ι γ : Type*} [Fintype γ] [DecidableEq ι]
    {v : ι → γ → ℝ} (h0 : ∀ i g, v i g = 0) (A : γ → ι) : IsParetoOptimal v A := by
  rintro ⟨B, -, j, hj⟩
  simp [value, bundleValue, h0] at hj

/-- For nonnegative item weights, every allocation selected by the completed solution is
EF1. -/
theorem IsCompletedSourceMaxNashWelfare.isEF1 {ι γ : Type*} [Finite ι] [Fintype γ]
    [DecidableEq γ] [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι}
    (h : IsCompletedSourceMaxNashWelfare v A) : IsEF1 v A := by
  rcases h with h | h0
  · exact h.isEF1 hv
  · exact isEF1_of_forall_eq_zero (h0.eq_zero_of_empty hv) A

/-- For nonnegative item weights, every allocation selected by the completed solution is
Pareto optimal. -/
theorem IsCompletedSourceMaxNashWelfare.isParetoOptimal {ι γ : Type*} [Finite ι]
    [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι}
    (h : IsCompletedSourceMaxNashWelfare v A) : IsParetoOptimal v A := by
  rcases h with h | h0
  · exact h.isParetoOptimal hv
  · exact isParetoOptimal_of_forall_eq_zero (h0.eq_zero_of_empty hv) A

/-- **Theorem 3.2, packaged.** For at least one agent and nonnegative item weights:
the completed source solution selects some allocation, and every selected allocation is
EF1 and Pareto optimal. -/
theorem exists_isCompletedSourceMaxNashWelfare_isEF1_isParetoOptimal {ι γ : Type*}
    [Finite ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι] [Nonempty ι]
    {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) :
    (∃ A, IsCompletedSourceMaxNashWelfare v A) ∧
      ∀ A, IsCompletedSourceMaxNashWelfare v A → IsEF1 v A ∧ IsParetoOptimal v A :=
  ⟨exists_isCompletedSourceMaxNashWelfare v, fun _ h => ⟨h.isEF1 hv, h.isParetoOptimal hv⟩⟩

/-! ### Bridges to the global refined rule -/

/-- For nonnegative item weights, an `IsMaxNashWelfare` allocation that gives every good to a
positive agent is selected by the source solution for its own positive set. -/
theorem isSourceMaxNashWelfareFor_of_isMaxNashWelfare {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι}
    (hA : IsMaxNashWelfare v A) (hsupp : ∀ g, A g ∈ positiveAgents v A) :
    IsSourceMaxNashWelfareFor v (positiveAgents v A) A := by
  refine ⟨⟨isSimultaneouslyPositive_positiveAgents v A, fun T hT => ?_⟩, hsupp,
    fun B hB => ?_⟩
  · obtain ⟨W, hW⟩ := hT
    exact (Finset.card_le_card fun i hi => (mem_positiveAgents v W i).mpr (hW i hi)).trans
      (hA W).1
  · have hsub : positiveAgents v B ⊆ positiveAgents v A := by
      intro i hi
      by_contra hni
      rw [mem_positiveAgents, value, bundle_eq_empty_of_forall_mem hB hni,
        bundleValue_empty] at hi
      exact lt_irrefl 0 hi
    by_cases heq : positiveAgents v B = positiveAgents v A
    · have := (hA B).2 (by rw [heq])
      unfold positiveWelfare at this
      rwa [heq] at this
    · obtain ⟨i, hiA, hiB⟩ :=
        Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)
      have hz : value v B i = 0 := le_antisymm
        (not_lt.mp fun hp => hiB ((mem_positiveAgents v B i).mpr hp))
        (value_nonneg_of_forall_nonneg hv B i)
      rw [Finset.prod_eq_zero hiA hz]
      exact (positiveWelfare_pos v A).le

/-- For nonnegative item weights, an allocation selected by the source solution for
`S = univ` is an `IsMaxNashWelfare` allocation. -/
theorem IsSourceMaxNashWelfareFor.isMaxNashWelfare_of_eq_univ {ι γ : Type*} [Fintype ι]
    [Fintype γ] [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g) {A : γ → ι}
    (h : IsSourceMaxNashWelfareFor v Finset.univ A) : IsMaxNashWelfare v A := by
  have hpos := h.positiveAgents_eq hv
  intro B
  rw [hpos]
  refine ⟨Finset.card_le_card (Finset.subset_univ _), fun hcard => ?_⟩
  have hB : positiveAgents v B = Finset.univ :=
    Finset.eq_univ_of_card _ (hcard.trans Finset.card_univ)
  unfold positiveWelfare
  rw [hB, hpos]
  exact h.2.2 B fun _ => Finset.mem_univ _

/-- **Positive case.** For nonnegative item weights, if some allocation gives every agent
positive value, an allocation is selected by the source solution for `S = univ` exactly
when it is an `IsMaxNashWelfare` allocation. -/
theorem isSourceMaxNashWelfareFor_univ_iff {ι γ : Type*} [Fintype ι] [Fintype γ]
    [DecidableEq ι] {v : ι → γ → ℝ} (hv : ∀ i g, 0 ≤ v i g)
    (hfull : ∃ B : γ → ι, ∀ i, 0 < value v B i) (A : γ → ι) :
    IsSourceMaxNashWelfareFor v Finset.univ A ↔ IsMaxNashWelfare v A := by
  refine ⟨fun h => h.isMaxNashWelfare_of_eq_univ hv, fun hA => ?_⟩
  obtain ⟨B, hB⟩ := hfull
  have hBuniv : positiveAgents v B = Finset.univ := by
    ext i
    simp [mem_positiveAgents, hB i]
  have hAuniv : positiveAgents v A = Finset.univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    have := (hA B).1
    rwa [hBuniv, Finset.card_univ] at this
  have := isSourceMaxNashWelfareFor_of_isMaxNashWelfare hv hA
    (fun g => by rw [hAuniv]; exact Finset.mem_univ _)
  rwa [hAuniv] at this

/-! ### The different-stage counterexample -/

/-- Two agents and one good: agent `0` values the good at `1`, agent `1` at `2`. -/
def twoStageGapVal : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 2

/-- The good goes to agent `0`, the agent who values it less. -/
def twoStageGapAlloc : Fin 1 → Fin 2 := fun _ => 0

/-- The good goes to agent `1`. -/
def twoStageGapRival : Fin 1 → Fin 2 := fun _ => 1

/-- Values in the counterexample: `1` and `0` under `twoStageGapAlloc`, `0` and `2` under
`twoStageGapRival`. -/
theorem twoStageGap_values :
    value twoStageGapVal twoStageGapAlloc 0 = 1 ∧ value twoStageGapVal twoStageGapAlloc 1 = 0 ∧
      value twoStageGapVal twoStageGapRival 0 = 0 ∧
        value twoStageGapVal twoStageGapRival 1 = 2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have ha0 : bundle twoStageGapAlloc 0 = Finset.univ := by decide
  have ha1 : bundle twoStageGapAlloc 1 = ∅ := by decide
  have hr0 : bundle twoStageGapRival 0 = ∅ := by decide
  have hr1 : bundle twoStageGapRival 1 = Finset.univ := by decide
  simp [value, bundleValue, ha0, ha1, hr0, hr1, twoStageGapVal, h10]

/-- Giving the good to agent `0` is selected by the source solution for `S = {0}`. -/
theorem twoStageGap_isSourceMaxNashWelfareFor :
    IsSourceMaxNashWelfareFor twoStageGapVal {0} twoStageGapAlloc := by
  obtain ⟨h0, -, -, -⟩ := twoStageGap_values
  refine ⟨⟨⟨twoStageGapAlloc, fun i hi => ?_⟩, fun T hT => ?_⟩, fun g => ?_, fun B hB => ?_⟩
  · rw [Finset.mem_singleton.mp hi, h0]
    exact one_pos
  · simpa using hT.card_le
  · exact Finset.mem_singleton_self 0
  · have hBA : B = twoStageGapAlloc := funext fun g => Finset.mem_singleton.mp (hB g)
    rw [hBA]

/-- Giving the good to agent `0` is not an `IsMaxNashWelfare` allocation. -/
theorem twoStageGap_not_isMaxNashWelfare :
    ¬ IsMaxNashWelfare twoStageGapVal twoStageGapAlloc := by
  obtain ⟨h0, h1, r0, r1⟩ := twoStageGap_values
  have hA : positiveAgents twoStageGapVal twoStageGapAlloc = {0} := by
    ext i
    rw [mem_positiveAgents, Finset.mem_singleton]
    fin_cases i <;> simp [h0, h1]
  have hR : positiveAgents twoStageGapVal twoStageGapRival = {1} := by
    ext i
    rw [mem_positiveAgents, Finset.mem_singleton]
    fin_cases i <;> simp [r0, r1]
  intro h
  have hle := (h twoStageGapRival).2 (by rw [hA, hR]; rfl)
  simp only [positiveWelfare, hA, hR, Finset.prod_singleton, h0, r1] at hle
  norm_num at hle

/-- There are nonnegative item weights on two agents and one good and an allocation that is
a source MNW allocation but not an `IsMaxNashWelfare` allocation. -/
theorem exists_isSourceMaxNashWelfare_not_isMaxNashWelfare :
    ∃ (v : Fin 2 → Fin 1 → ℝ) (A : Fin 1 → Fin 2),
      (∀ i g, 0 ≤ v i g) ∧ IsSourceMaxNashWelfare v A ∧ ¬ IsMaxNashWelfare v A := by
  refine ⟨twoStageGapVal, twoStageGapAlloc, fun i g => ?_,
    ⟨_, twoStageGap_isSourceMaxNashWelfareFor⟩, twoStageGap_not_isMaxNashWelfare⟩
  unfold twoStageGapVal
  split_ifs <;> norm_num

end

end MathlibExt.GameTheory.FairDivision.Indivisible
