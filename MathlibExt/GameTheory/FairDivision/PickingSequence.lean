/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Defs
public import MathlibExt.GameTheory.FairDivision.WeightedEnvyFreeness

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted envy-freeness of picking sequences

A picking sequence assigns an agent to each turn. In a run, that agent takes a highest-valued
remaining good, using a fixed priority to resolve ties. The prefix counts characterize when
every run for nonnegative additive valuations produces a weighted envy-free allocation with
parameters `x` and `1 - x`.

The characterization and proof are promoted from the Formal-Math repository's FormalizedPapers
formalization of Chakraborty, Segal-Halevi and Suksompong,
*Weighted fairness notions for indivisible items revisited*, Theorem 3.4.
-/

set_option autoImplicit false

namespace MathlibExt.GameTheory.FairDivision.Indivisible.PickingSequence

open Finset
open scoped NNReal

/-- The number of turns assigned to `i` among the first `k` turns of the sequence. -/
@[expose] public def prefixCount {ι : Type*} [DecidableEq ι] {m : ℕ}
    (π : Fin m → ι) (k : ℕ) (i : ι) : ℕ :=
  (univ.filter fun t => t.val < k ∧ π t = i).card

/-- The prefix count is the cardinality of the turns before `k` assigned to the agent. -/
public theorem prefixCount_eq_card_filter {ι : Type*} [DecidableEq ι] {m : ℕ}
    (π : Fin m → ι) (k : ℕ) (i : ι) :
    prefixCount π k i = (univ.filter fun t => t.val < k ∧ π t = i).card :=
  rfl

/-- The allocation induced by a pick order `σ`. Good `g` goes to the agent who picks on
turn `σ.symm g`. -/
@[expose] public def allocation {ι : Type*} {m : ℕ}
    (π : Fin m → ι) (σ : Equiv.Perm (Fin m)) : Fin m → ι :=
  π ∘ σ.symm

/-- The good picked on turn `t` goes to the agent assigned to that turn. -/
@[simp] public theorem allocation_apply_pick {ι : Type*} {m : ℕ}
    (π : Fin m → ι) (σ : Equiv.Perm (Fin m)) (t : Fin m) :
    allocation π σ (σ t) = π t := by
  simp [allocation]

/-- The bundle of an agent consists of the goods they pick on their assigned turns. -/
public theorem bundle_allocation {ι : Type*} [DecidableEq ι] {m : ℕ}
    (π : Fin m → ι) (σ : Equiv.Perm (Fin m)) (i : ι) :
    bundle (allocation π σ) i = (univ.filter fun t => π t = i).image σ := by
  ext g
  simp only [bundle, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    exact ⟨σ.symm g, h, σ.apply_symm_apply g⟩
  · rintro ⟨t, ht, rfl⟩
    simpa only [allocation_apply_pick] using ht

/-- An order `σ` is a run if each pick maximizes the current agent's utility among the goods
remaining on its turn. Among equal-valued goods, a smaller `priority` rank wins. -/
@[expose] public def IsRun {ι : Type*} {m : ℕ} (π : Fin m → ι) (u : ι → Fin m → ℝ≥0)
    (priority σ : Equiv.Perm (Fin m)) : Prop :=
  ∀ t s : Fin m, t ≤ s →
    u (π t) (σ s) ≤ u (π t) (σ t) ∧
      (u (π t) (σ s) = u (π t) (σ t) → priority (σ t) ≤ priority (σ s))

/-- A run is characterized by the greedy utility comparison and the priority comparison
against every good still available at each turn. -/
public theorem isRun_iff {ι : Type*} {m : ℕ} {π : Fin m → ι} {u : ι → Fin m → ℝ≥0}
    {priority σ : Equiv.Perm (Fin m)} :
    IsRun π u priority σ ↔
      ∀ t s : Fin m, t ≤ s →
        u (π t) (σ s) ≤ u (π t) (σ t) ∧
          (u (π t) (σ s) = u (π t) (σ t) → priority (σ t) ≤ priority (σ s)) :=
  Iff.rfl

/-- Every run with the given priority produces a weighted envy-free allocation for every
nonnegative additive utility profile. Utilities of individual goods are coerced to real values
for the allocation's additive valuations. -/
@[expose] public def GuaranteesWeightedEnvyFreeness {ι : Type*} [DecidableEq ι] {m : ℕ}
    (π : Fin m → ι) (w : ι → ℝ) (x y : ℝ) (priority : Equiv.Perm (Fin m)) : Prop :=
  ∀ (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)),
    IsRun π u priority σ → IsWeightedEnvyFree w x y (fun i g => (u i g : ℝ)) (allocation π σ)

/-- A sequence guarantees weighted envy-freeness exactly when every valid run has a
weighted envy-free allocation. -/
public theorem guaranteesWeightedEnvyFreeness_iff {ι : Type*} [DecidableEq ι] {m : ℕ}
    {π : Fin m → ι} {w : ι → ℝ} {x y : ℝ} {priority : Equiv.Perm (Fin m)} :
    GuaranteesWeightedEnvyFreeness π w x y priority ↔
      ∀ (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)),
        IsRun π u priority σ → IsWeightedEnvyFree w x y (fun i g => (u i g : ℝ)) (allocation π σ) :=
  Iff.rfl

private lemma prefix_inequality_iff (wi wj x a b : ℝ) (hj : 0 < wj) :
    wi / wj * (b - x) ≤ a + (1 - x) ↔
      wi * b - wj * a ≤ wj * (1 - x) + wi * x := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hj]
  constructor <;> intro h <;> nlinarith only [h]

private lemma fairness_inequality_iff (wi wj x a b z : ℝ) (hi : 0 < wi) (hj : 0 < wj) :
    (b - x * z) / wj ≤ (a + (1 - x) * z) / wi ↔
      wi * b - wj * a ≤ (wj * (1 - x) + wi * x) * z := by
  rw [div_le_div_iff₀ hj hi]
  constructor <;> intro h <;> nlinarith only [h]

private lemma allowance_nonneg (wi wj x : ℝ) (hi : 0 ≤ wi) (hj : 0 ≤ wj)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ wj * (1 - x) + wi * x :=
  add_nonneg (mul_nonneg hj (sub_nonneg.mpr hx1)) (mul_nonneg hi hx0)

private lemma prefix_weighted_sum (a q : ℕ → ℝ) (C : ℝ) (m : ℕ)
    (hprefix : ∀ k ≤ m, (∑ t ∈ range k, a t) ≤ C)
    (hq : ∀ k < m, q (k + 1) ≤ q k) :
    (∑ t ∈ range m, a t * q t) + (C - ∑ t ∈ range m, a t) * q m ≤ C * q 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hi := ih (fun k hk => hprefix k (Nat.le_trans hk (Nat.le_succ m)))
        (fun k hk => hq k (Nat.lt_trans hk (Nat.lt_succ_self m)))
      have hp := hprefix (m + 1) le_rfl
      rw [sum_range_succ] at hp
      rw [sum_range_succ, sum_range_succ]
      calc
        (∑ t ∈ range m, a t * q t) + a m * q m +
            (C - ((∑ t ∈ range m, a t) + a m)) * q (m + 1)
            ≤ (∑ t ∈ range m, a t * q t) + a m * q m +
                (C - ((∑ t ∈ range m, a t) + a m)) * q m :=
          add_le_add_right (mul_le_mul_of_nonneg_left (hq m (Nat.lt_succ_self m))
            (sub_nonneg.mpr hp)) _
        _ = (∑ t ∈ range m, a t * q t) + (C - ∑ t ∈ range m, a t) * q m := by ring
        _ ≤ C * q 0 := hi

private lemma sum_prefix_eq_range {m : ℕ} (f : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    (∑ t ∈ univ.filter (fun t : Fin m => t.val < k), f t) =
      ∑ s ∈ range k, if hs : s < m then f ⟨s, hs⟩ else 0 := by
  apply sum_bij (fun t _ => t.val)
  · intro t ht
    exact mem_range.mpr (mem_filter.mp ht).2
  · intro a ha b hb hab
    exact Fin.ext hab
  · intro s hs
    have hsk := mem_range.mp hs
    refine ⟨⟨s, Nat.lt_of_lt_of_le hsk hk⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact hsk
  · intro t ht
    simp only [dite_eq_left t.isLt, Fin.eta]

private lemma sum_prefix_agent {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι) (k : ℕ)
    (i : ι) (z : ℝ) :
    (∑ t ∈ univ.filter (fun t : Fin m => t.val < k), if π t = i then z else 0) =
      z * (prefixCount π k i : ℝ) := by
  rw [← sum_filter]
  simp [prefixCount, filter_filter, mul_comm]

private lemma sum_prefix_difference {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι) (k : ℕ)
    (i j : ι) (wi wj : ℝ) :
    (∑ t ∈ univ.filter (fun t : Fin m => t.val < k),
      ((if π t = j then wi else 0) - (if π t = i then wj else 0))) =
      wi * (prefixCount π k j : ℝ) - wj * (prefixCount π k i : ℝ) := by
  rw [sum_sub_distrib, sum_prefix_agent, sum_prefix_agent]

private lemma bundleValue_allocation_eq_sum {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (σ : Equiv.Perm (Fin m)) (u : ι → Fin m → ℝ≥0) (i j : ι) :
    bundleValue (fun a g => (u a g : ℝ)) i (bundle (allocation π σ) j) =
      ∑ t : Fin m, if π t = j then (u i (σ t) : ℝ) else 0 := by
  unfold bundleValue
  rw [bundle_allocation, sum_image σ.injective.injOn, sum_filter]

private noncomputable def futureValue {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) (i j : ι)
    (k : ℕ) : ℝ≥0 :=
  (univ.filter fun t : Fin m => k ≤ t.val ∧ π t = j).sup fun t => u i (σ t)

private lemma futureValue_antitone {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) (i j : ι) :
    Antitone (futureValue π u σ i j) := by
  intro k l hkl
  apply sup_mono
  intro t ht
  rcases mem_filter.mp ht with ⟨ht, hlt, htj⟩
  exact mem_filter.mpr ⟨ht, Nat.le_trans hkl hlt, htj⟩

private lemma futureValue_end {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) (i j : ι) :
    futureValue π u σ i j m = 0 := by
  have he : (univ.filter fun t : Fin m => m ≤ t.val ∧ π t = j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact (Nat.not_le_of_gt t.isLt) (mem_filter.mp ht).2.1
  simp [futureValue, he]

private lemma le_futureValue {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) (i j : ι)
    (t : Fin m) (htj : π t = j) :
    u i (σ t) ≤ futureValue π u σ i j t.val := by
  unfold futureValue
  apply le_sup (b := t)
  exact mem_filter.mpr ⟨mem_univ t, le_rfl, htj⟩

private lemma futureValue_le_pick {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) (i j : ι)
    {priority : Equiv.Perm (Fin m)} (hrun : IsRun π u priority σ)
    (t : Fin m) (hti : π t = i) :
    futureValue π u σ i j t.val ≤ u i (σ t) := by
  apply Finset.sup_le
  intro s hs
  have hts : t ≤ s := (mem_filter.mp hs).2.1
  simpa only [hti] using (hrun t s hts).1

private lemma futureValue_singleton {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) (i j : ι) :
    ∃ B : Finset (Fin m), B ⊆ bundle (allocation π σ) j ∧ B.card ≤ 1 ∧
      bundleValue (fun a g => (u a g : ℝ)) i B = (futureValue π u σ i j 0 : ℝ) := by
  classical
  let S := univ.filter fun t : Fin m => π t = j
  have hS : futureValue π u σ i j 0 = S.sup (fun t => u i (σ t)) := by
    simp [futureValue, S]
  by_cases hne : S.Nonempty
  · obtain ⟨t, ht, hmax⟩ := exists_mem_eq_sup S hne (fun t => u i (σ t))
    refine ⟨{σ t}, ?_, ?_, ?_⟩
    · apply singleton_subset_iff.mpr
      rw [bundle_allocation]
      exact mem_image.mpr ⟨t, ht, rfl⟩
    · simp
    · simp [bundleValue, hS, hmax]
  · have hempty : S = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅, empty_subset _, ?_, ?_⟩
    · simp
    · simp [bundleValue, hS, hempty]

private lemma fin_weighted_prefix_bound {m : ℕ} (f : Fin m → ℝ) (q : ℕ → ℝ) (C : ℝ)
    (hprefix : ∀ k ≤ m, (∑ t ∈ univ.filter (fun t : Fin m => t.val < k), f t) ≤ C)
    (hq : Antitone q) (hend : q m = 0) :
    (∑ t : Fin m, f t * q t.val) ≤ C * q 0 := by
  let a : ℕ → ℝ := fun k => if hk : k < m then f ⟨k, hk⟩ else 0
  have hp : ∀ k ≤ m, (∑ t ∈ range k, a t) ≤ C := by
    intro k hk
    rw [← sum_prefix_eq_range f hk]
    exact hprefix k hk
  have hb := prefix_weighted_sum a q C m hp (fun k _ => hq (Nat.le_succ k))
  rw [hend, mul_zero, add_zero] at hb
  have he : (∑ t : Fin m, f t * q t.val) = ∑ t ∈ range m, a t * q t := by
    calc
      (∑ t : Fin m, f t * q t.val) = ∑ t : Fin m, a t.val * q t.val := by
        apply sum_congr rfl
        intro t ht
        simp [a, t.isLt]
      _ = _ := Fin.sum_univ_eq_sum_range (fun k => a k * q k) m
  rw [he]
  exact hb

private lemma weighted_utility_bound {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (u : ι → Fin m → ℝ≥0) (σ : Equiv.Perm (Fin m)) (i j : ι)
    (wi wj C : ℝ) (hi : 0 ≤ wi) (hj : 0 ≤ wj) {priority : Equiv.Perm (Fin m)}
    (hrun : IsRun π u priority σ)
    (hprefix : ∀ k ≤ m,
      wi * (prefixCount π k j : ℝ) - wj * (prefixCount π k i : ℝ) ≤ C) :
    wi * bundleValue (fun a g => (u a g : ℝ)) i (bundle (allocation π σ) j) -
      wj * bundleValue (fun a g => (u a g : ℝ)) i (bundle (allocation π σ) i) ≤
        C * (futureValue π u σ i j 0 : ℝ) := by
  let f : Fin m → ℝ := fun t =>
    (if π t = j then wi else 0) - (if π t = i then wj else 0)
  let q : ℕ → ℝ := fun k => (futureValue π u σ i j k : ℝ)
  have hp : ∀ k ≤ m, (∑ t ∈ univ.filter (fun t : Fin m => t.val < k), f t) ≤ C := by
    intro k hk
    rw [show (∑ t ∈ univ.filter (fun t : Fin m => t.val < k), f t) =
      wi * (prefixCount π k j : ℝ) - wj * (prefixCount π k i : ℝ) from
        sum_prefix_difference π k i j wi wj]
    exact hprefix k hk
  have hq : Antitone q := fun k l hkl =>
    NNReal.coe_le_coe.mpr (futureValue_antitone π u σ i j hkl)
  have hend : q m = 0 := by simp [q, futureValue_end]
  have hb := fin_weighted_prefix_bound f q C hp hq hend
  have hterm : ∀ t : Fin m,
      wi * (if π t = j then (u i (σ t) : ℝ) else 0) -
        wj * (if π t = i then (u i (σ t) : ℝ) else 0) ≤ f t * q t.val := by
    intro t
    have hleft : wi * (if π t = j then (u i (σ t) : ℝ) else 0) ≤
        (if π t = j then wi else 0) * q t.val := by
      by_cases ht : π t = j
      · simp only [ite_eq_left ht]
        exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (le_futureValue π u σ i j t ht)) hi
      · simp [ht]
    have hright : (if π t = i then wj else 0) * q t.val ≤
        wj * (if π t = i then (u i (σ t) : ℝ) else 0) := by
      by_cases ht : π t = i
      · simp only [ite_eq_left ht]
        exact mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr (futureValue_le_pick π u σ i j hrun t ht)) hj
      · simp [ht]
    change _ ≤ ((if π t = j then wi else 0) - (if π t = i then wj else 0)) * q t.val
    rw [sub_mul]
    exact sub_le_sub hleft hright
  calc
    wi * bundleValue (fun a g => (u a g : ℝ)) i (bundle (allocation π σ) j) -
        wj * bundleValue (fun a g => (u a g : ℝ)) i (bundle (allocation π σ) i) =
        ∑ t : Fin m, (wi * (if π t = j then (u i (σ t) : ℝ) else 0) -
          wj * (if π t = i then (u i (σ t) : ℝ) else 0)) := by
      rw [bundleValue_allocation_eq_sum, bundleValue_allocation_eq_sum,
        mul_sum, mul_sum, sum_sub_distrib]
    _ ≤ ∑ t : Fin m, f t * q t.val := sum_le_sum (fun t _ => hterm t)
    _ ≤ C * (futureValue π u σ i j 0 : ℝ) := hb

private lemma prefix_conditions_sufficient {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (x : ℝ) (priority : Equiv.Perm (Fin m))
    (hp : ∀ k ≤ m, ∀ i j : ι,
      w i / w j * ((prefixCount π k j : ℝ) - x) ≤
        (prefixCount π k i : ℝ) + (1 - x)) :
    GuaranteesWeightedEnvyFreeness π w x (1 - x) priority := by
  intro u σ hrun i j
  obtain ⟨B, hBsub, hBcard, hBval⟩ := futureValue_singleton π u σ i j
  refine ⟨B, hBsub, hBcard, ?_⟩
  apply (fairness_inequality_iff (w i) (w j) x _ _ _ (hw i) (hw j)).mpr
  rw [hBval]
  apply weighted_utility_bound π u σ i j (w i) (w j) _
    (le_of_lt (hw i)) (le_of_lt (hw j)) hrun
  intro k hk
  exact (prefix_inequality_iff (w i) (w j) x _ _ (hw j)).mp (hp k hk i j)

private def prefixUtility {ι : Type*} {m : ℕ} (priority : Equiv.Perm (Fin m)) (k : ℕ) :
    ι → Fin m → ℝ≥0 :=
  fun _ g => if (priority g).val < k then 1 else 0

private lemma prefixUtility_run {ι : Type*} {m : ℕ} (π : Fin m → ι)
    (priority : Equiv.Perm (Fin m)) (k : ℕ) :
    IsRun π (prefixUtility priority k) priority priority.symm := by
  intro t s hts
  simp only [prefixUtility, Equiv.apply_symm_apply]
  constructor
  · by_cases hs : s.val < k
    · have ht : t.val < k := Nat.lt_of_le_of_lt hts hs
      simp [hs, ht]
    · simp [hs]
  · intro heq
    exact hts

private lemma prefixUtility_bundle {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (priority : Equiv.Perm (Fin m)) (k : ℕ) (i j : ι) :
    bundleValue (fun a g => (prefixUtility priority k a g : ℝ)) i
      (bundle (allocation π priority.symm) j) =
      (prefixCount π k j : ℝ) := by
  rw [bundleValue_allocation_eq_sum]
  simp only [prefixUtility, Equiv.apply_symm_apply, apply_ite, NNReal.coe_one, NNReal.coe_zero]
  have hterm : ∀ t : Fin m,
      (if π t = j then (if t.val < k then (1 : ℝ) else 0) else 0) =
        if t.val < k ∧ π t = j then 1 else 0 := by
    intro t
    by_cases hj : π t = j <;> by_cases ht : t.val < k <;> simp [hj, ht]
  simp_rw [hterm]
  exact sum_boole _ _

private lemma prefixUtility_small_bundle {ι : Type*} {m : ℕ} (priority : Equiv.Perm (Fin m))
    (k : ℕ) (i : ι) (B : Finset (Fin m)) (hB : B.card ≤ 1) :
    bundleValue (fun a g => (prefixUtility priority k a g : ℝ)) i B ≤ 1 := by
  unfold bundleValue
  have hbound : ∀ g ∈ B, ((prefixUtility priority k i g : ℝ≥0) : ℝ) ≤ 1 := by
    intro g hg
    unfold prefixUtility
    split_ifs <;> simp
  have hb := sum_le_sum hbound
  simp only [sum_const, nsmul_eq_mul, mul_one] at hb
  exact le_trans hb (by exact_mod_cast hB)

private lemma prefix_conditions_necessary {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Fin m → ι)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (priority : Equiv.Perm (Fin m)) (h : GuaranteesWeightedEnvyFreeness π w x (1 - x) priority) :
    ∀ k ≤ m, ∀ i j : ι,
      w i / w j * ((prefixCount π k j : ℝ) - x) ≤
        (prefixCount π k i : ℝ) + (1 - x) := by
  intro k _ i j
  obtain ⟨B, hBsub, hBcard, hfair⟩ :=
    h (prefixUtility priority k) priority.symm (prefixUtility_run π priority k) i j
  rw [prefixUtility_bundle, prefixUtility_bundle] at hfair
  have hb := (fairness_inequality_iff (w i) (w j) x _ _ _ (hw i) (hw j)).mp hfair
  have hc := allowance_nonneg (w i) (w j) x (le_of_lt (hw i)) (le_of_lt (hw j)) hx0 hx1
  have hz := prefixUtility_small_bundle priority k i B hBcard
  apply (prefix_inequality_iff (w i) (w j) x _ _ (hw j)).mpr
  exact le_trans hb (by simpa using mul_le_mul_of_nonneg_left hz hc)

/-- With positive weights and `x ∈ [0, 1]`, a picking sequence guarantees weighted envy-freeness
with parameters `x` and `1 - x` exactly when the stated weighted count bound holds for every
prefix and every ordered pair of agents (Theorem 3.4 of Chakraborty, Segal-Halevi and Suksompong). -/
public theorem guaranteesWeightedEnvyFreeness_iff_prefixCount
    {ι : Type*} [DecidableEq ι] {m : ℕ}
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (π : Fin m → ι)
    (priority : Equiv.Perm (Fin m)) :
    GuaranteesWeightedEnvyFreeness π w x (1 - x) priority ↔
      ∀ k ≤ m, ∀ i j : ι,
        (prefixCount π k i : ℝ) + (1 - x) ≥
          w i / w j * ((prefixCount π k j : ℝ) - x) := by
  constructor
  · exact prefix_conditions_necessary π w hw x hx.1 hx.2 priority
  · exact prefix_conditions_sufficient π w hw x priority

end MathlibExt.GameTheory.FairDivision.Indivisible.PickingSequence
