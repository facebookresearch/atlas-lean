/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteTransport
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Find
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Finite-grid categorical choice for the SSA direct method

Exact sums and comparisons for categorical sampling on a finite grid.
The selector uses the upper-inclusive least-index rule on the
positive-endpoint grid `{(i+1)/2^b}`: the least index whose cumulative
mass reaches the threshold. Rounded cumulative arithmetic is not covered.
-/

open scoped ENNReal

@[expose] public section

namespace Cslib.Bioinformatics.CRNGridChoice

/-- Prefix sums of a propensity vector: entries with index below `k`. -/
noncomputable def «prefix» {R : ℕ} (a : Fin R → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r => r.val < k), a r

/-- The `i`-th point of the `b`-bit positive-endpoint grid, `(i+1)/2^b`. -/
noncomputable def gridPoint (b : ℕ) (i : Fin (2 ^ b)) : ℝ :=
  (i.val + 1 : ℝ) / (2 ^ b : ℝ)

/-- The empty prefix sum is zero. -/
theorem prefix_zero {R : ℕ} (a : Fin R → ℝ) : «prefix» a 0 = 0 := by
  unfold «prefix»
  rw [Finset.filter_false_of_mem (fun r _ => Nat.not_lt_zero r.val)]
  simp

/-- The full prefix sum is the total mass. -/
theorem prefix_total {R : ℕ} (a : Fin R → ℝ) : «prefix» a R = ∑ r, a r := by
  unfold «prefix»
  rw [Finset.filter_true_of_mem (fun r _ => r.isLt)]

/-- Extending a prefix by one entry adds that entry. -/
theorem prefix_succ {R : ℕ} (a : Fin R → ℝ) {k : ℕ} (hk : k < R) :
    «prefix» a (k + 1) = «prefix» a k + a ⟨k, hk⟩ := by
  have hset : Finset.univ.filter (fun r : Fin R => r.val < k + 1)
      = insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin R => r.val < k)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · change k < k + 1
        exact Nat.lt_succ_self k
      · omega
  unfold «prefix»
  rw [hset, Finset.sum_insert (by simp)]
  exact add_comm _ _

/-- Prefix sums of a nonnegative vector are monotone. -/
theorem prefix_mono {R : ℕ} (a : Fin R → ℝ) (ha : ∀ r, 0 ≤ a r) :
    Monotone («prefix» a) := by
  intro k l hkl
  unfold «prefix»
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact lt_of_lt_of_le hr hkl
  · intro r _ _
    exact ha r

/-- Grid points are positive. -/
theorem gridPoint_pos {b : ℕ} {i : Fin (2 ^ b)} : 0 < gridPoint b i := by
  unfold gridPoint
  apply div_pos <;> positivity

/-- Grid points are at most one. -/
theorem gridPoint_le_one {b : ℕ} {i : Fin (2 ^ b)} : gridPoint b i ≤ 1 := by
  unfold gridPoint
  refine (div_le_one (by positivity)).mpr ?_
  have his := i.isLt
  have hi : i.val + 1 ≤ 2 ^ b := by omega
  exact_mod_cast hi

/-- For a nonempty vector of nonnegative weights (no positivity of the
total needed), some index's cumulative mass reaches the threshold. -/
theorem exists_select {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) :
    ∃ k, k < R ∧ gridPoint b i * (∑ r, a r) ≤ «prefix» a (k + 1) := by
  have hR : 0 < R := NeZero.pos R
  refine ⟨R - 1, by omega, ?_⟩
  have hsub : R - 1 + 1 = R := by omega
  rw [hsub, prefix_total]
  have htot : 0 ≤ ∑ r, a r := Finset.sum_nonneg (fun r _ => ha r)
  calc gridPoint b i * (∑ r, a r) ≤ 1 * (∑ r, a r) :=
        mul_le_mul_of_nonneg_right gridPoint_le_one htot
    _ = ∑ r, a r := one_mul _

open Classical in
/-- Least index whose cumulative mass reaches the grid threshold
(upper-inclusive): ties go to the lower index; a zero-mass entry is never
selected when the total is positive. -/
noncomputable def select {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) : Fin R :=
  ⟨Nat.find (exists_select a ha i), (Nat.find_spec (exists_select a ha i)).1⟩

open Classical in
/-- The selected index reaches the threshold. -/
theorem select_spec {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) :
    gridPoint b i * (∑ r, a r) ≤ «prefix» a ((select a ha i).val + 1) :=
  (Nat.find_spec (exists_select a ha i)).2

/-- No smaller index reaches the threshold. -/
theorem select_minimal {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) :
    ∀ k, k < (select a ha i).val →
      ¬ gridPoint b i * (∑ r, a r) ≤ «prefix» a (k + 1) := by
  classical
  intro k hk hle
  have hk' : k < Nat.find (exists_select a ha i) := hk
  have hfind := Nat.find_spec (exists_select a ha i)
  have hkR : k < R := lt_trans hk' hfind.1
  exact Nat.find_min (exists_select a ha i) hk' ⟨hkR, hle⟩

/-- For nonnegative weights with positive total mass, `j` is selected
iff the scaled draw `gridPoint b i * (∑ r, a r)` lies in the interval
`(«prefix» a j.val, «prefix» a (j.val + 1)]`. -/
theorem select_eq_iff {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (i : Fin (2 ^ b)) (j : Fin R)
    (htot : 0 < ∑ r, a r) :
    select a ha i = j ↔
      «prefix» a j.val < gridPoint b i * (∑ r, a r) ∧
      gridPoint b i * (∑ r, a r) ≤ «prefix» a (j.val + 1) := by
  have hpos : 0 < gridPoint b i * (∑ r, a r) := mul_pos gridPoint_pos htot
  constructor
  · intro h
    subst h
    refine ⟨?_, select_spec a ha i⟩
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos (select a ha i).val with h0 | hpos'
    · rw [h0, prefix_zero] at hcon
      exact absurd hcon (not_le_of_gt hpos)
    · have hk : (select a ha i).val - 1 < (select a ha i).val := by omega
      have hcon2 := select_minimal a ha i _ hk
      have hsub : (select a ha i).val - 1 + 1 = (select a ha i).val := by omega
      rw [hsub] at hcon2
      exact hcon2 hcon
  · intro h
    apply Fin.ext
    apply le_antisymm
    · by_contra hcon
      push Not at hcon
      exact (select_minimal a ha i _ hcon) h.2
    · by_contra hcon
      push Not at hcon
      have hle : «prefix» a ((select a ha i).val + 1) ≤ «prefix» a j.val :=
        prefix_mono a ha (show (select a ha i).val + 1 ≤ j.val by omega)
      have hspec := select_spec a ha i
      have hlt : gridPoint b i * (∑ r, a r) < gridPoint b i * (∑ r, a r) :=
        lt_of_le_of_lt (le_trans hspec hle) h.1
      exact lt_irrefl _ hlt

/-- Law of the selected index under a uniform grid draw, as real point masses. -/
noncomputable def gridLaw {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) : Fin R → ℝ :=
  fun j => ((PMF.uniformFintype (Fin (2 ^ b))).map (select a ha) j).toReal

/-- Grid-law masses are grid-hit counts over `2^b`. -/
theorem gridLaw_eq_card_div {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (j : Fin R) :
    gridLaw (b := b) a ha j =
      ((Finset.univ.filter (fun i : Fin (2 ^ b) => select a ha i = j)).card : ℝ) /
        (2 ^ b : ℝ) := by
  have key : ((PMF.uniformFintype (Fin (2 ^ b))).map (select a ha) j) =
      ((Finset.univ.filter
        (fun i : Fin (2 ^ b) => select a ha i = j)).card : ℝ≥0∞) *
        ((Fintype.card (Fin (2 ^ b)) : ℝ≥0∞))⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformFintype_apply, eq_comm (a := j)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [gridLaw, key, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, Fintype.card_fin, div_eq_mul_inv]
  congr 1
  norm_cast

/-- For nonnegative weights with positive total mass, grid-hit counts
are differences of floors of scaled prefix ratios. -/
theorem card_select_eq_floor_sub {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (j : Fin R) (htot : 0 < ∑ r, a r) :
    (Finset.univ.filter (fun i : Fin (2 ^ b) => select a ha i = j)).card =
      (⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)⌋ -
        ⌊(2 ^ b : ℝ) * («prefix» a j.val / ∑ r, a r)⌋).toNat := by
  have hP : (0:ℝ) < (2 ^ b : ℝ) := by positivity
  have hpre_nonneg : ∀ k, 0 ≤ «prefix» a k := fun k => by
    have h := prefix_mono a ha (Nat.zero_le k)
    rw [prefix_zero] at h
    exact h
  have hpre_le : «prefix» a (j.val + 1) ≤ ∑ r, a r := by
    have hj := j.isLt
    have h := prefix_mono a ha (show j.val + 1 ≤ R by omega)
    rw [prefix_total] at h
    exact h
  have hL : (0:ℤ) ≤ ⌊(2 ^ b : ℝ) * («prefix» a j.val / ∑ r, a r)⌋ := by
    rw [Int.floor_nonneg]
    exact mul_nonneg (by positivity)
      (div_nonneg (hpre_nonneg j.val) (le_of_lt htot))
  have hU : ⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)⌋
      ≤ ((2 ^ b : ℕ):ℤ) := by
    have hdiv : «prefix» a (j.val + 1) / ∑ r, a r ≤ 1 :=
      (div_le_one htot).mpr hpre_le
    have hle : (2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)
        ≤ (2 ^ b : ℝ) := by
      calc (2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)
          ≤ (2 ^ b : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (2 ^ b : ℝ) := mul_one _
    have hfloor := Int.floor_mono hle
    have hcast : ((2 ^ b : ℕ):ℝ) = (2 ^ b : ℝ) := by norm_cast
    have hPu : ⌊(2 ^ b : ℝ)⌋ = ((2 ^ b : ℕ):ℤ) := by
      rw [← hcast, Int.floor_natCast]
    rw [hPu] at hfloor
    exact hfloor
  have hchar : ∀ i : Fin (2 ^ b), (select a ha i = j ↔
      ⌊(2 ^ b : ℝ) * («prefix» a j.val / ∑ r, a r)⌋ < ((i.val + 1 : ℕ) : ℤ) ∧
      ((i.val + 1 : ℕ) : ℤ)
        ≤ ⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)⌋) := by
    intro i
    have hii : ((((i.val + 1 : ℕ) : ℤ)):ℝ) = (i.val:ℝ) + 1 := by
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
    have e1 : («prefix» a j.val * (2 ^ b : ℝ)) / (∑ r, a r)
        = (2 ^ b : ℝ) * («prefix» a j.val / ∑ r, a r) := by
      rw [mul_comm («prefix» a j.val) (2 ^ b : ℝ), mul_div_assoc]
    have e1' : («prefix» a (j.val + 1) * (2 ^ b : ℝ)) / (∑ r, a r)
        = (2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r) := by
      rw [mul_comm («prefix» a (j.val + 1)) (2 ^ b : ℝ), mul_div_assoc]
    rw [select_eq_iff a ha i j htot]
    constructor
    · intro h
      obtain ⟨hlt, hle⟩ := h
      simp only [gridPoint] at hlt hle
      refine ⟨?_, ?_⟩
      · rw [Int.floor_lt, hii, ← e1, div_lt_iff₀ htot]
        rw [div_mul_eq_mul_div, lt_div_iff₀ hP] at hlt
        exact hlt
      · rw [Int.le_floor, hii, ← e1', le_div_iff₀ htot]
        rw [div_mul_eq_mul_div, div_le_iff₀ hP] at hle
        exact hle
    · intro h
      obtain ⟨hlt, hle⟩ := h
      simp only [gridPoint]
      rw [Int.floor_lt, hii] at hlt
      rw [Int.le_floor, hii] at hle
      rw [← e1, div_lt_iff₀ htot] at hlt
      rw [← e1', le_div_iff₀ htot] at hle
      refine ⟨?_, ?_⟩
      · rw [div_mul_eq_mul_div, lt_div_iff₀ hP]
        exact hlt
      · rw [div_mul_eq_mul_div, div_le_iff₀ hP]
        exact hle
  have hi : ∀ (a_ : Fin (2 ^ b)) (_ : a_ ∈ Finset.univ.filter
      (fun i : Fin (2 ^ b) => select a ha i = j)),
      ((a_.val + 1 : ℕ):ℤ) ∈ Finset.Ioc
        ⌊(2 ^ b : ℝ) * («prefix» a j.val / ∑ r, a r)⌋
        ⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)⌋ := by
    intro a_ ha_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha_mem
    rw [Finset.mem_Ioc]
    exact (hchar a_).mp ha_mem
  have hinj : ∀ (a₁ : Fin (2 ^ b)) (_ : a₁ ∈ Finset.univ.filter
      (fun i : Fin (2 ^ b) => select a ha i = j)) (a₂ : Fin (2 ^ b))
      (_ : a₂ ∈ Finset.univ.filter (fun i : Fin (2 ^ b) => select a ha i = j)),
      ((a₁.val + 1 : ℕ):ℤ) = ((a₂.val + 1 : ℕ):ℤ) → a₁ = a₂ := by
    intro a₁ _ a₂ _ h
    apply Fin.ext
    omega
  have hsurj : ∀ b_ ∈ Finset.Ioc
      ⌊(2 ^ b : ℝ) * («prefix» a j.val / ∑ r, a r)⌋
      ⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)⌋,
      ∃ a_, ∃ (_ : a_ ∈ Finset.univ.filter
        (fun i : Fin (2 ^ b) => select a ha i = j)),
        ((a_.val + 1 : ℕ):ℤ) = b_ := by
    intro b_ hb
    rw [Finset.mem_Ioc] at hb
    obtain ⟨hlt, hle⟩ := hb
    have hb1 : (1:ℤ) ≤ b_ := by omega
    have hb2 : b_ ≤ ((2 ^ b : ℕ):ℤ) := le_trans hle hU
    have hnpos : (0:ℤ) ≤ b_ - 1 := by omega
    have hlt' : b_ - 1 < ((2 ^ b : ℕ):ℤ) := by omega
    have hfin : (b_ - 1).toNat < 2 ^ b := by
      have h1 : (((b_ - 1).toNat : ℕ):ℤ) < ((2 ^ b : ℕ):ℤ) := by
        rw [Int.toNat_of_nonneg hnpos]
        exact hlt'
      exact (Nat.cast_lt).mp h1
    have hval : (((((⟨(b_ - 1).toNat, hfin⟩ : Fin (2 ^ b)).val + 1 : ℕ)):ℤ))
        = b_ := by
      change ((((b_ - 1).toNat + 1 : ℕ)):ℤ) = b_
      rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg hnpos]
      omega
    refine ⟨⟨(b_ - 1).toNat, hfin⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply (hchar _).mpr
      rw [hval]
      exact ⟨hlt, hle⟩
    · exact hval
  have hcard : (Finset.univ.filter
      (fun i : Fin (2 ^ b) => select a ha i = j)).card
      = (Finset.Ioc ⌊(2 ^ b : ℝ) * («prefix» a j.val / ∑ r, a r)⌋
        ⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / ∑ r, a r)⌋).card :=
    Finset.card_bij (fun (i : Fin (2 ^ b)) _ => ((i.val + 1 : ℕ):ℤ))
      hi hinj hsurj
  rw [hcard, Int.card_Ioc]

/-- For nonnegative weights with positive total mass, each grid-law
mass differs from the normalized mass by strictly less than `1 / 2^b`. -/
theorem abs_gridLaw_sub_lt {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (htot : 0 < ∑ r, a r) (j : Fin R) :
    |gridLaw (b := b) a ha j - a j / (∑ r, a r)| < 1 / (2 ^ b : ℝ) := by
  have hM : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hMne : (2 ^ b : ℝ) ≠ 0 := ne_of_gt hM
  have hpre : «prefix» a j.val ≤ «prefix» a (j.val + 1) :=
    prefix_mono a ha (Nat.le_succ _)
  have hdiv : «prefix» a j.val / (∑ r, a r)
      ≤ «prefix» a (j.val + 1) / (∑ r, a r) :=
    (div_le_div_iff_of_pos_right htot).mpr hpre
  have hmul : (2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))
      ≤ (2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r)) :=
    mul_le_mul_of_nonneg_left hdiv (le_of_lt hM)
  have hfloor : ⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋
      ≤ ⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋ :=
    Int.floor_mono hmul
  have hnonneg : (0 : ℤ)
      ≤ ⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋
        - ⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋ :=
    sub_nonneg.mpr hfloor
  have hcast : ((((⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋
      - ⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋).toNat : ℕ)) : ℝ)
      = (⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋ : ℝ)
        - (⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋ : ℝ) := by
    have h1 : ((((⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋
        - ⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋).toNat : ℕ)) : ℤ)
        = ⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋
          - ⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋ :=
      Int.toNat_of_nonneg hnonneg
    have h2 : ((((⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋
        - ⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋).toNat : ℕ)) : ℝ)
        = ((⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋
          - ⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋ : ℤ) : ℝ) := by
      exact_mod_cast h1
    rw [h2, Int.cast_sub]
  have hsucc : «prefix» a (j.val + 1) = «prefix» a j.val + a j := by
    have h := prefix_succ a j.isLt
    rwa [Fin.eta j j.isLt] at h
  have hdiff : a j / (∑ r, a r)
      = «prefix» a (j.val + 1) / (∑ r, a r)
        - «prefix» a j.val / (∑ r, a r) := by
    rw [hsucc, add_div]
    ring
  have hgrid : gridLaw (b := b) a ha j
      = ((⌊(2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))⌋ : ℝ)
        - (⌊(2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))⌋ : ℝ))
        / (2 ^ b : ℝ) := by
    rw [gridLaw_eq_card_div a ha j, card_select_eq_floor_sub a ha j htot,
      hcast]
  have hlo : ∀ y : ℝ, -1 < (⌊y⌋ : ℝ) - y := fun y => by
    have h := Int.lt_floor_add_one y
    linarith
  have hhi : ∀ y : ℝ, (⌊y⌋ : ℝ) - y ≤ 0 := fun y => by
    have h := Int.floor_le y
    linarith
  have hfrac : ∀ u v : ℝ, |(⌊u⌋ : ℝ) - (⌊v⌋ : ℝ) - (u - v)| < 1 := by
    intro u v
    have hu1 := hlo u
    have hu2 := hhi u
    have hv1 := hlo v
    have hv2 := hhi v
    have heq : (⌊u⌋ : ℝ) - (⌊v⌋ : ℝ) - (u - v)
        = ((⌊u⌋ : ℝ) - u) - ((⌊v⌋ : ℝ) - v) := by ring
    rw [heq, abs_lt]
    constructor <;> linarith
  have hxx : (2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))
      - (2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))
      = (2 ^ b : ℝ) * (a j / (∑ r, a r)) := by
    rw [hdiff]
    ring
  have hdiv2 : a j / (∑ r, a r)
      = ((2 ^ b : ℝ) * («prefix» a (j.val + 1) / (∑ r, a r))
        - (2 ^ b : ℝ) * («prefix» a j.val / (∑ r, a r))) / (2 ^ b : ℝ) := by
    rw [hxx, mul_div_cancel_left₀ _ hMne]
  rw [hgrid, hdiv2, ← sub_div, abs_div, abs_of_pos hM]
  exact (div_lt_div_iff_of_pos_right hM).mpr (hfrac _ _)

/-- For nonnegative weights with positive total mass, total variation
between the grid law and its normalized vector is at most `R / 2^b`. -/
theorem tvDist_gridLaw_le {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (htot : 0 < ∑ r, a r) :
    MathlibExt.Probability.MarkovMixing.tvDist (gridLaw (b := b) a ha)
      (fun j => a j / (∑ r, a r)) ≤ (R : ℝ) / (2 ^ b : ℝ) := by
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  have hM : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hR : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  have h_each : ∀ j : Fin R,
      |gridLaw (b := b) a ha j - a j / (∑ r, a r)| ≤ 1 / (2 ^ b : ℝ) :=
    fun j => le_of_lt (abs_gridLaw_sub_lt a ha htot j)
  have h_sum : (∑ j : Fin R, |gridLaw (b := b) a ha j - a j / (∑ r, a r)|)
      ≤ ∑ _j : Fin R, (1 / (2 ^ b : ℝ)) :=
    Finset.sum_le_sum (fun j _ => h_each j)
  have h_rhs : (∑ _j : Fin R, (1 / (2 ^ b : ℝ))) = (R : ℝ) / (2 ^ b : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div]
  have hx : (0 : ℝ) ≤ (R : ℝ) / (2 ^ b : ℝ) :=
    div_nonneg hR (le_of_lt hM)
  have hle : (∑ j : Fin R, |gridLaw (b := b) a ha j - a j / (∑ r, a r)|)
      ≤ (R : ℝ) / (2 ^ b : ℝ) :=
    le_trans h_sum (le_of_eq h_rhs)
  change (∑ j : Fin R, |gridLaw (b := b) a ha j - a j / (∑ r, a r)|) / 2
    ≤ (R : ℝ) / (2 ^ b : ℝ)
  linarith [hle, hx]

/-- If the approximate weights are componentwise nonnegative, both
totals are positive, and `|a' r - a r| ≤ η * a r` for every `r` (no
`η < 1` needed), the two separately normalized vectors are within `η`
in total variation. -/
theorem tvDist_normalized_le {R : ℕ} (a a' : Fin R → ℝ)
    (η : ℝ) (ha' : ∀ r, 0 ≤ a' r)
    (ha0 : 0 < ∑ r, a r) (ha'0 : 0 < ∑ r, a' r)
    (hrel : ∀ r, |a' r - a r| ≤ η * a r) :
    MathlibExt.Probability.MarkovMixing.tvDist (fun j => a' j / (∑ r, a' r))
      (fun j => a j / (∑ r, a r)) ≤ η := by
  have hAne : (∑ r, a r) ≠ 0 := ne_of_gt ha0
  have hA'ne : (∑ r, a' r) ≠ 0 := ne_of_gt ha'0
  have hsum : (∑ r : Fin R, |a' r - a r|) ≤ η * (∑ r, a r) := by
    have h1 : (∑ r : Fin R, |a' r - a r|) ≤ ∑ r : Fin R, η * a r :=
      Finset.sum_le_sum (fun r _ => hrel r)
    have h2 : (∑ r : Fin R, η * a r) = η * (∑ r, a r) :=
      (Finset.mul_sum Finset.univ a η).symm
    exact le_trans h1 (le_of_eq h2)
  have hA : |(∑ r, a' r) - (∑ r, a r)| ≤ ∑ r, |a' r - a r| := by
    rw [← Finset.sum_sub_distrib a' a]
    exact Finset.abs_sum_le_sum_abs _ _
  have hAη : |(∑ r, a' r) - (∑ r, a r)| ≤ η * (∑ r, a r) :=
    le_trans hA hsum
  have hdecomp : ∀ j : Fin R, a' j / (∑ r, a' r) - a j / (∑ r, a r)
      = (a' j - a j) / (∑ r, a r)
        + a' j * (1 / (∑ r, a' r) - 1 / (∑ r, a r)) := by
    intro j
    field_simp
    ring
  have htri : ∀ j : Fin R, |a' j / (∑ r, a' r) - a j / (∑ r, a r)|
      ≤ |a' j - a j| / (∑ r, a r)
        + a' j * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))| := by
    intro j
    rw [hdecomp j]
    have h2 : |(a' j - a j) / (∑ r, a r)|
        = |a' j - a j| / (∑ r, a r) := by
      rw [abs_div, abs_of_pos ha0]
    have h3 : |a' j * (1 / (∑ r, a' r) - 1 / (∑ r, a r))|
        = a' j * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))| := by
      rw [abs_mul, abs_of_nonneg (ha' j)]
    have h1 := abs_add_le ((a' j - a j) / (∑ r, a r))
      (a' j * (1 / (∑ r, a' r) - 1 / (∑ r, a r)))
    rwa [h2, h3] at h1
  have hsum_tri : (∑ j : Fin R, |a' j / (∑ r, a' r) - a j / (∑ r, a r)|)
      ≤ ∑ j : Fin R, (|a' j - a j| / (∑ r, a r)
        + a' j * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))|) :=
    Finset.sum_le_sum (fun j _ => htri j)
  have hsplit : (∑ j : Fin R, (|a' j - a j| / (∑ r, a r)
      + a' j * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))|))
      = (∑ j : Fin R, |a' j - a j| / (∑ r, a r))
        + (∑ j : Fin R, a' j * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))|) :=
    Finset.sum_add_distrib
  have hfirst : (∑ j : Fin R, |a' j - a j| / (∑ r, a r))
      = (∑ j : Fin R, |a' j - a j|) / (∑ r, a r) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  have hK : (1 / (∑ r, a' r) - 1 / (∑ r, a r))
      = ((∑ r, a r) - (∑ r, a' r)) / ((∑ r, a' r) * (∑ r, a r)) := by
    field_simp
  have hKeq : (∑ r, a' r) * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))|
      = |(∑ r, a' r) - (∑ r, a r)| / (∑ r, a r) := by
    rw [hK, abs_div, abs_of_pos (mul_pos ha'0 ha0),
      abs_sub_comm (∑ r, a r) (∑ r, a' r)]
    field_simp
  have hsecond : (∑ j : Fin R,
      a' j * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))|)
      = |(∑ r, a' r) - (∑ r, a r)| / (∑ r, a r) := by
    have hs : (∑ j : Fin R, a' j * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))|)
        = (∑ j : Fin R, a' j) * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))| :=
      (Finset.sum_mul Finset.univ a'
        |(1 / (∑ r, a' r) - 1 / (∑ r, a r))|).symm
    rw [hs, hKeq]
  have hS : (∑ j : Fin R, |a' j / (∑ r, a' r) - a j / (∑ r, a r)|)
      ≤ 2 * η := by
    have h12 : (∑ j : Fin R, |a' j - a j| / (∑ r, a r))
        + (∑ j : Fin R, a' j * |(1 / (∑ r, a' r) - 1 / (∑ r, a r))|)
        = ((∑ j : Fin R, |a' j - a j|)
          + |(∑ r, a' r) - (∑ r, a r)|) / (∑ r, a r) := by
      rw [hfirst, hsecond, add_div]
    have hle : (∑ j : Fin R, |a' j / (∑ r, a' r) - a j / (∑ r, a r)|)
        ≤ ((∑ j : Fin R, |a' j - a j|)
          + |(∑ r, a' r) - (∑ r, a r)|) / (∑ r, a r) := by
      have h := le_trans hsum_tri (le_of_eq hsplit)
      rwa [h12] at h
    have hnum : (∑ j : Fin R, |a' j - a j|)
        + |(∑ r, a' r) - (∑ r, a r)| ≤ 2 * (η * (∑ r, a r)) := by
      linarith [hsum, hAη]
    have hfrac : ((∑ j : Fin R, |a' j - a j|)
        + |(∑ r, a' r) - (∑ r, a r)|) / (∑ r, a r) ≤ 2 * η := by
      have h4 : ((∑ j : Fin R, |a' j - a j|)
          + |(∑ r, a' r) - (∑ r, a r)|) / (∑ r, a r)
          ≤ (2 * (η * (∑ r, a r))) / (∑ r, a r) :=
        (div_le_div_iff_of_pos_right ha0).mpr hnum
      have h5 : (2 * (η * (∑ r, a r))) / (∑ r, a r) = 2 * η := by
        field_simp
      rwa [h5] at h4
    exact le_trans hle hfrac
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  change (∑ j : Fin R, |a' j / (∑ r, a' r) - a j / (∑ r, a r)|) / 2 ≤ η
  linarith [hS]

/-- If the exact weights are nonnegative, `η < 1`, and
`|a' r - a r| ≤ η * a r` for every `r`, the approximate weights are
nonnegative. -/
theorem nonneg_of_rel_le {R : ℕ} (a a' : Fin R → ℝ) (η : ℝ)
    (ha : ∀ r, 0 ≤ a r) (hη1 : η < 1)
    (hrel : ∀ r, |a' r - a r| ≤ η * a r) (r : Fin R) : 0 ≤ a' r := by
  have h := hrel r
  have h1 : a' r ≥ (1 - η) * a r := by
    have hneg := neg_le_of_abs_le h
    linarith [ha r]
  have hpos : (0 : ℝ) ≤ (1 - η) * a r :=
    mul_nonneg (by linarith [hη1]) (ha r)
  exact le_trans hpos h1

/-- If the exact total is positive, `η < 1`, and
`|a' r - a r| ≤ η * a r` for every `r`, the approximate total is
positive. -/
theorem sum_pos_of_rel_le {R : ℕ} (a a' : Fin R → ℝ) (η : ℝ)
    (ha0 : 0 < ∑ r, a r) (hη1 : η < 1)
    (hrel : ∀ r, |a' r - a r| ≤ η * a r) : 0 < ∑ r, a' r := by
  have h_each : ∀ r : Fin R, (1 - η) * a r ≤ a' r := by
    intro r
    have hneg := neg_le_of_abs_le (hrel r)
    linarith
  have h_sum : (1 - η) * (∑ r, a r) ≤ ∑ r, a' r := by
    have h2 : (1 - η) * (∑ r, a r) = ∑ r : Fin R, (1 - η) * a r :=
      Finset.mul_sum Finset.univ a (1 - η)
    rw [h2]
    exact Finset.sum_le_sum (fun r _ => h_each r)
  have hpos : (0 : ℝ) < (1 - η) * (∑ r, a r) :=
    mul_pos (by linarith [hη1]) ha0
  exact lt_of_lt_of_le hpos h_sum

/-- Finite-grid categorical choice under exact-relative propensity
error: for a nonempty index set, nonnegative exact propensities with
positive total, `|a' r - a r| ≤ η * a r` for every `r`, and `0 ≤ η < 1`
(the lower bound is implied by the other hypotheses and kept as part of
the stated range), the grid law of the approximate propensities is
within `R / 2^b + η` in total variation of the exact normalized law.
Sums and comparisons are exact; rounded cumulative arithmetic is not
covered. -/
theorem tvDist_gridLaw_approx_le {R b : ℕ} [NeZero R] (a a' : Fin R → ℝ)
    (η : ℝ) (ha : ∀ r, 0 ≤ a r) (ha0 : 0 < ∑ r, a r)
    (_hη0 : 0 ≤ η) (hη1 : η < 1) (hrel : ∀ r, |a' r - a r| ≤ η * a r) :
    MathlibExt.Probability.MarkovMixing.tvDist
      (gridLaw (b := b) a' (nonneg_of_rel_le a a' η ha hη1 hrel))
      (fun j => a j / (∑ r, a r)) ≤ (R : ℝ) / (2 ^ b : ℝ) + η := by
  have ha' : ∀ r, 0 ≤ a' r := nonneg_of_rel_le a a' η ha hη1 hrel
  have ha'0 : 0 < ∑ r, a' r :=
    sum_pos_of_rel_le a a' η ha0 hη1 hrel
  have h1 := tvDist_gridLaw_le (b := b) a' ha' ha'0
  have h2 := tvDist_normalized_le a a' η ha' ha0 ha'0 hrel
  have htri := MathlibExt.Probability.FiniteTransport.tvDist_triangle (gridLaw (b := b) a' ha')
    (fun j => a' j / (∑ r, a' r)) (fun j => a j / (∑ r, a r))
  exact le_trans htri (add_le_add h1 h2)

/-- Grid-law masses sum to one. -/
theorem sum_gridLaw {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) :
    ∑ j, gridLaw (b := b) a ha j = 1 := by
  have hrewrite : ∀ j : Fin R, gridLaw (b := b) a ha j
      = ((Finset.univ.filter
        (fun i : Fin (2 ^ b) => select a ha i = j)).card : ℝ) /
        (2 ^ b : ℝ) := fun j => gridLaw_eq_card_div a ha j
  simp only [hrewrite]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have hmap : Set.MapsTo (select (b := b) a ha)
      ↑(Finset.univ : Finset (Fin (2 ^ b)))
      ↑(Finset.univ : Finset (Fin R)) := fun i _ => by simp
  rw [← Finset.card_eq_sum_card_fiberwise hmap, Finset.card_univ,
    Fintype.card_fin]
  have h2 : ((2 ^ b : ℕ):ℝ) = (2:ℝ) ^ b := by norm_cast
  rw [h2]
  exact div_self (by positivity)

/-- Grid-law masses are nonnegative. -/
theorem gridLaw_nonneg {R b : ℕ} [NeZero R] (a : Fin R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (j : Fin R) : 0 ≤ gridLaw (b := b) a ha j := by
  simp only [gridLaw]
  exact ENNReal.toReal_nonneg

end Cslib.Bioinformatics.CRNGridChoice

end
