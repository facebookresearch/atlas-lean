/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.SFSClassLength
import Domains.Biology.PopulationGenetics.Coalescent.SFSGrowth
import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fin.Rev
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# First-coalescence and frequency spectra of finite epoch histories

Coordinates `i : Fin (n - 1)` mean `i + 2` lineages for first-coalescence times and
frequency class `i + 1` for spectra. We use unit mutation rate per unit of branch length
(`θ = 2` in `VariableSFS`); another fixed positive rate scales the entire spectrum.

Source: Z. Rosen, A. Bhaskar, S. Roch and Y. S. Song, *Geometry of the sample frequency
spectrum and the perils of demographic inference*, Genetics 210 (2018), 665–682,
doi:10.1534/genetics.118.300733, Propositions 1–5 and Appendix, “Formula for Aₙ”.
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent (tavareProb_nonneg)
open SFSClassLength Finset VariableSFS KingmanBlockCounting MeasureTheory

/-- Entry `i : Fin (n − 1)` is `firstCoalMean η (i.val + 2)`, in increasing lineage-count
order. This integrates `exp(−choose(i+2,2) * cumRate η t)` over positive times. With a valid
coalescent clock and integrable survival it is a finite mean; the formula itself is total. -/
def coalVector (n : ℕ) (η : ℝ → ℝ) : Fin (n - 1) → ℝ :=
  fun i => firstCoalMean η (i.val + 2)

/-- Coalescence vectors of `k`-epoch histories; adjacent epochs may have equal sizes.
The model assumes `k ≥ 1`. Outside that domain, a zero-piece history has zero size function,
and Lean's totalized survival integral gives the zero vector in `coalSet n 0`. -/
def coalSet (n k : ℕ) : Set (Fin (n - 1) → ℝ) :=
  Set.range fun h : PiecewiseHistory k => coalVector n h.sizeFn

/-- At zero-based epoch `j`, the pair-survival factor is
`exp(−(start (j+1) − start j) / size j)` if `j+1 < k`; otherwise it is zero. Thus for
`k > 0` all `j ≥ k−1` give zero, including the infinite last epoch; for `k = 0` all do. -/
def epochFactor {k : ℕ} (h : PiecewiseHistory k) (j : ℕ) : ℝ :=
  if j + 1 < k then Real.exp (-(h.start (j + 1) - h.start j) / h.size j) else 0

/-- For each finite epoch (`j+1 < k`) the pair-survival factor lies strictly between zero
and one. -/
theorem epochFactor_mem {k : ℕ} (h : PiecewiseHistory k) {j : ℕ} (hj : j + 1 < k) :
    epochFactor h j ∈ Set.Ioo 0 1 := by
  rw [epochFactor, ite_eq_left hj]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (sub_pos.mpr (h.start_lt j hj)))
      (h.size_pos j (by omega)))⟩

/-- If `j+1 < k`, the elapsed calendar time `start (j+1) − start j` is
`−size j * log (epochFactor h j)`. -/
theorem duration_eq {k : ℕ} (h : PiecewiseHistory k) {j : ℕ} (hj : j + 1 < k) :
    h.start (j + 1) - h.start j = -h.size j * Real.log (epochFactor h j) := by
  rw [epochFactor, ite_eq_left hj, Real.log_exp]
  field_simp [(h.size_pos j (by omega)).ne']

/-- Realize any prescribed finite factors and positive sizes: the new start times are
partial sums of the durations `-y log x`. Only indices in the indicated ranges matter. -/
def ofFactors {k : ℕ} (x y : ℕ → ℝ) (hx : ∀ j, j + 1 < k → x j ∈ Set.Ioo 0 1)
    (hy : ∀ j < k, 0 < y j) : PiecewiseHistory k where
  size := y
  start j := ∑ r ∈ range j, -y r * Real.log (x r)
  size_pos := hy
  start_zero := by simp
  start_lt j hj := by
    rw [sum_range_succ, lt_add_iff_pos_right]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hy j (by omega)))
      (Real.log_neg (hx j hj).1 (hx j hj).2)

/-- Given positive sizes and finite factors in `(0,1)`, the history reconstructed by
`ofFactors` has factor `x j` for every `j+1 < k`. -/
theorem epochFactor_ofFactors {k j : ℕ} (x y : ℕ → ℝ) (hx hy) (hj : j + 1 < k) :
    epochFactor (ofFactors (k := k) x y hx hy) j = x j := by
  simp only [epochFactor, ite_eq_left hj, ofFactors, sum_range_succ, add_sub_cancel_left,
    neg_mul, neg_neg, mul_div_cancel_left₀ _ (hy j (by omega)).ne', Real.exp_log (hx j hj).1]

/-- The polynomial epoch sum is `∑_{j<k} (y j / a) (∏_{r<j} (x r)^a) (1 − (x j)^a)`.
It uses every supplied factor, including `x (k−1)` when `k > 0`; Proposition 1 uses zero for
that final factor. The sum is zero at `k = 0` or `a = 0` (real division is totalized). -/
def epochSum (k a : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range k, y j / a * (∏ r ∈ range j, x r ^ a) * (1 - x j ^ a)

private lemma survival_at_start {k : ℕ} (h : PiecewiseHistory k) (a : ℕ) {j : ℕ} (hj : j < k) :
    Real.exp (-(a : ℝ) * cumRate h.sizeFn (h.start j)) =
      ∏ r ∈ range j, epochFactor h r ^ a := by
  induction j with
  | zero => simp [h.start_zero, cumRate]
  | succ j ih =>
    rw [(h.cumRate_piece j (by omega) _ (h.start_lt j hj).le fun _ => le_rfl).2,
      mul_add, Real.exp_add, ih (by omega), prod_range_succ, epochFactor, ite_eq_left hj,
      ← Real.exp_nat_mul]
    congr 2
    ring

private lemma summation_by_parts (w v : ℕ → ℝ) (l : ℕ) :
    (∑ j ∈ range l, w j * (v j - v (j + 1))) + w l * v l =
      w 0 * v 0 + ∑ j ∈ Ico 1 (l + 1), (w j - w (j - 1)) * v j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, sum_Ico_succ_top (by omega), Nat.add_sub_cancel]
    linear_combination ih

/-- For a history `h` with `k > 0` epochs and `m ≥ 2` lineages,
`firstCoalMean h.sizeFn m = epochSum k (m.choose 2) (epochFactor h) h.size`. Each epoch
contributes its survival-to-entry probability times its conditional expected duration. -/
theorem firstCoalMean_eq_epochSum {k m : ℕ} (h : PiecewiseHistory k) (hk : 0 < k) (hm : 2 ≤ m) :
    firstCoalMean h.sizeFn m = epochSum k (m.choose 2) (epochFactor h) h.size := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let a := m.choose 2
  have ha : 0 < a := Nat.choose_pos hm
  have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  let v (j : ℕ) := ∏ r ∈ range j, epochFactor h r ^ a
  have hv (j : ℕ) : v (j + 1) = v j * epochFactor h j ^ a := prod_range_succ _ _
  have hlast : epochFactor h l = 0 := by simp [epochFactor]
  apply mul_left_cancel₀ (a := (a : ℝ)) ha'
  rw [h.choose_two_mul_firstCoalMean hk hm, epochSum, mul_sum, sum_range_succ]
  have heach (j : ℕ) : (a : ℝ) * (h.size j / a * v j * (1 - epochFactor h j ^ a)) =
      h.size j * (v j - v (j + 1)) := by rw [hv]; field_simp
  change _ = (∑ j ∈ range l, (a : ℝ) * (h.size j / a * v j * (1 - epochFactor h j ^ a))) + _
  rw [sum_congr rfl (fun j _ => heach j)]
  change _ = _ + (a : ℝ) * (h.size l / a * v l * (1 - epochFactor h l ^ a))
  have hcancel : (a : ℝ) * (h.size l / a) = h.size l := by field_simp
  rw [hlast, zero_pow ha.ne', sub_zero, mul_one, ← mul_assoc, hcancel, summation_by_parts]
  simp only [v, range_zero, prod_empty, mul_one]
  exact congrArg (h.size 0 + ·) (sum_congr rfl fun j hj =>
    congrArg (_ * ·) (survival_at_start h a (mem_Ico.mp hj).2))

private lemma factor_bounds {k : ℕ} (h : PiecewiseHistory k) (j : ℕ) :
    0 ≤ epochFactor h j ∧ epochFactor h j < 1 := by
  by_cases hj : j + 1 < k
  · exact ⟨(epochFactor_mem h hj).1.le, (epochFactor_mem h hj).2⟩
  · simp [epochFactor, hj]

/-- For `k > 0`, each entry `firstCoalMean h.sizeFn (i+2)` of the coalescence vector is
strictly positive, including when adjacent epoch sizes agree. -/
theorem coalVector_pos {n k : ℕ} (h : PiecewiseHistory k) (hk : 0 < k) (i : Fin (n - 1)) :
    0 < coalVector n h.sizeFn i := by
  let a := (i.val + 2).choose 2
  have ha : 0 < a := Nat.choose_pos (by omega)
  rw [coalVector, firstCoalMean_eq_epochSum h hk (by omega), epochSum]
  apply sum_pos
  · intro j hj
    have hp : 0 < ∏ r ∈ range j, epochFactor h r ^ a := prod_pos fun r hr =>
      pow_pos (epochFactor_mem h (j := r) (by simp only [mem_range] at hr hj; omega)).1 _
    exact mul_pos (mul_pos (div_pos (h.size_pos j (mem_range.mp hj)) (Nat.cast_pos.mpr ha)) hp)
      (sub_pos.mpr (pow_lt_one₀ (factor_bounds h j).1 (factor_bounds h j).2 ha.ne'))
  · exact ⟨0, mem_range.mpr hk⟩

private def constantHistory (k : ℕ) (y : ℝ) (hy : 0 < y) : PiecewiseHistory k where
  size _ := y
  start j := j
  size_pos _ _ := hy
  start_zero := Nat.cast_zero
  start_lt j _ := by exact_mod_cast Nat.lt_succ_self j

private lemma coalConstant {k m : ℕ} (hk : 0 < k) (hm : 2 ≤ m) (y : ℝ) (hy : 0 < y) :
    firstCoalMean (constantHistory k y hy).sizeFn m = y / m.choose 2 := by
  have e := (constantHistory k y hy).choose_two_mul_firstCoalMean hk hm
  simp only [constantHistory, sub_self, zero_mul, sum_const_zero, add_zero] at e
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne')).mpr ((mul_comm ..).trans e)

/-- For `n ≥ 2`, one epoch gives the open ray through the vector of inverse pair counts.
For `n = 0` or `n = 1`, the coordinate type is empty and the image is a singleton. -/
theorem coalSet_one (n : ℕ) : coalSet n 1 =
    {c | ∃ y : ℝ, 0 < y ∧ ∀ i, c i = y / (i.val + 2).choose 2} := by
  ext c
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨h.size 0, h.size_pos 0 (by decide), fun i => ?_⟩
    have e := h.choose_two_mul_firstCoalMean (by decide) (m := i.val + 2) (by omega)
    simp only [Ico_self, sum_empty, add_zero] at e
    exact (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : 2 ≤ i.val + 2)).ne')).mpr
      ((mul_comm ..).trans e)
  · rintro ⟨y, hy, h⟩
    exact ⟨constantHistory 1 y hy, funext fun i => (coalConstant (by decide) (by omega) y hy).trans
      (h i).symm⟩

/-- For two lineages and every `k ≥ 1`, the attainable mean ranges over exactly `(0,∞)`. -/
theorem coalSet_two {k : ℕ} (hk : 0 < k) : coalSet 2 k = {c | 0 < c 0} := by
  ext c
  constructor
  · rintro ⟨h, rfl⟩
    exact coalVector_pos h hk 0
  · intro hc
    refine ⟨constantHistory k (c 0) hc, funext fun i => ?_⟩
    have e : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    subst i
    simpa [coalVector] using coalConstant hk (m := 2) (by decide) (c 0) hc

/-- Coordinate-sum normalization: `normalize v i = v i / (∑ j, v j)`. If the coordinate sum
is zero the normalized vector is zero, by totalized division. -/
def normalize {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ := fun i => v i / ∑ j, v j

/-- Normalization of a strictly positive vector of nonzero length retains strict positivity
and makes its sum exactly one. -/
theorem normalize_pos_sum {d : ℕ} (hd : 0 < d) {v : Fin d → ℝ} (hv : ∀ i, 0 < v i) :
    (∀ i, 0 < normalize v i) ∧ ∑ i, normalize v i = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : 0 < ∑ j, v j := sum_pos (fun j _ => hv j) univ_nonempty
  exact ⟨fun i => div_pos (hv i) hs, by simp only [normalize, ← sum_div, div_self hs.ne']⟩

/-- For `k > 0`, a vector `c` belongs to `coalSet n k` iff there are positive sizes
`y j` for `j < k`, factors `0 < x j < 1` for `j+1 < k`, and `x (k−1) = 0`, such that
`c i = epochSum k (choose(i+2,2)) x y` for every coordinate. No closure is taken. -/
theorem mem_coalSet_iff_epochSum {n k : ℕ} (hk : 0 < k) (c : Fin (n - 1) → ℝ) :
    c ∈ coalSet n k ↔ ∃ x y : ℕ → ℝ, (∀ j, j + 1 < k → x j ∈ Set.Ioo 0 1) ∧
      x (k - 1) = 0 ∧ (∀ j < k, 0 < y j) ∧
      ∀ i, c i = epochSum k ((i.val + 2).choose 2) x y := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨epochFactor h, h.size, fun _ => epochFactor_mem h, ?_, h.size_pos, fun i =>
      firstCoalMean_eq_epochSum h hk (by omega)⟩
    simp [epochFactor, show ¬ (k - 1 + 1 < k) by omega]
  · rintro ⟨x, y, hx, hlast, hy, hc⟩
    let h := ofFactors x y hx hy
    have he (r : ℕ) (hr : r < k) : epochFactor h r = x r := by
      by_cases hj : r + 1 < k
      · exact epochFactor_ofFactors x y hx hy hj
      · rw [epochFactor, ite_eq_right hj, show r = k - 1 by omega, hlast]
    refine ⟨h, funext fun i => ?_⟩
    change firstCoalMean h.sizeFn (i.val + 2) = c i
    rw [hc i, firstCoalMean_eq_epochSum h hk (by omega)]
    apply sum_congr rfl
    intro j hj
    have hprod : (∏ r ∈ range j, epochFactor h r ^ (i.val + 2).choose 2) =
        ∏ r ∈ range j, x r ^ (i.val + 2).choose 2 := prod_congr rfl fun r hr => by
      rw [he r (by simp only [mem_range] at hr hj; omega)]
    rw [hprod, he j (mem_range.mp hj)]
    rfl

/-- For `k > 0`, `c ∈ coalSet n k` and `r > 0`, also `r • c ∈ coalSet n k`:
scale sizes and calendar durations by the same factor. -/
theorem smul_mem_coalSet {n k : ℕ} (hk : 0 < k) {c : Fin (n - 1) → ℝ}
    (hc : c ∈ coalSet n k) {r : ℝ} (hr : 0 < r) : r • c ∈ coalSet n k := by
  obtain ⟨x, y, hx, hl, hy, h⟩ := (mem_coalSet_iff_epochSum hk c).mp hc
  refine (mem_coalSet_iff_epochSum hk _).mpr ⟨x, fun j => r * y j, hx, hl,
    fun j hj => mul_pos hr (hy j hj), fun i => ?_⟩
  change r * c i = _
  rw [h, epochSum, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- For every positive finite-epoch history the mean for three lineages is strictly less
than the mean for two. Both inequalities on the attainable wedge are strict. -/
theorem firstCoalMean_three_lt_two {k : ℕ} (h : PiecewiseHistory k) (hk : 0 < k) :
    firstCoalMean h.sizeFn 3 < firstCoalMean h.sizeFn 2 := by
  rw [firstCoalMean_eq_epochSum h hk (by decide), firstCoalMean_eq_epochSum h hk (by decide)]
  let x := epochFactor h
  simp only [epochSum, show Nat.choose 3 2 = 3 by decide, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat]
  simp only [pow_one, div_one]
  apply sum_lt_sum_of_nonempty (s := range k) ⟨0, mem_range.mpr hk⟩
  intro j hj
  have hx := factor_bounds h j
  change 0 ≤ x j ∧ x j < 1 at hx
  have hprod : 0 < ∏ r ∈ range j, x r := prod_pos fun r hr =>
    (epochFactor_mem h (j := r) (by simp only [mem_range] at hr hj; omega)).1
  have hle : (∏ r ∈ range j, x r ^ 3) ≤ ∏ r ∈ range j, x r :=
    prod_le_prod₀ (fun r _ => pow_nonneg (factor_bounds h r).1 _) fun r _ => by
      simpa using pow_le_pow_of_le_one (factor_bounds h r).1 (factor_bounds h r).2.le
        (show 1 ≤ 3 by decide)
  have hs := h.size_pos j (mem_range.mp hj)
  have hsub : 0 ≤ 1 - x j ^ 3 := sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2.le)
  have hstrict : 1 - x j ^ 3 < 3 * (1 - x j) := by
    nlinarith [mul_pos (sq_pos_of_pos (sub_pos.mpr hx.2)) (by linarith : 0 < x j + 2)]
  calc _ ≤ h.size j / 3 * (∏ r ∈ range j, x r) * (1 - x j ^ 3) := by gcongr
       _ < h.size j / 3 * (∏ r ∈ range j, x r) * (3 * (1 - x j)) := by gcongr
       _ = _ := by ring

/-- Three lineages and at least two epochs give exactly the open wedge `0 < c₃ < c₂`.
For a target `(a,b)` choose the first factor `b/a` and take all later sizes equal. -/
theorem coalSet_three {k : ℕ} (hk : 2 ≤ k) : coalSet 3 k = {c | 0 < c 1 ∧ c 1 < c 0} := by
  ext c
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨coalVector_pos h (by omega) 1, firstCoalMean_three_lt_two h (by omega)⟩
  · intro hc
    obtain ⟨hb, hba⟩ := hc
    let a := c 0
    let b := c 1
    let x := b / a
    have ha : 0 < a := hb.trans hba
    have hx : x ∈ Set.Ioo 0 1 := ⟨div_pos hb ha, (div_lt_one ha).mpr hba⟩
    have hb' : b = x * a := (div_mul_cancel₀ _ ha.ne').symm
    let u := a * x * (3 - x) / (1 - x ^ 2)
    let v := a * (1 - x)^2 / (x * (1 + x))
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have h2 : 0 < 1 - x ^ 2 := by nlinarith [mul_pos h1 (by linarith [hx.1] : 0 < 1 + x)]
    have hu : 0 < u := div_pos (mul_pos (mul_pos ha hx.1) (by linarith [hx.2])) h2
    have hv : 0 < v := div_pos (mul_pos ha (sq_pos_of_pos h1))
      (mul_pos hx.1 (by linarith [hx.1]))
    let y (j : ℕ) := if j = 0 then u else v
    let h := ofFactors (k := k) (fun _ => x) y (fun _ _ => hx)
      (fun j _ => by dsimp [y]; split <;> assumption)
    have mean (m : ℕ) (hm : 2 ≤ m) : (m.choose 2 : ℝ) * firstCoalMean h.sizeFn m =
        u + (v - u) * x ^ (m.choose 2) := by
      rw [h.choose_two_mul_firstCoalMean (by omega) hm,
        sum_eq_single_of_mem 1 (mem_Ico.mpr ⟨le_rfl, hk⟩)]
      · rw [survival_at_start h (m.choose 2) (by omega : 1 < k)]
        have he : epochFactor h 0 = x := epochFactor_ofFactors _ _ _ _ (by omega)
        simp [he, show h.size 0 = u by rfl, show h.size 1 = v by rfl]
      · intro j hj hj1
        have hj' := (mem_Ico.mp hj).1
        simp [h, ofFactors, y, show j ≠ 0 by omega, show j - 1 ≠ 0 by omega]
    refine ⟨h, funext fun i => ?_⟩
    have hx0 := hx.1.ne'
    have hp : 1 + x ≠ 0 := by linarith [hx.1]
    fin_cases i
    · change firstCoalMean h.sizeFn 2 = a
      have e := mean 2 (by decide)
      simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_one] at e
      rw [e]; dsimp [u, v]; field_simp [h2.ne']; ring
    · change firstCoalMean h.sizeFn 3 = b
      have e := mean 3 (by decide)
      norm_num only [show Nat.choose 3 2 = 3 by decide, Nat.cast_ofNat] at e
      rw [hb']; apply (mul_left_cancel₀ (a := (3 : ℝ)) (by norm_num))
      rw [e]; dsimp [u, v]; field_simp [h2.ne']; ring

/-- For `n ≥ 2` and `k > 0`, normalizing the coalescence image equals intersecting it with
the unit simplex. Under these hypotheses its coordinate sums are positive and the image is
closed under positive rescaling. -/
theorem normalize_coalSet {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    normalize '' coalSet n k = coalSet n k ∩ {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1} := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h, rfl⟩ := hw
    have hp := coalVector_pos (n := n) h hk
    have hs := normalize_pos_sum (by omega : 0 < n - 1) hp
    refine ⟨?_, fun i => (hs.1 i).le, hs.2⟩
    have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
    have ht := sum_pos (fun i (_ : i ∈ univ) => hp i) univ_nonempty
    convert smul_mem_coalSet hk (c := coalVector n h.sizeFn) ⟨h, rfl⟩ (inv_pos.mpr ht) using 1
    ext i
    simp [normalize, div_eq_mul_inv, mul_comm]
  · rintro ⟨hv, _, hs⟩
    exact ⟨v, hv, funext fun i => by simp [normalize, hs]⟩

/-- For a sample of size `n`, entry `(i,m)` is `classWeight n (i+1) (m+2)`, the
coefficient of first mean `c_{m+2}` in class `i+1`. Equivalently it sums
`K(n,i+1,j+2) R[n,m+2] L[m+2,j+2]` over `j : Fin (n−1)`; `j+2` is the actual lineage count.
Here `K` is the branch kernel, `R,L` the block-count eigenvectors. The Genetics appendix
attributes the recurrence for this transform to Polanski and Kimmel (2003), equations 13–15. -/
def sfsMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun i m =>
  classWeight n (i.val + 1) (lineageIndex m)

/-- The first-coalescence transform is invertible. Reversing the frequency rows makes
the branch kernel triangular; the passage from first means to holding means is triangular
in the opposite lineage order. Both diagonal products are nonzero. -/
theorem sfsMatrix_bijective (n : ℕ) : Function.Bijective (sfsMatrix n).mulVec := by
  let K : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
    Matrix.of fun i j => sfsKernel n (i.val + 1) (j.val + 2)
  let B : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun j m =>
    blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
      blockCountingLeftEigen n (lineageIndex m) (lineageIndex j)
  have he : sfsMatrix n = K * B := by
    ext i m
    simp only [sfsMatrix, classWeight_eq_shifted, K, B, Matrix.mul_apply, Matrix.of_apply,
      mul_assoc]
  have hKt : (K.submatrix Fin.revPerm id).IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    change sfsKernel n ((Fin.rev i).val + 1) (j.val + 2) = 0
    change sfsKernel n ((n - 1 - (i.val + 1)) + 1) (j.val + 2) = 0
    apply sfsKernel_eq_zero_of_lt <;> (have := i.isLt; omega)
  have hKd := hKt.det_ne_zero_iff.mpr (fun i => by
    change sfsKernel n ((n - 1 - (i.val + 1)) + 1) (i.val + 2) ≠ 0
    have hi := i.isLt
    convert (sfsKernel_diag_pos (n := n) (i := (n - 1 - (i.val + 1)) + 1)
      (by omega) (by omega)).ne' using 2; omega)
  have hK : K.det ≠ 0 := fun h => hKd (by rw [Matrix.det_permute, h, mul_zero])
  have hBt : B.IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    simp only [B, Matrix.of_apply, blockCountingLeftEigen, lineageIndex,
      show j.val + 2 ≠ 0 by omega, show ¬ i.val + 2 ≤ j.val + 2 by omega, ite_false, mul_zero]
  have hB := hBt.det_ne_zero_iff.mpr (fun i => by
    let m := i.val + 2
    have hm : m ≤ n := by have := i.isLt; dsimp [m]; omega
    have hn : 0 < n := by dsimp [m] at hm; omega
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hr : 0 < (n.descFactorial m : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm)
    have hs : 0 < (n.ascFactorial m : ℝ) := by rw [hp]; exact_mod_cast Nat.ascFactorial_pos p m
    have hq : 0 < (m.ascFactorial (m - 1) : ℝ) := by
      exact_mod_cast Nat.ascFactorial_pos (i.val + 1) (m - 1)
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by dsimp [m]; omega)
    change blockCountingRightEigen n (Fin.last n) (lineageIndex i) *
      blockCountingLeftEigen n (lineageIndex i) (lineageIndex i) ≠ 0
    change (n.descFactorial m : ℝ) / n.ascFactorial m *
      (if m = 0 then (if m = 0 then 1 else 0) else if m ≤ m then
        (2 * (m : ℝ) - 1) * (-1) ^ (m - m) * m.ascFactorial (m - 1) /
          (m.factorial * ((m - m).factorial : ℝ)) else 0) ≠ 0
    simp only [show m ≠ 0 by dsimp [m]; omega, ite_false, le_refl, ite_true, Nat.sub_self,
      pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    apply mul_ne_zero (div_pos hr hs).ne'
    exact (div_pos (mul_pos (by linarith : 0 < 2 * (m : ℝ) - 1) hq) (by positivity)).ne')
  have hu : IsUnit (sfsMatrix n) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by rw [he, Matrix.det_mul]; exact mul_ne_zero hK hB))
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

/-- The unnormalized spectrum image is `{Aₙ c | c ∈ coalSet n k}` with `Aₙ = sfsMatrix n`
and unit mutation rate per unit branch length. Its classes are `1,…,n−1`. -/
def spectrumSet (n k : ℕ) : Set (Fin (n - 1) → ℝ) := (sfsMatrix n).mulVec '' coalSet n k

/-- Coordinate `i` is `classLength η n (i+1)`, the raw sum
`∑_{k=2}^n K(n,i+1,k) ∫_{t>0} Pₙₖ(Rη(t)) dt` with `θ = 2`. Each nonintegrable occupation
contributes zero. For `n ≥ 2`, a time-changed Kingman genealogy with positive size, locally
integrable reciprocal size and integrable occupations gives an unnormalized expected spectrum.
An arbitrary function `η` need not define that model, even if the integrals are finite. -/
def occupationSpectrum (n : ℕ) (η : ℝ → ℝ) : Fin (n - 1) → ℝ := fun i =>
  classLength η n (i.val + 1)

private lemma integrableSurvival {k m : ℕ} (h : PiecewiseHistory k) (hk : 0 < k)
    (hm : 2 ≤ m) : IntegrableOn (fun t => Real.exp (-(m.choose 2 : ℝ) * cumRate h.sizeFn t))
      (Set.Ioi 0) := by
  have e := coalVector_pos (n := m) h hk ⟨m - 2, by omega⟩
  change 0 < firstCoalMean h.sizeFn (m - 2 + 2) at e
  rw [Nat.sub_add_cancel hm, firstCoalMean_eq_integral] at e
  by_contra bad
  exact e.ne' (integral_undef bad)

/-- Every positive-epoch piecewise history has positive size on nonnegative times,
locally integrable reciprocal size, and finite integrated pair survival. -/
theorem admissible_sizeFn {k : ℕ} (h : PiecewiseHistory k) (hk : 0 < k) : Admissible h.sizeFn := by
  refine ⟨fun _ => h.sizeFn_pos hk, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, hstart, hstop⟩ := h.exists_piece hk ht
    exact (h.cumRate_piece j hj t hstart fun hlt => (hstop hlt).le).1
  · simpa using integrableSurvival h hk (m := 2) le_rfl

private lemma integratedBlock {n k : ℕ} (h : PiecewiseHistory k) (hk : 0 < k)
    (j : Fin (n - 1)) :
    (∫ t in Set.Ioi (0 : ℝ), tavareProb n (j.val + 2) (cumRate h.sizeFn t)) =
      ∑ m : Fin (n - 1), blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
        blockCountingLeftEigen n (lineageIndex m) (lineageIndex j) * coalVector n h.sizeFn m := by
  let w (m : Fin (n - 1)) := blockCountingRightEigen n (Fin.last n) (lineageIndex m) *
    blockCountingLeftEigen n (lineageIndex m) (lineageIndex j)
  let f (m : Fin (n - 1)) (t : ℝ) := Real.exp (-((m.val + 2).choose 2 : ℝ) * cumRate h.sizeFn t)
  have e (t : ℝ) : tavareProb n (j.val + 2) (cumRate h.sizeFn t) = ∑ m, w m * f m t := by
    change tavareProb (Fin.last n).val (lineageIndex j).val _ = _
    rw [← exp_blockCountingGenerator_apply n _ (Fin.last n) (lineageIndex j) (by
      change 1 ≤ j.val + 2; omega) (Fin.le_last _), exp_smul_blockCountingGenerator,
      Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    have hn : 2 ≤ n := by have := j.isLt; omega
    refine (Finset.sum_of_injOn (s := (univ : Finset (Fin (n - 1))))
      (t := (univ : Finset (Fin (n + 1)))) lineageIndex ?_ ?_ ?_ ?_).symm
    · intro a ha b hb hab
      apply Fin.ext
      have := congrArg Fin.val hab
      change a.val + 2 = b.val + 2 at this
      omega
    · simp
    · intro m _ hm
      have hm2 : m.val < 2 := by
        by_contra! hge
        apply hm
        refine ⟨⟨m.val - 2, by have := m.isLt; omega⟩, mem_univ _, Fin.ext ?_⟩
        exact Nat.sub_add_cancel hge
      have he : blockCountingLeftEigen n m (lineageIndex j) = 0 := by
        change (if m.val = 0 then (if j.val + 2 = 0 then 1 else 0) else
          if j.val + 2 ≤ m.val then _ else 0) = 0
        simp [show ¬ j.val + 2 ≤ m.val by omega]
      rw [he, mul_zero]
    · intro m _
      dsimp [w, f, blockCountingEigenvalue, lineageIndex]
      rw [mul_comm (cumRate _ _)]
      ring
  change (∫ t in Set.Ioi (0 : ℝ), tavareProb n (j.val + 2) (cumRate h.sizeFn t)) = _
  simp_rw [e]
  rw [integral_finsetSum _ (fun m _ =>
    (integrableSurvival h hk (m := m.val + 2) (by omega)).const_mul (w m))]
  exact sum_congr rfl fun m _ => integral_const_mul _ _

/-- For `h : PiecewiseHistory k` with `k > 0`, the occupation spectrum of `h.sizeFn`
is `sfsMatrix n` applied to `coalVector n h.sizeFn`. Both integrals use the same history;
this theorem does not assume or assert a representation for arbitrary measurable histories. -/
theorem occupationSpectrum_eq {n k : ℕ} (hk : 0 < k) (h : PiecewiseHistory k) :
    occupationSpectrum n h.sizeFn = (sfsMatrix n).mulVec (coalVector n h.sizeFn) := by
  funext i
  let g (j : ℕ) := sfsKernel n (i.val + 1) j *
    ∫ t in Set.Ioi (0 : ℝ), tavareProb n j (cumRate h.sizeFn t)
  have reindex : ∑ j ∈ Icc 2 n, g j = ∑ j : Fin (n - 1), g (j.val + 2) := by
    symm
    apply sum_of_injOn (fun j : Fin (n - 1) => j.val + 2)
    · intro j _ l _ hjl
      exact Fin.ext (Nat.add_right_cancel hjl)
    · intro j _
      change j.val + 2 ∈ Icc 2 n
      exact mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩
    · intro m hm hm'
      exfalso
      apply hm'
      obtain ⟨h₂, hn⟩ := mem_Icc.mp hm
      exact ⟨⟨m - 2, by omega⟩, mem_univ _, Nat.sub_add_cancel h₂⟩
    · simp
  change 2 / 2 * (∑ j ∈ Icc 2 n, g j) = _
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul, reindex]
  simp only [g, integratedBlock h hk, mul_sum, Matrix.mulVec, dotProduct, sfsMatrix,
    Matrix.of_apply, classWeight_eq_shifted, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring

/-- For `k > 0`, an actual segregating class `1 ≤ b < n` of a `k`-epoch history has length
`∑_{m=2}^n cₘ W[n,b,m]`, with `cₘ = firstCoalMean h.sizeFn m`. The full state sum masks
indices zero and one. This is a specialization to piecewise histories, not a claim for all
histories satisfying the finite-mean conditions. -/
theorem classLength_eq_sum_firstCoalMean {n k b : ℕ} (hk : 0 < k) (h : PiecewiseHistory k)
    (hb : 1 ≤ b) (hbn : b < n) : classLength h.sizeFn n b =
      ∑ m : Fin (n + 1), if 2 ≤ m.val then firstCoalMean h.sizeFn m * classWeight n b m else 0 := by
  let i : Fin (n - 1) := ⟨b - 1, by omega⟩
  have hi : i.val + 1 = b := Nat.sub_add_cancel hb
  have e := congrFun (occupationSpectrum_eq (n := n) hk h) i
  rw [sum_masked_eq_shifted]
  simpa only [occupationSpectrum, Matrix.mulVec, dotProduct, sfsMatrix, Matrix.of_apply, coalVector,
    hi, mul_comm (classWeight _ _ _), lineageIndex] using e

open Filter Topology

private lemma rate_nonneg {k : ℕ} (h : PiecewiseHistory k) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cumRate h.sizeFn t := by
  have h0 : cumRate h.sizeFn 0 = 0 := by simp [cumRate]
  simpa only [h0] using (h.cumRate_strictMonoOn hk).monotoneOn
    (le_refl 0 : (0 : ℝ) ∈ Set.Ici 0) ht ht

/-- Past the last breakpoint the clock has constant positive slope and tends to infinity. -/
private lemma clock_atTop {k : ℕ} (h : PiecewiseHistory k) (hk : 0 < k) :
    Tendsto (cumRate h.sizeFn) atTop atTop := by
  let j := k - 1
  have hj : j < k := by dsimp [j]; omega
  apply tendsto_atTop.mpr
  intro B
  let S := h.start j
  let C := cumRate h.sizeFn S
  filter_upwards [eventually_ge_atTop (max S (S + (B - C) * h.size j))] with t ht
  have hS := (le_max_left _ _).trans ht
  have hB := (le_max_right _ _).trans ht
  rw [(h.cumRate_piece j hj t hS (fun hk' => by dsimp [j] at hk'; omega)).2]
  change B ≤ C + (t - S) / h.size j
  have hdiv := (le_div_iff₀ (h.size_pos j hj)).mpr (show (B - C) * h.size j ≤ t - S by linarith)
  linarith

/-- Integrated occupancy of two lineages is strictly positive. In the far tail of the
clock, the slowest exponential in Tavaré's expansion has a positive coefficient. -/
private lemma pairOccupation_pos {n k : ℕ} (hn : 2 ≤ n) (h : PiecewiseHistory k) (hk : 0 < k) :
    0 < ∫ t in Set.Ioi (0 : ℝ), tavareProb n 2 (cumRate h.sizeFn t) := by
  let a (m : ℕ) := (m * ((m : ℝ) - 1) / 2 : ℝ)
  let w (m : ℕ) := (2 * (m : ℝ) - 1) * (-1) ^ (m - 2) * ((2 : ℕ).ascFactorial (m - 1) : ℝ) *
    (n.descFactorial m : ℝ) / ((2 : ℕ).factorial * ((m - 2).factorial : ℝ) * n.ascFactorial m)
  have expand (u : ℝ) : tavareProb n 2 u = ∑ m ∈ Icc 2 n, Real.exp (-(a m) * u) * w m := by
    apply sum_congr rfl
    intro m _
    dsimp [a, w]; ring_nf
  have hnpos : 0 < n := by omega
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  have hw : 0 < w 2 := by
    have hd : 0 < (n.descFactorial 2 : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
    have hu : 0 < (n.ascFactorial 2 : ℝ) := by rw [hl]; exact_mod_cast Nat.ascFactorial_pos l 2
    norm_num [w, Nat.ascFactorial, Nat.factorial] at *
    positivity
  have lim (m : ℕ) (hm : m ∈ Icc 2 n) :
      Tendsto (fun u : ℝ => Real.exp ((1 - a m) * u) * w m) atTop
        (𝓝 (if m = 2 then w 2 else 0)) := by
    by_cases e : m = 2
    · subst m
      norm_num [a]
    · have h3 : (3 : ℝ) ≤ m := by exact_mod_cast (by have := (mem_Icc.mp hm).1; omega : 3 ≤ m)
      have hneg : 1 - a m < 0 := by dsimp [a]; nlinarith [sq_nonneg ((m : ℝ) - 3)]
      have hlim := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
      simpa [e] using hlim.mul_const (w m)
  have total := tendsto_finsetSum (Icc 2 n) lim
  simp only [sum_ite_eq', mem_Icc, le_refl, hn, and_self, ite_true] at total
  have eventuallyPos : ∀ᶠ t in atTop, 0 < tavareProb n 2 (cumRate h.sizeFn t) := by
    filter_upwards [(total.comp (clock_atTop h hk)).eventually_const_lt hw] with t ht
    set u := cumRate h.sizeFn t
    have e : Real.exp u * tavareProb n 2 u = ∑ m ∈ Icc 2 n, Real.exp ((1 - a m) * u) * w m := by
      rw [expand, mul_sum]
      exact sum_congr rfl fun m _ => by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    change 0 < ∑ m ∈ Icc 2 n, Real.exp ((1 - a m) * u) * w m at ht
    exact pos_of_mul_pos_right (e.symm ▸ ht) (Real.exp_pos _).le
  obtain ⟨T, hT⟩ := eventually_atTop.mp eventuallyPos
  have hint : IntegrableOn (fun t => tavareProb n 2 (cumRate h.sizeFn t)) (Set.Ioi 0) := by
    simp_rw [expand]
    apply integrable_finsetSum
    intro m hm
    have e : -(a m) = -((m.choose 2 : ℕ) : ℝ) := by rw [Nat.cast_choose_two]
    simp_rw [e]
    exact (integrableSurvival h hk (mem_Icc.mp hm).1).mul_const _
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hint).mpr
  · apply lt_of_lt_of_le (b := volume (Set.Ioo (max T 0) (max T 0 + 1)))
    · simp [Real.volume_Ioo]
    · apply measure_mono
      intro t ht
      exact ⟨(hT t ((le_max_left _ _).trans ht.1.le)).ne', (le_max_right _ _).trans_lt ht.1⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact tavareProb_nonneg (mem_Icc.mpr ⟨by decide, hn⟩) (rate_nonneg h hk ht.le)

/-- If `n ≥ 2`, `k > 0` and `v ∈ spectrumSet n k`, then `v i > 0` for every class `i`.
Each class receives a positive two-lineage contribution, and all other contributions are
nonnegative. This is positivity on the attainable set, not the entire positive orthant. -/
theorem spectrum_pos {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) {v : Fin (n - 1) → ℝ}
    (hv : v ∈ spectrumSet n k) (i : Fin (n - 1)) : 0 < v i := by
  obtain ⟨_, ⟨h, rfl⟩, rfl⟩ := hv
  rw [← occupationSpectrum_eq hk h]
  change 0 < 2 / 2 * ∑ j ∈ Icc 2 n, sfsKernel n (i.val + 1) j *
    ∫ t in Set.Ioi (0 : ℝ), tavareProb n j (cumRate h.sizeFn t)
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  have hker := SFSGrowth.sfsKernel_two_pos (n := n) (i := i.val + 1) (by omega)
    (by have := i.isLt; omega)
  apply sum_pos' _ ⟨2, mem_Icc.mpr ⟨le_rfl, hn⟩, mul_pos hker (pairOccupation_pos hn h hk)⟩
  intro j hj
  apply mul_nonneg (SFSGrowth.sfsKernel_nonneg _ _ _)
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  exact tavareProb_nonneg (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩)
    (rate_nonneg h hk ht.le)

/-- For `n ≥ 2` and `k > 0`, every spectrum in `spectrumSet n k` has strictly positive
entries and a positive total. Thus every vector in its normalized image has strictly positive
entries and coordinate sum one. Totalized division by a zero total still gives the zero vector,
not unit mass. -/
theorem normalized_spectrum_pos_sum {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    {v : Fin (n - 1) → ℝ} (hv : v ∈ normalize '' spectrumSet n k) :
    (∀ i, 0 < v i) ∧ ∑ i, v i = 1 := by
  obtain ⟨w, hw, rfl⟩ := hv
  exact normalize_pos_sum (by omega) (spectrum_pos hn hk hw)

/-- For four lineages the matrix acting on `(c₂,c₃,c₄)` has rows `(6/5,2,4/5)`,
`(6/5,0,−6/5)` and `(6/5,−2,4/5)` before normalization. -/
theorem sfsMatrix_four (c : Fin 3 → ℝ) : (sfsMatrix 4).mulVec c =
    ![6 / 5 * c 0 + 2 * c 1 + 4 / 5 * c 2, 6 / 5 * c 0 - 6 / 5 * c 2,
      6 / 5 * c 0 - 2 * c 1 + 4 / 5 * c 2] := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sfsMatrix,
    classWeight_eq_shifted,
    sfsKernel, lineageIndex, blockCountingRightEigen, blockCountingLeftEigen, Nat.choose,
    Nat.ascFactorial, Nat.descFactorial, Nat.factorial, Fin.last] <;> ring

/-- For four lineages and one positive constant-size epoch, the normalized spectrum image
is the singleton `{(6/11,3/11,2/11)}` (Proposition 5). -/
theorem normalized_spectrum_four_one : normalize '' spectrumSet 4 1 =
    {(![6 / 11, 3 / 11, 2 / 11] : Fin 3 → ℝ)} := by
  have calcRay (y : ℝ) (hy : 0 < y) :
      normalize ((sfsMatrix 4).mulVec (fun i => y / (i.val + 2).choose 2)) =
        (![6 / 11, 3 / 11, 2 / 11] : Fin 3 → ℝ) := by
    rw [sfsMatrix_four]
    ext i
    fin_cases i <;> norm_num [normalize, Fin.sum_univ_succ, Nat.choose] <;> field_simp <;> ring
  ext z
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    obtain ⟨y, hy, h⟩ := (coalSet_one 4 ▸ hc)
    exact funext h ▸ calcRay y hy
  · rintro rfl
    let c : Fin 3 → ℝ := fun i => 1 / (i.val + 2).choose 2
    refine ⟨_, ⟨c, coalSet_one 4 ▸ ⟨1, one_pos, fun _ => rfl⟩, rfl⟩, calcRay 1 one_pos⟩

/-- The endpoint `(1,0,0)` lies in the Euclidean closure of the normalized four-lineage,
two-epoch coalescence image but not in the image. Use sizes `x²,1` and factor `x → 0⁺`. -/
theorem boundary_endpoint_four :
    (![1, 0, 0] : Fin 3 → ℝ) ∈ closure (normalize '' coalSet 4 2) ∧
    (![1, 0, 0] : Fin 3 → ℝ) ∉ normalize '' coalSet 4 2 := by
  let w (x : ℝ) : Fin 3 → ℝ :=
    ![1 + x * (1 - x), (x * (1 - x ^ 3) + x ^ 2) / 3, (x * (1 - x ^ 6) + x ^ 5) / 6]
  have value : w 0 = ![1, 0, 0] := by norm_num [w]
  have hmem (x : ℝ) (hx : x ∈ Set.Ioo 0 1) : w x ∈ coalSet 4 2 := by
    let y (j : ℕ) := if j = 0 then x else x⁻¹
    let h := ofFactors (k := 2) (fun _ => x) y (fun _ _ => hx)
      (fun j _ => by
        dsimp [y]
        split
        · exact hx.1
        · exact inv_pos.mpr hx.1)
    have hfac : epochFactor h 0 = x := epochFactor_ofFactors _ _ _ _ (by decide)
    have hlast : epochFactor h 1 = 0 := rfl
    refine ⟨h, funext fun i => ?_⟩
    change firstCoalMean h.sizeFn (i.val + 2) = w x i
    rw [firstCoalMean_eq_epochSum h (by decide) (by omega)]
    fin_cases i <;> norm_num [epochSum, sum_range_succ, hfac, hlast, Nat.choose, w,
      show h.size 0 = x by rfl, show h.size 1 = x⁻¹ by rfl] <;> field_simp [hx.1.ne']
    ring
  have cont (i : Fin 3) : Continuous fun x => w x i := by fin_cases i <;> dsimp [w] <;> fun_prop
  have sums : Continuous fun x => ∑ i, w x i := continuous_finsetSum _ (fun i _ => cont i)
  have nz : ∑ i, w 0 i ≠ 0 := by rw [value]; norm_num [Fin.sum_univ_succ]
  have hlim : Tendsto (fun x => normalize (w x)) (𝓝[>] 0) (𝓝 (normalize (w 0))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((cont i).continuousAt.div sums.continuousAt nz).continuousWithinAt
  have he : normalize (w 0) = ![1, 0, 0] := by
    rw [value]; ext i; fin_cases i <;> norm_num [normalize, Fin.sum_univ_succ]
  refine ⟨he ▸ mem_closure_of_tendsto hlim ?_, ?_⟩
  · have h1 : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, h1] with x hx h1
    exact ⟨w x, hmem x ⟨hx, h1⟩, rfl⟩
  · rintro ⟨_, ⟨h, rfl⟩, heq⟩
    have hp := (normalize_pos_sum (by decide : 0 < 4 - 1)
      (coalVector_pos (n := 4) h (by decide))).1 (1 : Fin 3)
    rw [heq] at hp
    norm_num at hp

/-- For `a = choose(i+2,2)` and `D = choose(n,2)`, coordinate `i` is
`s^(D−a) t^(a−1) / a`. These degree `D−1` coordinates cancel the common factor `t`
of the homogeneous presentation in Lemma 9. At `[1:0]` the first coordinate survives;
for `n = 2` the projective image is a point. -/
def monomialLift (n : ℕ) (s t : ℂ) (i : Fin (n - 1)) : ℂ :=
  let a := (i.val + 2).choose 2
  s ^ (n.choose 2 - a) * t ^ (a - 1) / a

/-- Complex affine cone over the join of `p = [1:1/3:…]` with the secant formed from `r`
curve points (`r = 1` for the zeroth secant). Take all linear combinations, then their
Zariski closure, including limits of coalescing points. Real demographic sizes, unlike the
coefficients of this span, are positive. -/
def monomialJoinCone (n r : ℕ) : Set (Fin (n - 1) → ℂ) :=
  MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ
    {v | ∃ (u₀ : ℂ) (w s t : Fin r → ℂ), (∀ j, s j ≠ 0 ∨ t j ≠ 0) ∧
      v = u₀ • monomialLift n 1 1 + ∑ j, w j • monomialLift n (s j) (t j)})

end Domains.Biology.PopulationGenetics.Coalescent.PiecewiseSpectra
