/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soft thresholding on the intersection of two norm balls

For finite real scores, maximize their inner product with a vector of Euclidean norm at most
one and absolute-coordinate sum at most a nonnegative budget. Normalizing a soft residual
requires it to be nonzero. For a nonzero score and `0 ≤ c < √m`, where `m` counts the coordinates
of largest magnitude, an optimal block can split the budget equally across those coordinates
with matching signs and have Euclidean norm strictly below one.

## References

* D. Witten, R. Tibshirani and T. Hastie, *A penalized matrix decomposition*, Lemma 2.2,
  Algorithm 3 and Appendix A.2, <https://doi.org/10.1093/biostatistics/kxp008>.
* B. Cao et al., *Detection of protein complexes based on penalized matrix decomposition in a
  sparse protein–protein interaction network*, §3.2, <https://doi.org/10.3390/molecules23061460>.
-/

@[expose] public noncomputable section

open Finset NormedSpace WithLp Matrix
open scoped InnerProductSpace

namespace SoftThresholdBlock

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "E" => EuclideanSpace ℝ

/-- The absolute-coordinate sum of a finite real Euclidean vector. -/
def mass (x : E ι) : ℝ := ∑ i, |x i|

/-- The Euclidean unit ball intersected with the absolute-coordinate budget constraint. -/
def feasible (c : ℝ) : Set (E ι) := {x | ‖x‖ ≤ 1 ∧ mass x ≤ c}

/-- Coordinatewise signed soft thresholding; at nonnegative `d`, smaller magnitudes are zeroed. -/
def residual (a : E ι) (d : ℝ) : E ι :=
  toLp 2 fun i => Real.sign (a i) * max (|a i| - d) 0

private lemma mass_smul (r : ℝ) (x : E ι) : mass (r • x) = |r| * mass x := by
  simp only [mass, PiLp.smul_apply, smul_eq_mul, abs_mul, mul_sum]

private lemma inner_sum (a u : E ι) : ⟪a, u⟫_ℝ = ∑ i, a i * u i := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma scalar_clip (x d : ℝ) (hd : 0 ≤ d) :
    let b := Real.sign x * max (|x| - d) 0
    |x - b| ≤ d ∧ (x - b) * b = d * |b| := by
  dsimp only
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    rcases le_total (-x - d) 0 with h | h
    · simp [max_eq_right h, abs_of_neg hx]; linarith
    · rw [max_eq_left h, neg_one_mul, abs_of_nonpos (by linarith : -(-x - d) ≤ 0),
        abs_of_nonpos (by linarith : x - -(-x - d) ≤ 0)]
      constructor <;> nlinarith
  · simp [hd]
  · rw [Real.sign_of_pos hx, one_mul, abs_of_pos hx]
    rcases le_total (x - d) 0 with h | h
    · simp [max_eq_right h, abs_of_pos hx]; linarith
    · rw [max_eq_left h, abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ x - (x - d))]
      constructor <;> nlinarith

private lemma clip_le (a u : E ι) {d : ℝ} (hd : 0 ≤ d) :
    ⟪a - residual a d, u⟫_ℝ ≤ d * mass u := by
  rw [inner_sum, mass, mul_sum]
  refine sum_le_sum fun i _ => ?_
  let b := residual a d i
  change (a i - b) * u i ≤ d * |u i|
  calc
    _ ≤ |(a i - b) * u i| := le_abs_self _
    _ = |a i - b| * |u i| := abs_mul ..
    _ ≤ _ := mul_le_mul_of_nonneg_right (scalar_clip (a i) d hd).1 (abs_nonneg _)

private lemma clip_eq (a : E ι) {d : ℝ} (hd : 0 ≤ d) :
    ⟪a - residual a d, residual a d⟫_ℝ = d * mass (residual a d) := by
  rw [inner_sum, mass, mul_sum]
  exact sum_congr rfl fun i _ => (scalar_clip (a i) d hd).2

private lemma penalized_bound (a u : E ι) {d : ℝ} (hd : 0 ≤ d) (hu : ‖u‖ ≤ 1) :
    ⟪a, u⟫_ℝ ≤ ‖residual a d‖ + d * mass u := by
  have h := clip_le a u hd
  rw [inner_sub_left] at h
  have k := (real_inner_le_norm (residual a d) u).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  linarith

/-- For a nonnegative threshold and any vector feasible for the Euclidean unit ball and
absolute-coordinate budget `c`, the residual norm plus threshold times budget bounds its score. -/
theorem dual_bound (a : E ι) {u : E ι} {d c : ℝ} (hd : 0 ≤ d) (hu : u ∈ feasible c) :
    ⟪a, u⟫_ℝ ≤ ‖residual a d‖ + d * c :=
  (penalized_bound a u hd hu.1).trans (add_le_add_right (mul_le_mul_of_nonneg_left hu.2 hd) _)

private lemma normalized_score (a : E ι) {d : ℝ} (hd : 0 ≤ d) (hn : residual a d ≠ 0) :
    ⟪a, normalize (residual a d)⟫_ℝ = ‖residual a d‖ + d * mass (normalize (residual a d)) := by
  have h := clip_eq a hd
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
  rw [NormedSpace.normalize, real_inner_smul_right, mass_smul, abs_of_nonneg (by positivity)]
  field_simp [norm_ne_zero_iff.mpr hn]
  linarith

/-- A nonzero residual at a nonnegative threshold yields an optimal normalized block if the
normalized block fits the budget and either the threshold is zero or the budget is exhausted. -/
theorem normalized_optimal (a : E ι) {c d : ℝ} (hd : 0 ≤ d) (hn : residual a d ≠ 0)
    (hm : mass (normalize (residual a d)) ≤ c)
    (hs : d = 0 ∨ mass (normalize (residual a d)) = c) :
    normalize (residual a d) ∈ feasible c ∧
      IsMaxOn (inner ℝ a) (feasible c) (normalize (residual a d)) := by
  refine ⟨⟨(norm_normalize hn).le, hm⟩, fun u hu => ?_⟩
  change ⟪a, u⟫_ℝ ≤ ⟪a, normalize (residual a d)⟫_ℝ
  rw [normalized_score a hd hn]
  rcases hs with rfl | hs
  · simpa using dual_bound a hd hu
  · rw [hs]; exact dual_bound a hd hu

private lemma mass_normalize (x : E ι) : mass (normalize x) = mass x / ‖x‖ := by
  rw [NormedSpace.normalize, mass_smul, abs_of_nonneg (by positivity), div_eq_inv_mul]

omit [Fintype ι] in
/-- Zero threshold leaves every finite real score vector unchanged. -/
@[simp] theorem residual_zero (a : E ι) : residual a 0 = a := by
  apply PiLp.ext; intro i
  change Real.sign (a i) * max (|a i| - 0) 0 = a i
  rw [sub_zero, max_eq_left (abs_nonneg _)]
  rcases lt_trichotomy (a i) 0 with h | h | h
  · simp [Real.sign_of_neg h, abs_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h, abs_of_pos h]

/-- At a nonnegative budget, every feasible block maximizes a zero linear score. -/
theorem zero_score {u : E ι} {c : ℝ} (hu : u ∈ feasible c) :
    u ∈ feasible c ∧ IsMaxOn (inner ℝ (0 : E ι)) (feasible c) u :=
  ⟨hu, fun _ _ => by simp⟩

/-- At budget zero the feasible set consists exactly of the zero block. -/
theorem feasible_zero : feasible (ι := ι) 0 = {0} := by
  ext x
  constructor
  · intro hx
    have h := (sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ univ) => abs_nonneg (x i))).mp
      (le_antisymm hx.2 (sum_nonneg fun _ _ => abs_nonneg _))
    exact PiLp.ext fun i => abs_eq_zero.mp (h i (mem_univ _))
  · rintro rfl
    simp [feasible, mass]

/-- The set of coordinates where a finite real vector attains its greatest absolute score.
Here `‖a.ofLp‖` is the maximum norm of the underlying function, not the Euclidean norm `‖a‖`. -/
def top (a : E ι) : Finset ι := univ.filter fun i => |a i| = ‖a.ofLp‖

/-- Signs of the maximal-magnitude coordinates, extended by zero off that set. -/
def topSigns (a : E ι) : E ι :=
  toLp 2 fun i => if |a i| = ‖a.ofLp‖ then Real.sign (a i) else 0

/-- Put `c / m` times the score's sign on each of the `m` maximal-magnitude coordinates and
zero elsewhere. For a nonzero score and `0 ≤ c ≤ √m` this is a feasible optimal allocation. -/
def tiedBlock (a : E ι) (c : ℝ) : E ι := (c / (top a).card : ℝ) • topSigns a

private lemma peak_pos {a : E ι} (ha : a ≠ 0) : 0 < ‖a.ofLp‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact ha (PiLp.ext fun i => congrFun h i)

private lemma exists_top {a : E ι} (ha : a ≠ 0) : (top a).Nonempty := by
  by_contra he
  have h : ‖a.ofLp‖ < ‖a.ofLp‖ := (pi_norm_lt_iff (peak_pos ha)).2 fun i => by
    have hne : |a i| ≠ ‖a.ofLp‖ := fun hi => he ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    exact lt_of_le_of_ne (norm_le_pi_norm _ i) hne
  exact (lt_irrefl _ h)

private lemma top_abs {a : E ι} (ha : a ≠ 0) (i : ι) :
    |topSigns a i| = if |a i| = ‖a.ofLp‖ then 1 else 0 := by
  change |if |a i| = ‖a.ofLp‖ then Real.sign (a i) else 0| = _
  split_ifs with h
  · have hi : a i ≠ 0 := abs_pos.mp (h ▸ peak_pos ha : 0 < |a i|)
    rcases Real.sign_apply_eq_of_ne_zero _ hi with hs | hs <;> simp [hs]
  · simp

private lemma top_mass {a : E ι} (ha : a ≠ 0) : mass (topSigns a) = (top a).card := by
  simp [mass, top_abs ha, top]

private lemma top_norm {a : E ι} (ha : a ≠ 0) : ‖topSigns a‖ = √(top a).card := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  congr 1
  calc
    _ = ∑ i, |topSigns a i| ^ 2 := sum_congr rfl fun _ _ => (sq_abs _).symm
    _ = _ := by simp [top_abs ha, apply_ite (· ^ 2), top]

private lemma coord_bound (a u : E ι) (i : ι) : a i * u i ≤ ‖a.ofLp‖ * |u i| :=
  (le_abs_self _).trans <| (abs_mul ..).le.trans <|
    mul_le_mul_of_nonneg_right (norm_le_pi_norm a.ofLp i) (abs_nonneg _)

private lemma peak_bound (a u : E ι) : ⟪a, u⟫_ℝ ≤ ‖a.ofLp‖ * mass u := by
  rw [inner_sum, mass, mul_sum]
  exact sum_le_sum fun i _ => coord_bound a u i

private lemma top_score (a : E ι) : ⟪a, topSigns a⟫_ℝ = ‖a.ofLp‖ * mass (topSigns a) := by
  rw [inner_sum, mass, mul_sum]
  apply sum_congr rfl; intro i _
  change a i * (if |a i| = ‖a.ofLp‖ then Real.sign (a i) else 0) =
    ‖a.ofLp‖ * |if |a i| = ‖a.ofLp‖ then Real.sign (a i) else 0|
  split_ifs with h
  · rw [← h]
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · simp [Real.sign_of_neg hi, abs_of_neg hi]
    · simp [hi]
    · simp [Real.sign_of_pos hi, abs_of_pos hi]
  · simp

/-- For nonzero finite real scores, if the nonnegative budget is at most the square root of
its top multiplicity, the equal signed top allocation exhausts the budget, has norm `c / √m`
and is a feasible global block maximizer with score `maxᵢ |aᵢ| * c`. -/
theorem tied_optimal {a : E ι} (ha : a ≠ 0) {c : ℝ} (hc : 0 ≤ c) (ht : c ≤ √(top a).card) :
    mass (tiedBlock a c) = c ∧ ‖tiedBlock a c‖ = c / √(top a).card ∧
      ⟪a, tiedBlock a c⟫_ℝ = ‖a.ofLp‖ * c ∧ tiedBlock a c ∈ feasible c ∧
      IsMaxOn (inner ℝ a) (feasible c) (tiedBlock a c) := by
  have hm : 0 < ((top a).card : ℝ) := by exact_mod_cast card_pos.mpr (exists_top ha)
  have hr := Real.sqrt_pos.mpr hm
  have hscale := div_nonneg hc hm.le
  have hmass : mass (tiedBlock a c) = c := by
    rw [tiedBlock, mass_smul, abs_of_nonneg hscale, top_mass ha, div_mul_cancel₀ _ hm.ne']
  have hnorm : ‖tiedBlock a c‖ = c / √(top a).card := by
    rw [tiedBlock, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale, top_norm ha]
    apply (eq_div_iff hr.ne').mpr
    rw [mul_assoc, ← sq, Real.sq_sqrt hm.le, div_mul_cancel₀ _ hm.ne']
  have hval : ⟪a, tiedBlock a c⟫_ℝ = ‖a.ofLp‖ * c := by
    rw [tiedBlock, real_inner_smul_right, top_score, top_mass ha]
    field_simp
  refine ⟨hmass, hnorm, hval, ⟨hnorm.trans_le ((div_le_one hr).2 ht), hmass.le⟩, ?_⟩
  intro u hu
  exact (peak_bound a u).trans ((mul_le_mul_of_nonneg_left hu.2 (norm_nonneg _)).trans hval.ge)

/-- For a nonzero score and a nonnegative budget at most `√m` for `m` tied maximal magnitudes,
a feasible allocation is optimal exactly when it spends the budget and every nonzero coordinate
is on a maximal-magnitude score with matching sign. The weights need not be equal. -/
theorem tied_optimal_iff {a u : E ι} (ha : a ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (ht : c ≤ √(top a).card) (hu : u ∈ feasible c) :
    IsMaxOn (inner ℝ a) (feasible c) u ↔
      mass u = c ∧ ∀ i, u i ≠ 0 → i ∈ top a ∧ 0 ≤ a i * u i := by
  obtain ⟨_, _, hval, hfeas, _⟩ := tied_optimal ha hc ht
  have hmax := peak_pos ha
  constructor
  · intro h
    have hv : ‖a.ofLp‖ * c ≤ ⟪a, u⟫_ℝ := hval ▸ h hfeas
    have he := le_antisymm hu.2 ((mul_le_mul_iff_right₀ hmax).mp (hv.trans (peak_bound a u)))
    have hs := le_antisymm (peak_bound a u) (he ▸ hv)
    rw [inner_sum, mass, mul_sum] at hs
    have hall := (sum_eq_sum_iff_of_le (fun i _ => coord_bound a u i)).mp hs
    refine ⟨he, fun i hi => ?_⟩
    have hcoord := hall i (mem_univ _)
    have hpos : 0 ≤ a i * u i := hcoord ▸ mul_nonneg hmax.le (abs_nonneg _)
    have habs := abs_of_nonneg hpos
    rw [abs_mul, hcoord] at habs
    exact ⟨mem_filter.mpr ⟨mem_univ _, mul_right_cancel₀ (abs_ne_zero.mpr hi) habs⟩, hpos⟩
  · rintro ⟨hm, hs⟩ v hv
    have he : ⟪a, u⟫_ℝ = ‖a.ofLp‖ * mass u := by
      rw [inner_sum, mass, mul_sum]
      apply sum_congr rfl; intro i _
      by_cases hi : u i = 0
      · simp [hi]
      · obtain ⟨hi', hpos⟩ := hs i hi
        rw [← abs_of_nonneg hpos, abs_mul, (mem_filter.mp hi').2]
    exact (peak_bound a v).trans
      ((mul_le_mul_of_nonneg_left (hv.2.trans hm.ge) hmax.le).trans he.ge)

private lemma residual_ne {a : E ι} (ha : a ≠ 0) {d : ℝ} (hd : d < ‖a.ofLp‖) :
    residual a d ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_top ha
  have hi' : |a i| = ‖a.ofLp‖ := (mem_filter.mp hi).2
  have hp : a i ≠ 0 := abs_pos.mp (hi' ▸ peak_pos ha : 0 < |a i|)
  intro h
  have hzero := congrArg (fun x : E ι => x i) h
  change Real.sign (a i) * max (|a i| - d) 0 = 0 at hzero
  rw [hi', max_eq_left (sub_pos.mpr hd).le] at hzero
  exact (mul_ne_zero (Real.sign_eq_zero_iff.not.mpr hp) (sub_pos.mpr hd).ne') hzero

private lemma gap {a : E ι} (ha : a ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ b < ‖a.ofLp‖ ∧ ∀ i, i ∉ top a → |a i| ≤ b := by
  let v : ι → ℝ := fun i => if |a i| = ‖a.ofLp‖ then 0 else a i
  refine ⟨‖v‖, norm_nonneg _, (pi_norm_lt_iff (peak_pos ha)).2 fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : |a i| = ‖a.ofLp‖
    · simpa [v, hi] using peak_pos ha
    · simpa [v, hi] using lt_of_le_of_ne (norm_le_pi_norm a.ofLp i) hi
  · have hi' : |a i| ≠ ‖a.ofLp‖ := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    simpa [v, hi', Real.norm_eq_abs] using norm_le_pi_norm v i

private lemma last_residual (a : E ι) {d : ℝ} (hd : d < ‖a.ofLp‖)
    (hoff : ∀ i, i ∉ top a → |a i| ≤ d) :
    residual a d = (‖a.ofLp‖ - d) • topSigns a := by
  apply PiLp.ext; intro i
  change Real.sign (a i) * max (|a i| - d) 0 =
    (‖a.ofLp‖ - d) * (if |a i| = ‖a.ofLp‖ then Real.sign (a i) else 0)
  by_cases hi : |a i| = ‖a.ofLp‖
  · simp [hi, max_eq_left (sub_pos.mpr hd).le, mul_comm]
  · have hl := hoff i fun h => hi (mem_filter.mp h).2
    simp [hi, max_eq_right (sub_nonpos.mpr hl)]

/-- For nonzero finite real scores, the normalized residual has constant absolute-coordinate
sum `√m`, for `m` maximally tied coordinates, on a final nonempty interval strictly below the
peak magnitude. Its residual is nonzero throughout that interval. -/
theorem final_plateau {a : E ι} (ha : a ≠ 0) :
    ∃ b : ℝ, 0 ≤ b ∧ b < ‖a.ofLp‖ ∧ ∀ d ∈ Set.Ico b ‖a.ofLp‖,
      residual a d ≠ 0 ∧ mass (normalize (residual a d)) = √(top a).card := by
  obtain ⟨b, hb, hlt, hoff⟩ := gap ha
  refine ⟨b, hb, hlt, fun d ⟨hbd, hd⟩ => ⟨residual_ne ha hd, ?_⟩⟩
  rw [last_residual a hd (fun i hi => (hoff i hi).trans hbd),
    normalize_smul_of_pos (sub_pos.mpr hd), mass_normalize, top_mass ha, top_norm ha]
  have hm : 0 < ((top a).card : ℝ) := by exact_mod_cast card_pos.mpr (exists_top ha)
  rw [div_eq_iff (Real.sqrt_pos.mpr hm).ne', ← sq, Real.sq_sqrt hm.le]

private lemma continuous_mass : Continuous (mass (ι := ι)) := by
  unfold mass
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).abs

omit [Fintype ι] in
private lemma continuous_residual (a : E ι) : Continuous (residual a) := by
  apply (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
  exact continuous_pi fun i => continuous_const.mul ((continuous_const.sub continuous_id).max
    continuous_const)

/-- For a nonzero score, normalized residual mass is nonincreasing at nonnegative thresholds
strictly below the peak magnitude. Equality at distinct thresholds is allowed. -/
theorem antitone_mass {a : E ι} (ha : a ≠ 0) :
    AntitoneOn (fun d => mass (normalize (residual a d))) (Set.Ico 0 ‖a.ofLp‖) := by
  intro d hd e he hde
  rcases hde.eq_or_lt with rfl | hlt
  · exact le_rfl
  have nd := residual_ne ha hd.2
  have ne := residual_ne ha he.2
  have h₁ := penalized_bound a (normalize (residual a e)) hd.1 (norm_normalize ne).le
  have h₂ := penalized_bound a (normalize (residual a d)) he.1 (norm_normalize nd).le
  rw [normalized_score a he.1 ne] at h₁
  rw [normalized_score a hd.1 nd] at h₂
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hn)]

/-- For a nonzero score with `m` maximal-magnitude coordinates, no normalized residual at a
nonnegative threshold below the peak can have mass less than `√m`. -/
theorem sqrt_card_le_mass {a : E ι} (ha : a ≠ 0) {d : ℝ} (hd : d ∈ Set.Ico 0 ‖a.ofLp‖) :
    √(top a).card ≤ mass (normalize (residual a d)) := by
  obtain ⟨b, hb, hlt, h⟩ := final_plateau ha
  rcases le_total d b with hdb | hbd
  · rw [← (h b ⟨le_rfl, hlt⟩).2]; exact antitone_mass ha hd ⟨hb, hlt⟩ hdb
  · exact (h d ⟨hbd, hd.2⟩).2.ge

/-- For nonzero scores and a budget at least the square root of the top multiplicity but below
`‖a‖₁ / ‖a‖₂`, some strictly positive threshold below the peak yields a nonzero residual whose
normalization exhausts the budget. This is an existence statement, not a unique root. -/
theorem exists_threshold {a : E ι} (ha : a ≠ 0) {c : ℝ} (hmin : √(top a).card ≤ c)
    (hmax : c < mass a / ‖a‖) :
    ∃ d ∈ Set.Ioo 0 ‖a.ofLp‖, residual a d ≠ 0 ∧ mass (normalize (residual a d)) = c := by
  obtain ⟨b, hb, hlt, h⟩ := final_plateau ha
  let f := fun d => mass (normalize (residual a d))
  have hf : ContinuousOn f (Set.Icc 0 b) := by
    simp only [f, mass_normalize]
    exact (continuous_mass.comp (continuous_residual a)).continuousOn.div
      (continuous_residual a).norm.continuousOn fun d hd =>
        norm_ne_zero_iff.mpr (residual_ne ha (hd.2.trans_lt hlt))
  have h0 : c < f 0 := by simpa [f, mass_normalize] using hmax
  have hb' : f b ≤ c := (h b ⟨le_rfl, hlt⟩).2.trans_le hmin
  obtain ⟨d, hd, he⟩ := intermediate_value_Icc' hb hf ⟨hb', h0.le⟩
  have hpos := lt_of_le_of_ne hd.1 (fun hzero => h0.ne (hzero ▸ he.symm))
  exact ⟨d, ⟨hpos, hd.2.trans_lt hlt⟩, residual_ne ha (hd.2.trans_lt hlt), he⟩

/-- For nonzero finite real scores and budget at least `√m`, where `m` counts the coordinates
of largest absolute score, a normalized nonzero soft residual is a feasible block maximizer.
Its threshold is zero when the normalized score fits; otherwise its positive threshold
exhausts the budget. -/
theorem exists_normalized_optimal {a : E ι} (ha : a ≠ 0) {c : ℝ} (hc : √(top a).card ≤ c) :
    ∃ d ∈ Set.Ico 0 ‖a.ofLp‖, residual a d ≠ 0 ∧
      (mass a / ‖a‖ ≤ c → d = 0) ∧
      (c < mass a / ‖a‖ → 0 < d ∧ mass (normalize (residual a d)) = c) ∧
      normalize (residual a d) ∈ feasible c ∧ IsMaxOn (inner ℝ a) (feasible c)
        (normalize (residual a d)) := by
  by_cases h : mass a / ‖a‖ ≤ c
  · have hn : residual a 0 ≠ 0 := by simpa using ha
    refine ⟨0, ⟨le_rfl, peak_pos ha⟩, hn, fun _ => rfl, fun hl => (hl.not_ge h).elim, ?_⟩
    exact normalized_optimal a le_rfl hn (by simpa [mass_normalize] using h) (.inl rfl)
  · obtain ⟨d, hd, hn, hm⟩ := exists_threshold ha hc (lt_of_not_ge h)
    exact ⟨d, ⟨hd.1.le, hd.2⟩, hn, fun hl => (h hl).elim, fun _ => ⟨hd.1, hm⟩,
      normalized_optimal a hd.1.le hn hm.le (.inr hm)⟩

/-- Select a maximizer for a finite real score and nonnegative budget `c`. Return zero for a
zero score or zero budget. Otherwise return the normalized score if it fits; if not, use the
normalized nonzero residual at a positive threshold when `c ≥ √m`, where `m` counts the maximal
absolute scores. Below that boundary allocate the budget equally on those coordinates with
matching signs. For negative `c` the returned zero is infeasible. Selection is noncomputable. -/
def block (a : E ι) (c : ℝ) : E ι := by
  classical
  exact if ha : a = 0 then 0 else if c ≤ 0 then 0 else if h : mass a / ‖a‖ ≤ c then
    normalize a
  else if ht : √(top a).card ≤ c then
    normalize (residual a (exists_threshold ha ht (lt_of_not_ge h)).choose)
  else tiedBlock a c

/-- At every nonnegative budget the selected finite real block is feasible and its actual
linear score is at least that of every feasible competitor, including for zero scores. -/
theorem block_optimal (a : E ι) {c : ℝ} (hc : 0 ≤ c) :
    block a c ∈ feasible c ∧ IsMaxOn (inner ℝ a) (feasible c) (block a c) := by
  classical
  by_cases ha : a = 0
  · subst a
    simpa [block] using (zero_score (c := c) (u := (0 : E ι))
      (by simpa [feasible, mass] using hc))
  by_cases hzero : c ≤ 0
  · obtain rfl := le_antisymm hzero hc
    rw [feasible_zero]
    have hb : block a 0 = 0 := by simp [block, ha]
    rw [hb]
    exact ⟨rfl, fun _ hx => hx ▸ le_rfl⟩
  by_cases h : mass a / ‖a‖ ≤ c
  · have hmass : mass (normalize (residual a 0)) ≤ c := by simpa [mass_normalize] using h
    simpa [block, ha, hzero, h] using normalized_optimal a (d := 0) le_rfl
      (by simpa using ha) hmass (.inl rfl)
  by_cases ht : √(top a).card ≤ c
  · let ex := exists_threshold ha ht (lt_of_not_ge h)
    obtain ⟨hd, hn, hm⟩ := ex.choose_spec
    simpa [block, ha, hzero, h, ht, ex] using normalized_optimal a hd.1.le hn hm.le (.inr hm)
  · simpa [block, ha, hzero, h, ht] using (tied_optimal ha hc (lt_of_not_ge ht).le).2.2.2

/-- One alternating sweep for a finite real matrix: update the left block using `Xv`, then
the right block using `Xᵀu'`. From feasible inputs at nonnegative budgets, both selected blocks
are feasible and neither step decreases the same bilinear objective `uᵀXv`. Zero block scores
need no exceptional hypothesis. -/
theorem alternating_step (X : Matrix ι κ ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    {u : E ι} {v : E κ} (hu : u ∈ feasible c₁) (hv : v ∈ feasible c₂) :
    let u' := block (toLp 2 (X *ᵥ v.ofLp)) c₁
    let v' := block (toLp 2 (Xᵀ *ᵥ u'.ofLp)) c₂
    u' ∈ feasible c₁ ∧ v' ∈ feasible c₂ ∧
      u.ofLp ⬝ᵥ (X *ᵥ v.ofLp) ≤ u'.ofLp ⬝ᵥ (X *ᵥ v.ofLp) ∧
      u'.ofLp ⬝ᵥ (X *ᵥ v.ofLp) ≤ u'.ofLp ⬝ᵥ (X *ᵥ v'.ofLp) := by
  dsimp only
  let u' := block (toLp 2 (X *ᵥ v.ofLp)) c₁
  obtain ⟨hu', h₁⟩ := block_optimal (toLp 2 (X *ᵥ v.ofLp)) hc₁
  obtain ⟨hv', h₂⟩ := block_optimal (toLp 2 (Xᵀ *ᵥ u'.ofLp)) hc₂
  refine ⟨hu', hv', ?_, ?_⟩
  · simpa [EuclideanSpace.inner_eq_star_dotProduct] using h₁ hu
  · simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_transpose_mulVec, u'] using h₂ hv

end SoftThresholdBlock
