/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.IronedVirtualValuation
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Ironing a finite prior

For a `FiniteValuePrior`, the revenue curve is piecewise affine in the tail quantile. This file
constructs its least concave majorant as the infimum of the affine functions lying above the
knots, so every finite prior has ironed virtual values, and these are unique. The ironed
values are nondecreasing, and they are equal on the two segments next to any knot where the
majorant lies strictly above the curve (pooling). Summation by parts gives

`∑ m bar x - ∑ m φ x = ∑ (C(qᵢ₊₁) - R(qᵢ₊₁)) (xᵢ₊₁ - xᵢ)`

for the raw slopes `φ` (discrete virtual values) and every allocation `x`, so the ironed
virtual surplus dominates the virtual surplus for monotone `x`, with equality when `x` is
constant across every strict-gap knot. For finite incentive-compatible mechanisms the expected
payment is at most the virtual surplus minus the lowest type's utility, with equality when the
adjacent downward constraints bind.

These results do not construct an optimal multi-bidder auction.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §6, in the
  discrete tail-quantile form: (6.1)–(6.5) construct the ironed value; the summation by parts,
  the ironing inequality and its pooling equality correspond to (6.9), (6.12) and (6.13); and
  `IsLeastConcaveMajorant.slope_eq_of_gap` corresponds to the argument before (6.13) that the
  convex hull is flat where it lies strictly below the cumulative virtual value.
* J. D. Hartline, *Mechanism Design and Approximation*, Chapter 3: the quantile `1 - F(v)`
  (Definition 3.3.6), the ironed revenue curve as the concave hull of the price-posting revenue
  curve with the ironed virtual values as its slopes (Definition 3.3.8), and the bound of the
  virtual surplus by the ironed virtual surplus with its equality case (Theorem 3.3.9). These are
  the continuous counterparts of `sum_slope_sub_sum_rawSlope`,
  `AreIronedVirtualValues.sum_rawSlope_le` and `AreIronedVirtualValues.sum_rawSlope_eq`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

open Set Finset

/-- Concavity at a middle point, multiplied out: for `x ≤ y ≤ z` with `x, z ∈ s`,
`(z - y) C x + (y - x) C z ≤ (z - x) C y`. -/
private theorem concaveOn_mul_sub_le {s : Set ℝ} {C : ℝ → ℝ} (hC : ConcaveOn ℝ s C) {x y z : ℝ}
    (hx : x ∈ s) (hz : z ∈ s) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - y) * C x + (y - x) * C z ≤ (z - x) * C y := by
  rcases eq_or_lt_of_le (hxy.trans hyz) with hxz | hxz
  · have hy : y = x := le_antisymm (hxz ▸ hyz) hxy
    subst hy
    rw [← hxz]
    simp
  · have hd : 0 < z - x := sub_pos.mpr hxz
    have hne : z - x ≠ 0 := hd.ne'
    have key := hC.2 hx hz (div_nonneg (sub_nonneg.mpr hyz) hd.le)
      (div_nonneg (sub_nonneg.mpr hxy) hd.le) (by field_simp; ring)
    simp only [smul_eq_mul] at key
    have hpt : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by
      field_simp
      ring
    rw [hpt] at key
    have hm := mul_le_mul_of_nonneg_left key hd.le
    have e : (z - x) * ((z - y) / (z - x) * C x + (y - x) / (z - x) * C z) =
        (z - y) * C x + (y - x) * C z := by
      field_simp
    linarith

/-- Affine functions are concave on `[0, 1]`. -/
private theorem concaveOn_affine (α β : ℝ) : ConcaveOn ℝ (Icc 0 1) (fun q ↦ α + β * q) := by
  refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h1 : α * (a + b) = α := by rw [hab, mul_one]
  linarith

/-- Slopes of a concave function decrease: for `a < b ≤ c < d` in `[0, 1]`, the slope on
`[c, d]` is at most the slope on `[a, b]`. -/
private theorem slope_le_of_concaveOn {C : ℝ → ℝ} (hC : ConcaveOn ℝ (Icc 0 1) C) {a b c d : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) : (C d - C c) / (d - c) ≤ (C b - C a) / (b - a) := by
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hab.le, (hbc.trans hcd.le).trans hd.2⟩
  have hc : c ∈ Icc (0 : ℝ) 1 := ⟨(ha.1.trans hab.le).trans hbc, hcd.le.trans hd.2⟩
  rcases eq_or_lt_of_le hbc with rfl | hbc'
  · exact hC.slope_anti_adjacent ha hd hab hcd
  · exact (hC.slope_anti_adjacent hb hd hbc' hcd).trans (hC.slope_anti_adjacent ha hc hab hbc')

/-- Summation by parts on `range (N + 1)` with prefix values `A`. -/
private theorem sum_range_sub_mul_eq (A x : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N + 1), (A (i + 1) - A i) * x i =
      A (N + 1) * x N - A 0 * x 0 - ∑ i ∈ range N, A (i + 1) * (x (i + 1) - x i) := by
  induction N with
  | zero => rw [sum_range_one, range_zero, sum_empty]; ring
  | succ N ih => rw [sum_range_succ, ih, sum_range_succ]; ring

/-- Summation by parts over `Fin (n + 1)`, with values `A` on the `n + 2` knots. -/
private theorem sum_fin_sub_mul_eq {n : ℕ} (A : Fin (n + 2) → ℝ) (x : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), (A i.succ - A i.castSucc) * x i =
      A (Fin.last _) * x (Fin.last _) - A 0 * x 0 -
        ∑ i : Fin n, A i.succ.castSucc * (x i.succ - x i.castSucc) := by
  let A' : ℕ → ℝ := fun k ↦ A ⟨min k (n + 1), by omega⟩
  let x' : ℕ → ℝ := fun k ↦ x ⟨min k n, by omega⟩
  have hA : ∀ j : Fin (n + 2), A j = A' j.val := fun j ↦ congrArg A (Fin.ext (by
    have := j.isLt
    simp only
    omega))
  have hx : ∀ i : Fin (n + 1), x i = x' i.val := fun i ↦ congrArg x (Fin.ext (by
    have := i.isLt
    simp only
    omega))
  have h1 : ∑ i : Fin (n + 1), (A i.succ - A i.castSucc) * x i =
      ∑ k ∈ range (n + 1), (A' (k + 1) - A' k) * x' k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (A' (k + 1) - A' k) * x' k)]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hA i.succ, hA i.castSucc, hx i]
    rfl
  have h2 : ∑ i : Fin n, A i.succ.castSucc * (x i.succ - x i.castSucc) =
      ∑ k ∈ range n, A' (k + 1) * (x' (k + 1) - x' k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ A' (k + 1) * (x' (k + 1) - x' k))]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hA i.succ.castSucc, hx i.succ, hx i.castSucc]
    rfl
  rw [h1, h2, sum_range_sub_mul_eq, hA (Fin.last _), hA 0, hx (Fin.last _), hx 0]
  simp

namespace FiniteValuePrior

variable {n : ℕ} (P : FiniteValuePrior n)

/-! ### Quantiles, knots and raw slopes -/

/-- Tail quantiles strictly decrease along the knots. -/
theorem tailQuantile_strictAnti : StrictAnti P.tailQuantile :=
  Fin.strictAnti_iff_succ_lt.mpr fun i ↦ by
    have := P.tailQuantile_sub_tailQuantile_succ i
    linarith [P.mass_pos i]

/-- Tail quantiles are nonnegative. -/
theorem tailQuantile_nonneg (j : Fin (n + 2)) : 0 ≤ P.tailQuantile j :=
  Finset.sum_nonneg fun i _ ↦ (P.mass_pos i).le

/-- Tail quantiles lie in `[0, 1]`. -/
theorem tailQuantile_mem_Icc (j : Fin (n + 2)) : P.tailQuantile j ∈ Icc (0 : ℝ) 1 :=
  ⟨P.tailQuantile_nonneg j, by
    rw [← P.tailQuantile_zero]
    exact P.tailQuantile_strictAnti.antitone (Fin.zero_le j)⟩

/-- The knot of a listed value is the value times its tail probability. -/
theorem revenueKnot_castSucc (i : Fin (n + 1)) :
    P.revenueKnot i.castSucc = P.value i * P.tailQuantile i.castSucc := by
  simp only [revenueKnot, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]

/-- The terminal knot has revenue zero. -/
@[simp] theorem revenueKnot_last : P.revenueKnot (Fin.last (n + 1)) = 0 := by
  simp [revenueKnot]

/-- The raw slope of the revenue curve on the segment of value `i`, between the tail
quantiles after and at `i`. For `i < n` it is the discrete virtual value
`vᵢ - (vᵢ₊₁ - vᵢ) qᵢ₊₁ / mᵢ`; for the top value `i = n` it is `vₙ`. -/
noncomputable def rawSlope (i : Fin (n + 1)) : ℝ :=
  (P.revenueKnot i.castSucc - P.revenueKnot i.succ) / P.mass i

/-- Mass times raw slope is the knot increment. -/
theorem mass_mul_rawSlope (i : Fin (n + 1)) :
    P.mass i * P.rawSlope i = P.revenueKnot i.castSucc - P.revenueKnot i.succ := by
  have := (P.mass_pos i).ne'
  unfold rawSlope
  field_simp

/-- A revenue curve takes the knot value at each tail quantile. -/
theorem IsRevenueCurve.apply_tailQuantile {P : FiniteValuePrior n} {R : ℝ → ℝ}
    (hR : P.IsRevenueCurve R) (j : Fin (n + 2)) : R (P.tailQuantile j) = P.revenueKnot j := by
  induction j using Fin.lastCases with
  | last => simpa using hR (Fin.last n) 0 ⟨le_rfl, zero_le_one⟩
  | cast i => simpa using hR i 1 ⟨zero_le_one, le_rfl⟩

/-- On a segment, a revenue curve is the affine interpolation of the two knots. -/
theorem IsRevenueCurve.mass_mul_eq {P : FiniteValuePrior n} {R : ℝ → ℝ}
    (hR : P.IsRevenueCurve R) (i : Fin (n + 1)) {q : ℝ}
    (hq : q ∈ Icc (P.tailQuantile i.succ) (P.tailQuantile i.castSucc)) :
    P.mass i * R q = (P.tailQuantile i.castSucc - q) * P.revenueKnot i.succ +
      (q - P.tailQuantile i.succ) * P.revenueKnot i.castSucc := by
  have hm := P.tailQuantile_sub_tailQuantile_succ i
  have hpos := P.mass_pos i
  have hd : P.tailQuantile i.castSucc - P.tailQuantile i.succ ≠ 0 := by rw [hm]; exact hpos.ne'
  have hd' : 0 < P.tailQuantile i.castSucc - P.tailQuantile i.succ := by rw [hm]; exact hpos
  set t := (q - P.tailQuantile i.succ) / (P.tailQuantile i.castSucc - P.tailQuantile i.succ)
    with ht
  have h := hR i t ⟨div_nonneg (by linarith [hq.1]) hd'.le,
    (div_le_one hd').mpr (by linarith [hq.2])⟩
  have hq' : (1 - t) * P.tailQuantile i.succ + t * P.tailQuantile i.castSucc = q := by
    rw [ht]
    field_simp
    ring
  rw [hq'] at h
  rw [h, ← hm, ht]
  field_simp
  ring

/-- Every quantile in `[0, 1]` lies on some segment. -/
theorem exists_mem_segment {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin (n + 1), q ∈ Icc (P.tailQuantile i.succ) (P.tailQuantile i.castSucc) := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n + 1, P.tailQuantile (⟨k, hk⟩ : Fin (n + 1)).succ ≤ q :=
    ⟨n, Nat.lt_succ_self n, by
      have he : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).succ = Fin.last (n + 1) := rfl
      rw [he, tailQuantile_last]
      exact hq.1⟩
  obtain ⟨hk, hks⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hk⟩, hks, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · have he : (⟨Nat.find hex, hk⟩ : Fin (n + 1)).castSucc = 0 :=
      Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; exact h0)
    rw [he, tailQuantile_zero]
    exact hq.2
  · have hmin := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    push Not at hmin
    have hlt := hmin (by omega)
    have he : (⟨Nat.find hex - 1, by omega⟩ : Fin (n + 1)).succ =
        (⟨Nat.find hex, hk⟩ : Fin (n + 1)).castSucc :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    rw [he] at hlt
    exact hlt.le

/-- Two revenue curves agree on `[0, 1]`. -/
theorem IsRevenueCurve.eqOn {P : FiniteValuePrior n} {R R' : ℝ → ℝ} (hR : P.IsRevenueCurve R)
    (hR' : P.IsRevenueCurve R') : EqOn R R' (Icc 0 1) := by
  intro q hq
  obtain ⟨i, hi⟩ := P.exists_mem_segment hq
  exact mul_left_cancel₀ (P.mass_pos i).ne'
    ((hR.mass_mul_eq i hi).trans (hR'.mass_mul_eq i hi).symm)

/-- A function concave on `[0, 1]` that lies above every knot lies above the revenue curve on
`[0, 1]`. -/
theorem IsRevenueCurve.le_of_concaveOn {P : FiniteValuePrior n} {R D : ℝ → ℝ}
    (hR : P.IsRevenueCurve R) (hD : ConcaveOn ℝ (Icc 0 1) D)
    (hk : ∀ j, P.revenueKnot j ≤ D (P.tailQuantile j)) : ∀ q ∈ Icc (0 : ℝ) 1, R q ≤ D q := by
  intro q hq
  obtain ⟨i, hi⟩ := P.exists_mem_segment hq
  have h := hR.mass_mul_eq i hi
  have h3 := concaveOn_mul_sub_le hD (P.tailQuantile_mem_Icc i.succ)
    (P.tailQuantile_mem_Icc i.castSucc) hi.1 hi.2
  have hm := P.tailQuantile_sub_tailQuantile_succ i
  have hs := mul_le_mul_of_nonneg_left (hk i.succ) (sub_nonneg.mpr hi.2)
  have hc := mul_le_mul_of_nonneg_left (hk i.castSucc) (sub_nonneg.mpr hi.1)
  have : P.mass i * R q ≤ P.mass i * D q := by rw [h, ← hm]; linarith
  exact le_of_mul_le_mul_left this (P.mass_pos i)

/-! ### A canonical revenue curve -/

/-- The affine function on segment `i` through its two knots. -/
noncomputable def segmentValue (i : Fin (n + 1)) (q : ℝ) : ℝ :=
  P.revenueKnot i.succ + (q - P.tailQuantile i.succ) * P.rawSlope i

/-- The segment interpolation passes through the lower knot. -/
theorem segmentValue_succ (i : Fin (n + 1)) :
    P.segmentValue i (P.tailQuantile i.succ) = P.revenueKnot i.succ := by
  simp [segmentValue]

/-- The segment interpolation passes through the upper knot. -/
theorem segmentValue_castSucc (i : Fin (n + 1)) :
    P.segmentValue i (P.tailQuantile i.castSucc) = P.revenueKnot i.castSucc := by
  rw [segmentValue, P.tailQuantile_sub_tailQuantile_succ, P.mass_mul_rawSlope]
  ring

/-- Two segments containing the same quantile interpolate to the same value there. -/
theorem segmentValue_eq_of_mem {i i' : Fin (n + 1)} {q : ℝ}
    (hq : q ∈ Icc (P.tailQuantile i.succ) (P.tailQuantile i.castSucc))
    (hq' : q ∈ Icc (P.tailQuantile i'.succ) (P.tailQuantile i'.castSucc)) :
    P.segmentValue i q = P.segmentValue i' q := by
  rcases lt_trichotomy i i' with hlt | rfl | hlt
  · have hle : i.succ ≤ i'.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hlt
    have h1 := P.tailQuantile_strictAnti.antitone hle
    have hq1 : q = P.tailQuantile i.succ := by linarith [hq.1, hq'.2]
    have hq2 : q = P.tailQuantile i'.castSucc := by linarith [hq.1, hq'.2]
    have he : i'.castSucc = i.succ := P.tailQuantile_strictAnti.injective (by linarith)
    calc P.segmentValue i q = P.revenueKnot i.succ := by rw [hq1, segmentValue_succ]
      _ = P.revenueKnot i'.castSucc := by rw [he]
      _ = P.segmentValue i' q := by rw [hq2, segmentValue_castSucc]
  · rfl
  · have hle : i'.succ ≤ i.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hlt
    have h1 := P.tailQuantile_strictAnti.antitone hle
    have hq1 : q = P.tailQuantile i'.succ := by linarith [hq'.1, hq.2]
    have hq2 : q = P.tailQuantile i.castSucc := by linarith [hq'.1, hq.2]
    have he : i.castSucc = i'.succ := P.tailQuantile_strictAnti.injective (by linarith)
    calc P.segmentValue i q = P.revenueKnot i.castSucc := by rw [hq2, segmentValue_castSucc]
      _ = P.revenueKnot i'.succ := by rw [he]
      _ = P.segmentValue i' q := by rw [hq1, segmentValue_succ]

open Classical in
/-- The canonical revenue curve: the affine interpolation on a segment containing `q`, and
`0` off `[0, 1]`. -/
noncomputable def revenueCurve (q : ℝ) : ℝ :=
  if h : ∃ i : Fin (n + 1), q ∈ Icc (P.tailQuantile i.succ) (P.tailQuantile i.castSucc) then
    P.segmentValue h.choose q else 0

/-- On a segment, the canonical revenue curve is that segment's interpolation. -/
theorem revenueCurve_eq {i : Fin (n + 1)} {q : ℝ}
    (hq : q ∈ Icc (P.tailQuantile i.succ) (P.tailQuantile i.castSucc)) :
    P.revenueCurve q = P.segmentValue i q := by
  have h : ∃ i : Fin (n + 1), q ∈ Icc (P.tailQuantile i.succ) (P.tailQuantile i.castSucc) :=
    ⟨i, hq⟩
  rw [revenueCurve, dite_eq_left_of_eq_true (eq_true h)]
  exact P.segmentValue_eq_of_mem h.choose_spec hq

/-- Every finite prior has a revenue curve. -/
theorem isRevenueCurve_revenueCurve : P.IsRevenueCurve P.revenueCurve := by
  intro i t ht
  have hm := P.tailQuantile_sub_tailQuantile_succ i
  have hle := (P.tailQuantile_strictAnti (Fin.castSucc_lt_succ (i := i))).le
  have hmem : (1 - t) * P.tailQuantile i.succ + t * P.tailQuantile i.castSucc ∈
      Icc (P.tailQuantile i.succ) (P.tailQuantile i.castSucc) :=
    ⟨by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hle)],
      by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hle)]⟩
  rw [P.revenueCurve_eq hmem, segmentValue]
  have e : (1 - t) * P.tailQuantile i.succ + t * P.tailQuantile i.castSucc -
      P.tailQuantile i.succ = t * P.mass i := by rw [← hm]; ring
  rw [e, mul_assoc, P.mass_mul_rawSlope]
  ring

/-! ### The least concave majorant -/

/-- Coefficients `(α, β)` of the affine functions `q ↦ α + β q` lying weakly above every knot
of the revenue curve. -/
def affineMajorants : Set (ℝ × ℝ) :=
  {c | ∀ j, P.revenueKnot j ≤ c.1 + c.2 * P.tailQuantile j}

/-- The infimum of all affine functions lying above the knots: the least concave majorant of
the revenue curve on `[0, 1]` (`isLeastConcaveMajorant_ironingMajorant`). -/
noncomputable def ironingMajorant (q : ℝ) : ℝ :=
  sInf ((fun c : ℝ × ℝ ↦ c.1 + c.2 * q) '' P.affineMajorants)

/-- A large constant lies above every knot. -/
theorem affineMajorants_nonempty : P.affineMajorants.Nonempty :=
  ⟨(∑ k, |P.revenueKnot k|, 0), fun j ↦ by
    simp only [zero_mul, add_zero]
    exact (le_abs_self _).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (P.revenueKnot k)) (Finset.mem_univ j))⟩

/-- Each knot is bounded by the sum of the absolute knot values. -/
private theorem revenueKnot_le_sum_abs (j : Fin (n + 2)) :
    |P.revenueKnot j| ≤ ∑ k, |P.revenueKnot k| :=
  Finset.single_le_sum (fun k _ ↦ abs_nonneg (P.revenueKnot k)) (Finset.mem_univ j)

/-- A steep affine majorant through the terminal knot `(0, 0)`. -/
private theorem exists_affineMajorant_zero : ∃ K : ℝ, ((0 : ℝ), K) ∈ P.affineMajorants := by
  set S := ∑ k, |P.revenueKnot k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hmn := P.mass_pos (Fin.last n)
  refine ⟨S / P.mass (Fin.last n), fun j ↦ ?_⟩
  simp only [zero_add]
  induction j using Fin.lastCases with
  | last => simp
  | cast i =>
    have hq : P.mass (Fin.last n) ≤ P.tailQuantile i.castSucc := by
      have h := P.tailQuantile_sub_tailQuantile_succ (Fin.last n)
      rw [Fin.succ_last, tailQuantile_last, sub_zero] at h
      rw [← h]
      exact P.tailQuantile_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
    have h1 : S ≤ S / P.mass (Fin.last n) * P.tailQuantile i.castSucc := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmn]
      exact mul_le_mul_of_nonneg_left hq hS
    exact (le_abs_self _).trans ((P.revenueKnot_le_sum_abs _).trans h1)

/-- A steep affine majorant through the knot at quantile `1`. -/
private theorem exists_affineMajorant_one :
    ∃ K : ℝ, (P.revenueKnot 0 + K, -K) ∈ P.affineMajorants := by
  set S := ∑ k, |P.revenueKnot k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hm0 := P.mass_pos 0
  refine ⟨2 * S / P.mass 0, fun j ↦ ?_⟩
  induction j using Fin.cases with
  | zero => simp
  | succ i =>
    have hq : P.tailQuantile i.succ ≤ 1 - P.mass 0 := by
      have h := P.tailQuantile_sub_tailQuantile_succ 0
      rw [Fin.castSucc_zero, tailQuantile_zero] at h
      have h2 : P.tailQuantile i.succ ≤ P.tailQuantile (0 : Fin (n + 1)).succ :=
        P.tailQuantile_strictAnti.antitone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
      linarith
    have h1 : 2 * S ≤ 2 * S / P.mass 0 * (1 - P.tailQuantile i.succ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have ha := P.revenueKnot_le_sum_abs i.succ
    have hb := P.revenueKnot_le_sum_abs 0
    have hc := le_abs_self (P.revenueKnot i.succ)
    have hd := neg_abs_le (P.revenueKnot 0)
    simp only
    nlinarith

variable {P} in
/-- The infimum lies below every affine majorant on `[0, 1]`. -/
theorem ironingMajorant_le {c : ℝ × ℝ} (hc : c ∈ P.affineMajorants) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : P.ironingMajorant q ≤ c.1 + c.2 * q := by
  refine csInf_le ⟨P.revenueCurve q, ?_⟩ ⟨c, hc, rfl⟩
  rintro _ ⟨c', hc', rfl⟩
  exact P.isRevenueCurve_revenueCurve.le_of_concaveOn (concaveOn_affine c'.1 c'.2) hc' q hq

variable {P} in
/-- The infimum lies above every revenue curve on `[0, 1]`. -/
theorem le_ironingMajorant {R : ℝ → ℝ} (hR : P.IsRevenueCurve R) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : R q ≤ P.ironingMajorant q := by
  refine le_csInf (P.affineMajorants_nonempty.image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  exact hR.le_of_concaveOn (concaveOn_affine c.1 c.2) hc q hq

/-- The infimum of affine majorants is concave on `[0, 1]`. -/
theorem concaveOn_ironingMajorant : ConcaveOn ℝ (Icc 0 1) P.ironingMajorant := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_csInf (P.affineMajorants_nonempty.image _) ?_
  rintro _ ⟨c, hc, rfl⟩
  have h1 := ironingMajorant_le hc hx
  have h2 := ironingMajorant_le hc hy
  dsimp only
  have e : c.1 + c.2 * (a * x + b * y) = a * (c.1 + c.2 * x) + b * (c.1 + c.2 * y) := by
    linear_combination (-c.1) * hab
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- The infimum of affine majorants lies below every concave function on `[0, 1]` that lies
above the knots. The proof finds, around each quantile, two supporting knots whose chord is
itself an affine majorant. -/
theorem ironingMajorant_le_of_concaveOn {D : ℝ → ℝ} (hD : ConcaveOn ℝ (Icc 0 1) D)
    (hDk : ∀ j, P.revenueKnot j ≤ D (P.tailQuantile j)) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    P.ironingMajorant q ≤ D q := by
  classical
  set Q := P.tailQuantile
  set R := P.revenueKnot
  let Sup : Fin (n + 2) → Prop := fun j ↦ ∃ c ∈ P.affineMajorants, c.1 + c.2 * Q j = R j
  have hlast : Sup (Fin.last (n + 1)) := by
    obtain ⟨K, hK⟩ := P.exists_affineMajorant_zero
    exact ⟨_, hK, by simp [Q, R]⟩
  have hzero : Sup 0 := by
    obtain ⟨K, hK⟩ := P.exists_affineMajorant_one
    exact ⟨_, hK, by simp [Q, R]⟩
  obtain ⟨t, htS, htmax⟩ := Finset.exists_max_image (univ.filter fun j ↦ Sup j ∧ Q j ≤ q) Q
    ⟨Fin.last (n + 1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hlast, by
      simp only [Q, tailQuantile_last]; exact hq.1⟩⟩
  obtain ⟨s, hsS, hsmin⟩ := Finset.exists_min_image (univ.filter fun j ↦ Sup j ∧ q ≤ Q j) Q
    ⟨0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hzero, by
      simp only [Q, tailQuantile_zero]; exact hq.2⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htS hsS htmax hsmin
  obtain ⟨⟨ct, hct, hctR⟩, htq⟩ := htS
  obtain ⟨⟨cs, hcs, hcsR⟩, hqs⟩ := hsS
  have hDt := hDk t
  have hDs := hDk s
  rcases eq_or_lt_of_le (htq.trans hqs) with heq | hlt
  · have hqt : q = Q t := le_antisymm (heq ▸ hqs) htq
    calc P.ironingMajorant q ≤ ct.1 + ct.2 * q := ironingMajorant_le hct hq
      _ = R t := by rw [hqt, hctR]
      _ ≤ D q := by rw [hqt]; exact hDt
  · have hd : 0 < Q s - Q t := sub_pos.mpr hlt
    set σ := (R s - R t) / (Q s - Q t) with hσdef
    have hσ : σ * (Q s - Q t) = R s - R t := by rw [hσdef]; field_simp
    have hmem : (R t - σ * Q t, σ) ∈ P.affineMajorants := by
      by_contra hnot
      simp only [affineMajorants, Set.mem_ofPred_eq, not_forall, not_le] at hnot
      obtain ⟨l0, hl0⟩ := hnot
      let h : Fin (n + 2) → ℝ := fun l ↦ R l - (R t - σ * Q t + σ * Q l)
      obtain ⟨l, -, hlmax⟩ := Finset.exists_max_image univ h ⟨l0, Finset.mem_univ _⟩
      have hl0' : 0 < h l0 := by simp only [h]; linarith
      have hlpos : 0 < h l := hl0'.trans_le (hlmax l0 (Finset.mem_univ _))
      have hlS : Sup l := ⟨(R t - σ * Q t + h l, σ), fun j ↦ by
        have := hlmax j (Finset.mem_univ _)
        simp only [h] at this ⊢
        linarith, by simp only [h]; ring⟩
      rcases le_total (Q l) q with hlq | hlq
      · have hle : Q l ≤ Q t := htmax l ⟨hlS, hlq⟩
        rcases eq_or_lt_of_le hle with he | hlt'
        · have : l = t := P.tailQuantile_strictAnti.injective he
          subst this
          simp only [h] at hlpos
          linarith
        · have hct1 : ct.1 = R t - ct.2 * Q t := by linarith
          have hs' := hct s
          have hl' := hct l
          rw [hct1] at hs' hl'
          have hσle : σ ≤ ct.2 := by
            refine le_of_mul_le_mul_right ?_ hd
            linarith
          have hmul := mul_le_mul_of_nonpos_right hσle (by linarith : Q l - Q t ≤ 0)
          simp only [h] at hlpos
          nlinarith
      · have hle : Q s ≤ Q l := hsmin l ⟨hlS, hlq⟩
        rcases eq_or_lt_of_le hle with he | hlt'
        · have : s = l := P.tailQuantile_strictAnti.injective he
          subst this
          simp only [h] at hlpos
          nlinarith
        · have hcs1 : cs.1 = R s - cs.2 * Q s := by linarith
          have ht' := hcs t
          have hl' := hcs l
          rw [hcs1] at ht' hl'
          have hσle : cs.2 ≤ σ := by
            refine le_of_mul_le_mul_right ?_ hd
            linarith
          have hmul := mul_le_mul_of_nonneg_right hσle (by linarith : 0 ≤ Q l - Q s)
          simp only [h] at hlpos
          nlinarith
    have h3 := concaveOn_mul_sub_le hD (P.tailQuantile_mem_Icc t) (P.tailQuantile_mem_Icc s)
      htq hqs
    have hs1 := mul_le_mul_of_nonneg_left hDt (sub_nonneg.mpr hqs)
    have hs2 := mul_le_mul_of_nonneg_left hDs (sub_nonneg.mpr htq)
    have key : (Q s - Q t) * (R t - σ * Q t + σ * q) ≤ (Q s - Q t) * D q := by
      have e : (Q s - Q t) * (R t - σ * Q t + σ * q) =
          (Q s - q) * R t + (q - Q t) * R s := by
        linear_combination (q - Q t) * hσ
      rw [e]
      linarith
    exact (ironingMajorant_le hmem hq).trans (le_of_mul_le_mul_left key hd)

/-- The infimum of affine majorants is the least concave majorant of the revenue curve. -/
theorem isLeastConcaveMajorant_ironingMajorant :
    IsLeastConcaveMajorant P.revenueCurve P.ironingMajorant :=
  ⟨P.concaveOn_ironingMajorant, fun _ hq ↦ le_ironingMajorant P.isRevenueCurve_revenueCurve hq,
    fun D hD hRD _ hq ↦ P.ironingMajorant_le_of_concaveOn hD (fun j ↦ by
      have := hRD _ (P.tailQuantile_mem_Icc j)
      rwa [P.isRevenueCurve_revenueCurve.apply_tailQuantile] at this) hq⟩

/-- The ironed virtual value of listed value `i`: the slope of the least concave majorant
between the tail quantiles after and at `i`. -/
noncomputable def ironedSlope (i : Fin (n + 1)) : ℝ :=
  (P.ironingMajorant (P.tailQuantile i.castSucc) - P.ironingMajorant (P.tailQuantile i.succ)) /
    (P.tailQuantile i.castSucc - P.tailQuantile i.succ)

/-- **Existence of ironed virtual values.** Every finite prior has them. -/
theorem areIronedVirtualValues_ironedSlope : P.AreIronedVirtualValues P.ironedSlope :=
  ⟨_, _, P.isRevenueCurve_revenueCurve, P.isLeastConcaveMajorant_ironingMajorant, fun _ ↦ rfl⟩

end FiniteValuePrior

/-! ### Least concave majorants of a finite revenue curve -/

namespace IsLeastConcaveMajorant

open FiniteValuePrior

variable {n : ℕ} {P : FiniteValuePrior n}

/-- A least concave majorant of a revenue curve vanishes at quantile `0`. -/
theorem apply_zero {R C : ℝ → ℝ} (hR : P.IsRevenueCurve R)
    (hC : IsLeastConcaveMajorant R C) : C 0 = 0 := by
  obtain ⟨K, hK⟩ := P.exists_affineMajorant_zero
  have hD := concaveOn_affine 0 K
  have h1 := hC.least _ hD (hR.le_of_concaveOn hD hK) 0 ⟨le_rfl, zero_le_one⟩
  have h2 := hC.le_majorant 0 ⟨le_rfl, zero_le_one⟩
  have h3 := hR.apply_tailQuantile (Fin.last (n + 1))
  rw [tailQuantile_last, revenueKnot_last] at h3
  simp only [mul_zero, add_zero] at h1
  linarith

/-- A least concave majorant of a revenue curve equals the lowest value's revenue at
quantile `1`. -/
theorem apply_one {R C : ℝ → ℝ} (hR : P.IsRevenueCurve R)
    (hC : IsLeastConcaveMajorant R C) : C 1 = P.revenueKnot 0 := by
  obtain ⟨K, hK⟩ := P.exists_affineMajorant_one
  have hD := concaveOn_affine (P.revenueKnot 0 + K) (-K)
  have h1 := hC.least _ hD (hR.le_of_concaveOn hD hK) 1 ⟨zero_le_one, le_rfl⟩
  have h2 := hC.le_majorant 1 ⟨zero_le_one, le_rfl⟩
  have h3 := hR.apply_tailQuantile 0
  rw [tailQuantile_zero] at h3
  linarith

/-- A least concave majorant lies above every knot. -/
theorem revenueKnot_le {R C : ℝ → ℝ} (hR : P.IsRevenueCurve R)
    (hC : IsLeastConcaveMajorant R C) (j : Fin (n + 2)) :
    P.revenueKnot j ≤ C (P.tailQuantile j) := by
  rw [← hR.apply_tailQuantile j]
  exact hC.le_majorant _ (P.tailQuantile_mem_Icc j)

/-- Every least concave majorant of a revenue curve is the infimum of affine majorants on
`[0, 1]`. -/
theorem eqOn_ironingMajorant {R C : ℝ → ℝ} (hR : P.IsRevenueCurve R)
    (hC : IsLeastConcaveMajorant R C) : EqOn C P.ironingMajorant (Icc 0 1) := by
  have hRR := hR.eqOn P.isRevenueCurve_revenueCurve
  have hM := P.isLeastConcaveMajorant_ironingMajorant
  intro q hq
  exact le_antisymm
    (hC.least _ hM.concaveOn (fun r hr ↦ (hRR hr).trans_le (hM.le_majorant r hr)) q hq)
    (hM.least _ hC.concaveOn (fun r hr ↦ (hRR hr).symm.trans_le (hC.le_majorant r hr)) q hq)

/-- **Pooling.** If a least concave majorant lies strictly above the revenue curve at an
interior knot, its slopes on the two adjacent segments agree. -/
theorem slope_eq_of_gap {R C : ℝ → ℝ} (hR : P.IsRevenueCurve R)
    (hC : IsLeastConcaveMajorant R C) (i : Fin n)
    (hgap : P.revenueKnot i.succ.castSucc < C (P.tailQuantile i.succ.castSucc)) :
    (C (P.tailQuantile i.castSucc.castSucc) - C (P.tailQuantile i.castSucc.succ)) /
        (P.tailQuantile i.castSucc.castSucc - P.tailQuantile i.castSucc.succ) =
      (C (P.tailQuantile i.succ.castSucc) - C (P.tailQuantile i.succ.succ)) /
        (P.tailQuantile i.succ.castSucc - P.tailQuantile i.succ.succ) := by
  rw [Fin.succ_castSucc]
  set Q := P.tailQuantile
  set x0 := Q i.succ.castSucc
  set xl := Q i.succ.succ
  set xr := Q i.castSucc.castSucc
  have hxl : xl < x0 := P.tailQuantile_strictAnti (Fin.castSucc_lt_succ (i := i.succ))
  have hxr : x0 < xr := P.tailQuantile_strictAnti
    (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_succ (i := i)))
  have m0 := P.tailQuantile_mem_Icc i.succ.castSucc
  set bh := (C xr - C x0) / (xr - x0) with hbhdef
  set bl := (C x0 - C xl) / (x0 - xl) with hbldef
  have hmono : bh ≤ bl := slope_le_of_concaveOn hC.concaveOn (P.tailQuantile_mem_Icc _)
    (P.tailQuantile_mem_Icc _) hxl le_rfl hxr
  refine le_antisymm hmono ?_
  by_contra hlt
  push Not at hlt
  have hbl : bl * (x0 - xl) = C x0 - C xl := by
    rw [hbldef]; field_simp [(sub_pos.mpr hxl).ne']
  have hbh : bh * (xr - x0) = C xr - C x0 := by
    rw [hbhdef]; field_simp [(sub_pos.mpr hxr).ne']
  set β := (bh + bl) / 2 with hβ
  set g := C x0 - P.revenueKnot i.succ.castSucc with hg
  set ε := min g (min ((bl - β) * (x0 - xl)) ((β - bh) * (xr - x0)))
  have hε : 0 < ε := lt_min (sub_pos.mpr hgap)
    (lt_min (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith)))
  have hε1 : ε ≤ g := min_le_left _ _
  have hε2 : ε ≤ (bl - β) * (x0 - xl) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (β - bh) * (xr - x0) := (min_le_right _ _).trans (min_le_right _ _)
  set D : ℝ → ℝ := C ⊓ fun q ↦ (C x0 - ε - β * x0) + β * q with hDdef
  have hD : ConcaveOn ℝ (Icc 0 1) D := hC.concaveOn.inf (concaveOn_affine _ _)
  have hDk : ∀ k, P.revenueKnot k ≤ D (Q k) := by
    intro k
    have hRk := hC.revenueKnot_le hR k
    refine le_inf hRk ?_
    have mk := P.tailQuantile_mem_Icc k
    dsimp only
    rcases lt_trichotomy k.val (i.val + 1) with hk | hk | hk
    · have hqk : xr ≤ Q k := P.tailQuantile_strictAnti.antitone
        (by rw [Fin.le_iff_val_le_val]; simp only [Fin.val_castSucc]; omega)
      have h3 := concaveOn_mul_sub_le hC.concaveOn m0 mk hxr.le hqk
      have e : (xr - x0) * (C x0 + bh * (Q k - x0)) =
          (xr - x0) * C x0 + (C xr - C x0) * (Q k - x0) := by rw [← hbh]; ring
      have s1 : (xr - x0) * C (Q k) ≤ (xr - x0) * (C x0 + bh * (Q k - x0)) := by
        rw [e]; linarith
      have s1' := le_of_mul_le_mul_left s1 (sub_pos.mpr hxr)
      have s2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hqk x0)
        (by linarith : (0 : ℝ) ≤ β - bh)
      nlinarith
    · have hk' : k = i.succ.castSucc :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      subst hk'
      have : g = C x0 - P.revenueKnot i.succ.castSucc := rfl
      linarith
    · have hqk : Q k ≤ xl := P.tailQuantile_strictAnti.antitone
        (by rw [Fin.le_iff_val_le_val]; simp only [Fin.val_succ]; omega)
      have h3 := concaveOn_mul_sub_le hC.concaveOn mk m0 hqk hxl.le
      have e : (x0 - xl) * (C x0 + bl * (Q k - x0)) =
          (x0 - xl) * C x0 + (C x0 - C xl) * (Q k - x0) := by rw [← hbl]; ring
      have s1 : (x0 - xl) * C (Q k) ≤ (x0 - xl) * (C x0 + bl * (Q k - x0)) := by
        rw [e]; linarith
      have s1' := le_of_mul_le_mul_left s1 (sub_pos.mpr hxl)
      have s2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hqk x0)
        (by linarith : (0 : ℝ) ≤ bl - β)
      nlinarith
  have hle := hC.least D hD (hR.le_of_concaveOn hD hDk) x0 m0
  have h2 : D x0 ≤ C x0 - ε - β * x0 + β * x0 := inf_le_right
  linarith

/-- **Summation by parts for ironing.** For any allocation `x` by listed value, the ironed
virtual surplus minus the virtual surplus is the sum over interior knots of the majorant's gap
times the allocation increment. -/
theorem sum_slope_sub_sum_rawSlope {R C : ℝ → ℝ}
    (hR : P.IsRevenueCurve R) (hC : IsLeastConcaveMajorant R C) (x : Fin (n + 1) → ℝ) :
    ∑ i, P.mass i * ((C (P.tailQuantile i.castSucc) - C (P.tailQuantile i.succ)) /
        (P.tailQuantile i.castSucc - P.tailQuantile i.succ)) * x i -
      ∑ i, P.mass i * P.rawSlope i * x i =
      ∑ i : Fin n, (C (P.tailQuantile i.succ.castSucc) - P.revenueKnot i.succ.castSucc) *
        (x i.succ - x i.castSucc) := by
  set A : Fin (n + 2) → ℝ := fun j ↦ C (P.tailQuantile j) - P.revenueKnot j
  have hm : ∀ i, P.mass i * ((C (P.tailQuantile i.castSucc) - C (P.tailQuantile i.succ)) /
      (P.tailQuantile i.castSucc - P.tailQuantile i.succ)) =
      C (P.tailQuantile i.castSucc) - C (P.tailQuantile i.succ) := fun i ↦ by
    rw [P.tailQuantile_sub_tailQuantile_succ]; field_simp [(P.mass_pos i).ne']
  rw [← Finset.sum_sub_distrib]
  have e : ∀ i, P.mass i * ((C (P.tailQuantile i.castSucc) - C (P.tailQuantile i.succ)) /
      (P.tailQuantile i.castSucc - P.tailQuantile i.succ)) * x i -
      P.mass i * P.rawSlope i * x i = -((A i.succ - A i.castSucc) * x i) := fun i ↦ by
    rw [hm i, P.mass_mul_rawSlope]; simp only [A]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ e i, Finset.sum_neg_distrib, sum_fin_sub_mul_eq]
  have hA0 : A 0 = 0 := by simp only [A, tailQuantile_zero, hC.apply_one hR, sub_self]
  have hAl : A (Fin.last _) = 0 := by
    simp only [A, tailQuantile_last, revenueKnot_last, hC.apply_zero hR, sub_self]
  rw [hA0, hAl]
  simp [A]

end IsLeastConcaveMajorant

namespace FiniteValuePrior

variable {n : ℕ} {P : FiniteValuePrior n}

/-! ### Uniqueness, monotonicity, pooling and summation by parts -/

/-- **Uniqueness of ironed virtual values** for a finite prior. -/
theorem AreIronedVirtualValues.unique {bar bar' : Fin (n + 1) → ℝ}
    (h : P.AreIronedVirtualValues bar) (h' : P.AreIronedVirtualValues bar') : bar = bar' := by
  obtain ⟨R, C, hR, hC, hbar⟩ := h
  obtain ⟨R', C', hR', hC', hbar'⟩ := h'
  have e := hC.eqOn_ironingMajorant hR
  have e' := hC'.eqOn_ironingMajorant hR'
  funext i
  rw [hbar i, hbar' i, e (P.tailQuantile_mem_Icc _), e (P.tailQuantile_mem_Icc _),
    e' (P.tailQuantile_mem_Icc _), e' (P.tailQuantile_mem_Icc _)]

/-- The ironed virtual values of a finite prior are exactly its `ironedSlope`. -/
theorem areIronedVirtualValues_iff {bar : Fin (n + 1) → ℝ} :
    P.AreIronedVirtualValues bar ↔ bar = P.ironedSlope :=
  ⟨fun h ↦ h.unique P.areIronedVirtualValues_ironedSlope,
    fun h ↦ h ▸ P.areIronedVirtualValues_ironedSlope⟩

/-- The slopes of a function concave on `[0, 1]` between adjacent tail quantiles are
nondecreasing in the value index. -/
theorem monotone_slope_of_concaveOn (P : FiniteValuePrior n) {C : ℝ → ℝ}
    (hC : ConcaveOn ℝ (Icc 0 1) C) :
    Monotone fun i : Fin (n + 1) ↦ (C (P.tailQuantile i.castSucc) - C (P.tailQuantile i.succ)) /
      (P.tailQuantile i.castSucc - P.tailQuantile i.succ) := by
  intro i i' hii
  rcases eq_or_lt_of_le hii with rfl | hlt
  · exact le_rfl
  · have hle : i.succ ≤ i'.castSucc := by
      rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact hlt
    exact slope_le_of_concaveOn hC (P.tailQuantile_mem_Icc _)
      (P.tailQuantile_mem_Icc _) (P.tailQuantile_strictAnti (Fin.castSucc_lt_succ (i := i')))
      (P.tailQuantile_strictAnti.antitone hle)
      (P.tailQuantile_strictAnti (Fin.castSucc_lt_succ (i := i)))

/-- **Ironed virtual values are nondecreasing** in the listed value. -/
theorem AreIronedVirtualValues.monotone {bar : Fin (n + 1) → ℝ}
    (h : P.AreIronedVirtualValues bar) : Monotone bar := by
  obtain ⟨R, C, hR, hC, hbar⟩ := h
  intro i j hij
  rw [hbar i, hbar j]
  exact P.monotone_slope_of_concaveOn hC.concaveOn hij

/-- **Pooled ironed values.** At an interior knot where the least concave majorant is
strictly above the revenue curve, the ironed values of the two adjacent listed values agree. -/
theorem ironedSlope_eq_of_gap (i : Fin n)
    (hgap : P.revenueKnot i.succ.castSucc < P.ironingMajorant (P.tailQuantile i.succ.castSucc)) :
    P.ironedSlope i.castSucc = P.ironedSlope i.succ :=
  P.isLeastConcaveMajorant_ironingMajorant.slope_eq_of_gap P.isRevenueCurve_revenueCurve i hgap

/-- **Ironing inequality.** For a monotone allocation, the virtual surplus is at most the
ironed virtual surplus. -/
theorem AreIronedVirtualValues.sum_rawSlope_le {bar : Fin (n + 1) → ℝ}
    (h : P.AreIronedVirtualValues bar) {x : Fin (n + 1) → ℝ} (hx : Monotone x) :
    ∑ i, P.mass i * P.rawSlope i * x i ≤ ∑ i, P.mass i * bar i * x i := by
  obtain ⟨R, C, hR, hC, hbar⟩ := h
  have hid := hC.sum_slope_sub_sum_rawSlope hR x
  simp only [← hbar] at hid
  have : 0 ≤ ∑ i : Fin n, (C (P.tailQuantile i.succ.castSucc) - P.revenueKnot i.succ.castSucc) *
      (x i.succ - x i.castSucc) := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (hC.revenueKnot_le hR _))
      (sub_nonneg.mpr (hx (Fin.castSucc_lt_succ (i := i)).le))
  linarith

/-- **Equality under pooling.** If the allocation does not change across any interior knot
where the least concave majorant is strictly above the revenue curve, the virtual surplus
equals the ironed virtual surplus. No monotonicity is needed. -/
theorem AreIronedVirtualValues.sum_rawSlope_eq {bar : Fin (n + 1) → ℝ}
    (h : P.AreIronedVirtualValues bar) {x : Fin (n + 1) → ℝ}
    (hpool : ∀ i : Fin n, P.revenueKnot i.succ.castSucc <
      P.ironingMajorant (P.tailQuantile i.succ.castSucc) → x i.castSucc = x i.succ) :
    ∑ i, P.mass i * P.rawSlope i * x i = ∑ i, P.mass i * bar i * x i := by
  obtain ⟨R, C, hR, hC, hbar⟩ := h
  have hid := hC.sum_slope_sub_sum_rawSlope hR x
  simp only [← hbar] at hid
  have hE := hC.eqOn_ironingMajorant hR
  have : ∑ i : Fin n, (C (P.tailQuantile i.succ.castSucc) - P.revenueKnot i.succ.castSucc) *
      (x i.succ - x i.castSucc) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [hE (P.tailQuantile_mem_Icc _)]
    by_cases hg : P.revenueKnot i.succ.castSucc <
        P.ironingMajorant (P.tailQuantile i.succ.castSucc)
    · rw [hpool i hg, sub_self, mul_zero]
    · have h1 := hC.revenueKnot_le hR i.succ.castSucc
      rw [hE (P.tailQuantile_mem_Icc _)] at h1
      rw [le_antisymm (not_lt.mp hg) h1, sub_self, zero_mul]
  linarith

/-! ### Finite incentive-compatible mechanisms -/

/-- **Finite incentive compatibility** for a single agent whose value is drawn from the prior:
allocation `x` and payment `p` indexed by listed values, and no listed type gains by reporting
another listed type. -/
def IsIncentiveCompatible (P : FiniteValuePrior n) (x p : Fin (n + 1) → ℝ) : Prop :=
  ∀ i j, P.value i * x j - p j ≤ P.value i * x i - p i

/-- Incentive-compatible allocations are nondecreasing in the listed value. -/
theorem IsIncentiveCompatible.monotone {x p : Fin (n + 1) → ℝ}
    (h : P.IsIncentiveCompatible x p) : Monotone x := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have h1 := h i j
    have h2 := h j i
    have hv := P.strictMono_value hlt
    by_contra hc
    push Not at hc
    nlinarith

/-- **Expected payment by summation by parts.** For every allocation and payment rule,
`∑ m p = ∑ m φ x - U₀ - ∑ qᵢ₊₁ (Uᵢ₊₁ - Uᵢ - (vᵢ₊₁ - vᵢ) xᵢ)`, where `U` is the truthful
utility and the last sum runs over adjacent downward incentive constraints. -/
theorem sum_mass_mul_payment_eq (x p : Fin (n + 1) → ℝ) :
    ∑ i, P.mass i * p i = ∑ i, P.mass i * P.rawSlope i * x i - (P.value 0 * x 0 - p 0) -
      ∑ i : Fin n, P.tailQuantile i.succ.castSucc *
        ((P.value i.succ * x i.succ - p i.succ) - (P.value i.castSucc * x i.castSucc -
          p i.castSucc) - (P.value i.succ - P.value i.castSucc) * x i.castSucc) := by
  set U : Fin (n + 1) → ℝ := fun i ↦ P.value i * x i - p i
  have h1 : ∑ i, P.mass i * p i = ∑ i, P.mass i * P.value i * x i - ∑ i, P.mass i * U i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [U]; ring
  have h2 : ∑ i, P.mass i * U i = U 0 + ∑ i : Fin n, P.tailQuantile i.succ.castSucc *
      (U i.succ - U i.castSucc) := by
    have := sum_fin_sub_mul_eq (fun j ↦ -P.tailQuantile j) U
    have e1 : ∑ i, P.mass i * U i = ∑ i : Fin (n + 1), ((fun j ↦ -P.tailQuantile j) i.succ -
        (fun j ↦ -P.tailQuantile j) i.castSucc) * U i :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only
        rw [← P.tailQuantile_sub_tailQuantile_succ i]
        ring
    rw [e1, this]
    simp only [tailQuantile_last, tailQuantile_zero, neg_mul, Finset.sum_neg_distrib]
    ring
  have h3 : ∑ i, P.mass i * P.value i * x i - ∑ i, P.mass i * P.rawSlope i * x i =
      ∑ i : Fin n, P.tailQuantile i.succ.castSucc * ((P.value i.succ - P.value i.castSucc) *
        x i.castSucc) := by
    rw [← Finset.sum_sub_distrib, Fin.sum_univ_castSucc]
    have hlast : P.mass (Fin.last n) * P.value (Fin.last n) * x (Fin.last n) -
        P.mass (Fin.last n) * P.rawSlope (Fin.last n) * x (Fin.last n) = 0 := by
      rw [mul_assoc (P.mass _) (P.rawSlope _), ← mul_assoc, P.mass_mul_rawSlope, Fin.succ_last,
        revenueKnot_last, sub_zero, P.revenueKnot_castSucc]
      have h := P.tailQuantile_sub_tailQuantile_succ (Fin.last n)
      rw [Fin.succ_last, tailQuantile_last, sub_zero] at h
      rw [h]; ring
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc (P.mass _) (P.rawSlope _), ← mul_assoc (P.mass _) (P.rawSlope _),
      P.mass_mul_rawSlope, Fin.succ_castSucc, P.revenueKnot_castSucc, P.revenueKnot_castSucc,
      ← P.tailQuantile_sub_tailQuantile_succ, Fin.succ_castSucc]
    ring
  have h4 : ∑ i : Fin n, P.tailQuantile i.succ.castSucc *
      ((P.value i.succ * x i.succ - p i.succ) - (P.value i.castSucc * x i.castSucc -
        p i.castSucc) - (P.value i.succ - P.value i.castSucc) * x i.castSucc) =
      ∑ i : Fin n, P.tailQuantile i.succ.castSucc * (U i.succ - U i.castSucc) -
        ∑ i : Fin n, P.tailQuantile i.succ.castSucc * ((P.value i.succ - P.value i.castSucc) *
          x i.castSucc) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [U]; ring
  rw [h4]
  have hU0 : U 0 = P.value 0 * x 0 - p 0 := rfl
  linarith

/-- **Finite revenue bound.** An incentive-compatible mechanism earns at most the virtual
surplus minus the lowest type's utility. -/
theorem IsIncentiveCompatible.sum_mass_mul_payment_le {x p : Fin (n + 1) → ℝ}
    (h : P.IsIncentiveCompatible x p) :
    ∑ i, P.mass i * p i ≤ ∑ i, P.mass i * P.rawSlope i * x i - (P.value 0 * x 0 - p 0) := by
  rw [P.sum_mass_mul_payment_eq x p]
  have : 0 ≤ ∑ i : Fin n, P.tailQuantile i.succ.castSucc *
      ((P.value i.succ * x i.succ - p i.succ) - (P.value i.castSucc * x i.castSucc -
        p i.castSucc) - (P.value i.succ - P.value i.castSucc) * x i.castSucc) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (P.tailQuantile_nonneg _) (by
      have := h i.succ i.castSucc
      linarith)
  linarith

/-- **Ironed revenue bound.** An incentive-compatible mechanism earns at most the ironed
virtual surplus minus the lowest type's utility. For the equality case see
`sum_mass_mul_payment_eq_ironed`. -/
theorem IsIncentiveCompatible.sum_mass_mul_payment_le_ironed {x p bar : Fin (n + 1) → ℝ}
    (h : P.IsIncentiveCompatible x p) (hbar : P.AreIronedVirtualValues bar) :
    ∑ i, P.mass i * p i ≤ ∑ i, P.mass i * bar i * x i - (P.value 0 * x 0 - p 0) :=
  h.sum_mass_mul_payment_le.trans
    (by linarith [hbar.sum_rawSlope_le h.monotone])

/-- **Equality in the ironed revenue bound.** If every adjacent downward incentive constraint
binds (`Uᵢ₊₁ = Uᵢ + (vᵢ₊₁ - vᵢ) xᵢ`) and the allocation is constant across every interior knot
where the least concave majorant lies strictly above the revenue curve, the expected payment
equals the ironed virtual surplus minus the lowest type's utility. Incentive compatibility is not
assumed. -/
theorem sum_mass_mul_payment_eq_ironed {x p bar : Fin (n + 1) → ℝ}
    (hbar : P.AreIronedVirtualValues bar)
    (hbind : ∀ i : Fin n, P.value i.succ * x i.succ - p i.succ =
      P.value i.castSucc * x i.castSucc - p i.castSucc +
        (P.value i.succ - P.value i.castSucc) * x i.castSucc)
    (hpool : ∀ i : Fin n, P.revenueKnot i.succ.castSucc <
      P.ironingMajorant (P.tailQuantile i.succ.castSucc) → x i.castSucc = x i.succ) :
    ∑ i, P.mass i * p i = ∑ i, P.mass i * bar i * x i - (P.value 0 * x 0 - p 0) := by
  rw [P.sum_mass_mul_payment_eq x p, ← hbar.sum_rawSlope_eq hpool]
  have : ∑ i : Fin n, P.tailQuantile i.succ.castSucc *
      ((P.value i.succ * x i.succ - p i.succ) - (P.value i.castSucc * x i.castSucc -
        p i.castSucc) - (P.value i.succ - P.value i.castSucc) * x i.castSucc) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hbind i]; ring
  rw [this, sub_zero]

/-- **Single-buyer bound.** An incentive-compatible, individually rational mechanism
(`U₀ ≥ 0`) with allocation probabilities in `[0, 1]` earns at most `∑ m max(bar, 0)`. -/
theorem IsIncentiveCompatible.sum_mass_mul_payment_le_max {x p bar : Fin (n + 1) → ℝ}
    (h : P.IsIncentiveCompatible x p) (hbar : P.AreIronedVirtualValues bar)
    (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ P.value 0 * x 0 - p 0) :
    ∑ i, P.mass i * p i ≤ ∑ i, P.mass i * max (bar i) 0 := by
  refine (h.sum_mass_mul_payment_le_ironed hbar).trans ?_
  have : ∑ i, P.mass i * bar i * x i ≤ ∑ i, P.mass i * max (bar i) 0 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (P.mass_pos i).le
      rcases le_total 0 (bar i) with hb | hb
      · exact (mul_le_of_le_one_right hb (hx i).2).trans (le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hb (hx i).1).trans (le_max_right _ _)
  linarith

end FiniteValuePrior

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
