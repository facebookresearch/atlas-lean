/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualValuation
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! # Ironed virtual valuations

For a density on `[0, h]`, continuous ironing raises the virtual-value tail integrals and
preserves the total integral. The ironed value is nondecreasing in value and locally
constant where the tail-integral bound is strict. For a finite support, the revenue curve
interpolates the revenue from posting each possible price and the zero-quantile point.
The ironed values are the slopes of its least concave majorant between adjacent tail
quantiles. These definitions do not assert existence or optimality of an auction.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §6,
  (6.1)–(6.5), with zero revision effects. Myerson uses a lower quantile and a convex
  minorant; reversing the quantile and negating the cumulative integral gives the tail
  formulation.
* W. Ma and B. Sivan, "Separation between second price auctions with personalized reserves
  and the revenue optimal auction", arXiv:1906.11657v1 (2019), Example 2.1 and proof of
  Lemma 2.2, for the slopes between consecutive revenue points for a discrete prior.
-/

namespace MathlibExt.GameTheory.MechanismDesign.SingleParameter

open Set MeasureTheory

/-- The integral of `g` weighted by the density `f`, over the tail from `v` to `h`. -/
noncomputable def virtualTail (f g : ℝ → ℝ) (v h : ℝ) : ℝ := ∫ t in v..h, g t * f t

/-- An ironed virtual value for a normalized positive density `f` on a nondegenerate interval
`[0, h]` is nondecreasing there. Its density-weighted tail integral dominates the ordinary
virtual-value integral, with equality at `0`. On the strict-gap set it is locally constant
relative to `[0, h]`. -/
structure IsIronedVirtualValue (f : ℝ → ℝ) (h : ℝ) (hf : ∫ t in 0..h, f t = 1)
    (bar : ℝ → ℝ) : Prop where
  /-- The support is nondegenerate. -/
  support_pos : 0 < h
  /-- The density is positive throughout the support. -/
  density_pos : ∀ t ∈ Icc 0 h, 0 < f t
  /-- The ironed value is nondecreasing throughout the support. -/
  monotoneOn : MonotoneOn bar (Icc 0 h)
  /-- Every weighted tail integral weakly increases under ironing. -/
  tail_le : ∀ v ∈ Icc 0 h, virtualTail f (virtualValue f 0 h hf) v h ≤ virtualTail f bar v h
  /-- Ironing preserves the total weighted integral. -/
  total_eq : virtualTail f bar 0 h = virtualTail f (virtualValue f 0 h hf) 0 h
  /-- A strict tail gap forces local constancy relative to the support. -/
  locally_constant :
    ∀ v ∈ Icc 0 h, virtualTail f (virtualValue f 0 h hf) v h < virtualTail f bar v h →
      ∃ ε > 0, ∀ t ∈ Icc 0 h, |t - v| < ε → bar t = bar v

/-- For `0 ≤ h` and a positive density on `[0, h]`, the ordinary virtual value
weighted by the density is interval integrable on `[0, h]`. -/
theorem intervalIntegrable_virtualValue_mul {f : ℝ → ℝ} {h : ℝ} {hf : ∫ t in 0..h, f t = 1}
    (hh : 0 ≤ h) (hpos : ∀ t ∈ Icc 0 h, 0 < f t) :
    IntervalIntegrable (fun t ↦ virtualValue f 0 h hf t * f t) volume 0 h := by
  have hf' : IntervalIntegrable f volume 0 h :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hf]; exact one_ne_zero)
  have hi : IntegrableOn f (uIcc 0 h) := by
    rw [uIcc_of_le hh, ← intervalIntegrable_iff_integrableOn_Icc_of_le hh]
    exact hf'
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  have hg : IntervalIntegrable (fun t : ℝ ↦ f t * t) volume 0 h :=
    hf'.mul_continuousOn continuous_id.continuousOn
  have hp : IntervalIntegrable (fun t : ℝ ↦ 1 - ∫ s in 0..t, f s) volume 0 h :=
    (continuousOn_const.sub hc).intervalIntegrable
  refine (hg.sub hp).congr_uIoo ?_
  rw [uIoo_of_le hh]
  intro t ht
  change f t * t - (1 - ∫ s in 0..t, f s) = virtualValue f 0 h hf t * f t
  rw [virtualValue_mul_density hf (hpos t (Ioo_subset_Icc_self ht)).ne', mul_comm (f t)]

namespace IsIronedVirtualValue

variable {f bar : ℝ → ℝ} {h : ℝ} {hf : ∫ t in 0..h, f t = 1}

/-- Normalization implies that the density is interval integrable. -/
theorem intervalIntegrable_density (_ : IsIronedVirtualValue f h hf bar) :
    IntervalIntegrable f volume 0 h :=
  intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [hf]; exact one_ne_zero)

/-- The ironed virtual value weighted by the density is interval integrable. -/
theorem intervalIntegrable_mul_density (H : IsIronedVirtualValue f h hf bar) :
    IntervalIntegrable (fun t ↦ bar t * f t) volume 0 h := by
  have hh := H.support_pos.le
  have hm : IntervalIntegrable bar volume 0 h := by
    apply MonotoneOn.intervalIntegrable
    simpa only [uIcc_of_le hh] using H.monotoneOn
  have hb := (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp hm
  have hd := (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mp H.intervalIntegrable_density
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hh).mpr
    (hd.bdd_mul hb.aestronglyMeasurable (c := max |bar 0| |bar h|) ?_)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := h))]
    with t ht
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le (bar 0)).trans (H.monotoneOn ⟨le_rfl, hh⟩ ht ht.1)),
    (H.monotoneOn ht ⟨hh, le_rfl⟩ ht.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩

end IsIronedVirtualValue

/-- A distribution supported on `n + 1` distinct values, in strictly increasing order.
Each listed value has positive probability and the probabilities sum to one. -/
structure FiniteValuePrior (n : ℕ) where
  /-- The listed values. -/
  value : Fin (n + 1) → ℝ
  /-- Values are strictly increasing in the index. -/
  strictMono_value : StrictMono value
  /-- The probability of each listed value. -/
  mass : Fin (n + 1) → ℝ
  /-- Every listed value is in the support. -/
  mass_pos : ∀ i, 0 < mass i
  /-- The masses sum to one. -/
  sum_mass : ∑ i, mass i = 1

namespace FiniteValuePrior

variable {n : ℕ} (P : FiniteValuePrior n)

/-- The probability of being at or above the value at index `j`, with a final zero
quantile after the highest listed value. -/
noncomputable def tailQuantile (j : Fin (n + 2)) : ℝ :=
  ∑ i : Fin (n + 1) with j.val ≤ i.val, P.mass i

@[simp] theorem tailQuantile_zero : P.tailQuantile 0 = 1 := by
  simpa [tailQuantile] using P.sum_mass

@[simp] theorem tailQuantile_last : P.tailQuantile (Fin.last (n + 1)) = 0 := by
  unfold tailQuantile
  apply Finset.sum_eq_zero
  intro i hi
  exact (Nat.not_le_of_lt i.isLt (Finset.mem_filter.mp hi).2).elim

/-- Adjacent tail quantiles differ by the probability of the intervening value. -/
theorem tailQuantile_sub_tailQuantile_succ (i : Fin (n + 1)) :
    P.tailQuantile i.castSucc - P.tailQuantile i.succ = P.mass i := by
  classical
  apply sub_eq_iff_eq_add.mpr
  unfold tailQuantile
  rw [← Finset.sum_insert (a := i) (by simp [Fin.val_succ])]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.val_castSucc,
    Fin.val_succ]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr h
  · rintro (rfl | h)
    · exact le_rfl
    · exact Nat.le_trans (Nat.le_succ _) h

/-- Posting a listed value as the price yields that value times its tail probability.
The auxiliary endpoint at quantile zero has revenue zero. -/
noncomputable def revenueKnot (j : Fin (n + 2)) : ℝ :=
  if hj : j.val < n + 1 then P.value ⟨j.val, hj⟩ * P.tailQuantile j else 0

/-- The revenue curve of a finite prior is affine between adjacent knots and passes through
all of them, including the terminal point `(0, 0)`. Values outside `[0, 1]` are immaterial. -/
def IsRevenueCurve (R : ℝ → ℝ) : Prop :=
  ∀ i : Fin (n + 1), ∀ t ∈ Icc (0 : ℝ) 1,
    R ((1 - t) * P.tailQuantile i.succ + t * P.tailQuantile i.castSucc) =
      (1 - t) * P.revenueKnot i.succ + t * P.revenueKnot i.castSucc

end FiniteValuePrior

/-- The least concave majorant of `R` on `[0, 1]` is a concave upper bound that is
pointwise below every concave upper bound on that interval. -/
structure IsLeastConcaveMajorant (R C : ℝ → ℝ) : Prop where
  /-- The majorant is concave on the quantile interval. -/
  concaveOn : ConcaveOn ℝ (Icc 0 1) C
  /-- The majorant lies above the revenue curve. -/
  le_majorant : ∀ q ∈ Icc 0 1, R q ≤ C q
  /-- Every concave majorant lies above this one. -/
  least : ∀ D : ℝ → ℝ, ConcaveOn ℝ (Icc 0 1) D → (∀ q ∈ Icc 0 1, R q ≤ D q) →
    ∀ q ∈ Icc 0 1, C q ≤ D q

/-- A concave curve is its own least concave majorant. -/
theorem IsLeastConcaveMajorant.self {R : ℝ → ℝ} (hR : ConcaveOn ℝ (Icc 0 1) R) :
    IsLeastConcaveMajorant R R := ⟨hR, fun _ _ ↦ le_rfl, fun _ _ h ↦ h⟩

/-- A sequence of ironed virtual values for a finite prior consists of the successive slopes
of the least concave majorant of its revenue curve, from each next tail quantile to the
current one. Each denominator is the positive probability of the corresponding value. -/
def FiniteValuePrior.AreIronedVirtualValues {n : ℕ} (P : FiniteValuePrior n)
    (bar : Fin (n + 1) → ℝ) : Prop :=
  ∃ R C : ℝ → ℝ, P.IsRevenueCurve R ∧ IsLeastConcaveMajorant R C ∧
    ∀ i, bar i = (C (P.tailQuantile i.castSucc) - C (P.tailQuantile i.succ)) /
      (P.tailQuantile i.castSucc - P.tailQuantile i.succ)

end MathlibExt.GameTheory.MechanismDesign.SingleParameter
