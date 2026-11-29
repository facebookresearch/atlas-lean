/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.RealIntervalArithmeticData
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Interval arithmetic operations

Addition, subtraction, multiplication, and division (when the denominator interval excludes zero)
are exact pointwise operations on nonempty, closed and bounded real intervals, given by real
endpoints. Addition and subtraction reuse Mathlib's `NonemptyInterval` operations. Multiplication
takes the minimum and maximum of the four corner products, and division multiplies by the interval
of reciprocals.

## References

* T. Hickey, Q. Ju and M. H. van Emden, *Interval arithmetic: from principles to implementation*,
  Journal of the ACM 48(5):1038–1068, 2001. Definitions 3–4 in §2.1, Theorem 2 in §2,
  Theorem 5 in §4, and the bounded addition and subtraction formulas in §4.5.
  https://doi.org/10.1145/502102.502106
-/

public section

open Set
open scoped Interval Pointwise

namespace NonemptyInterval

private noncomputable def mulLower (X Y : NonemptyInterval ℝ) : ℝ :=
  min (min (X.fst * Y.fst) (X.fst * Y.snd)) (min (X.snd * Y.fst) (X.snd * Y.snd))

private noncomputable def mulUpper (X Y : NonemptyInterval ℝ) : ℝ :=
  max (max (X.fst * Y.fst) (X.fst * Y.snd)) (max (X.snd * Y.fst) (X.snd * Y.snd))

private theorem mulLower_le_mulUpper (X Y : NonemptyInterval ℝ) : mulLower X Y ≤ mulUpper X Y :=
  (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))

private theorem mem_corner_bounds {X Y : NonemptyInterval ℝ} {x y : ℝ}
    (hx : x ∈ (X : Set ℝ)) (hy : y ∈ (Y : Set ℝ)) :
    x * y ∈ Icc (mulLower X Y) (mulUpper X Y) := by
  have hxy : x * y ∈ [[X.fst * y, X.snd * y]] := by
    rw [← image_mul_const_uIcc]
    exact mem_image_of_mem _ (Icc_subset_uIcc hx)
  have hy₁ (z : ℝ) : z * y ∈ [[z * Y.fst, z * Y.snd]] := by
    rw [← image_const_mul_uIcc]
    exact mem_image_of_mem _ (Icc_subset_uIcc hy)
  exact ⟨(min_le_min (hy₁ X.fst).1 (hy₁ X.snd).1).trans hxy.1,
    hxy.2.trans (max_le_max (hy₁ X.fst).2 (hy₁ X.snd).2)⟩

private theorem pointwise_mul_eq_Icc (X Y : NonemptyInterval ℝ) :
    (X : Set ℝ) * (Y : Set ℝ) = Icc (mulLower X Y) (mulUpper X Y) := by
  let S := (X : Set ℝ) * (Y : Set ℝ)
  let R := (X : Set ℝ) ×ˢ (Y : Set ℝ)
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  have hf : Continuous f := continuous_fst.mul continuous_snd
  have hR : IsConnected R :=
    (isConnected_Icc X.fst_le_snd).prod (isConnected_Icc Y.fst_le_snd)
  have himage : f '' R = S := (image_prod (· * ·)).trans image2_mul
  have hconn : IsConnected S := himage ▸ hR.image f hf.continuousOn
  let : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hcomp : IsCompact S := by
    rw [← himage, image_eq_range]
    exact isCompact_range (hf.comp continuous_subtype_val)
  have hcorner {x y : ℝ} (hx : x ∈ (X : Set ℝ)) (hy : y ∈ (Y : Set ℝ)) : x * y ∈ S :=
    mul_mem_mul hx hy
  have hx₁ : X.fst ∈ (X : Set ℝ) := left_mem_Icc.mpr X.fst_le_snd
  have hx₂ : X.snd ∈ (X : Set ℝ) := right_mem_Icc.mpr X.fst_le_snd
  have hy₁ : Y.fst ∈ (Y : Set ℝ) := left_mem_Icc.mpr Y.fst_le_snd
  have hy₂ : Y.snd ∈ (Y : Set ℝ) := right_mem_Icc.mpr Y.fst_le_snd
  have hlo : IsLeast S (mulLower X Y) := ⟨
    min_rec' (· ∈ S) (min_rec' (· ∈ S) (hcorner hx₁ hy₁) (hcorner hx₁ hy₂))
      (min_rec' (· ∈ S) (hcorner hx₂ hy₁) (hcorner hx₂ hy₂)),
    fun _ ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ (mem_corner_bounds hx hy).1⟩
  have hhi : IsGreatest S (mulUpper X Y) := ⟨
    max_rec' (· ∈ S) (max_rec' (· ∈ S) (hcorner hx₁ hy₁) (hcorner hx₁ hy₂))
      (max_rec' (· ∈ S) (hcorner hx₂ hy₁) (hcorner hx₂ hy₂)),
    fun _ ⟨x, hx, y, hy, hxy⟩ ↦ hxy ▸ (mem_corner_bounds hx hy).2⟩
  simpa only [hlo.csInf_eq, hhi.csSup_eq] using eq_Icc_of_connected_compact hconn hcomp

private theorem coe_inv_eq_Icc (Y : NonemptyInterval ℝ) (h : 0 ∉ (Y : Set ℝ)) :
    (Y : Set ℝ)⁻¹ = Icc Y.snd⁻¹ Y.fst⁻¹ := by
  rw [← image_inv_eq_inv, coe_def]
  have hc : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Icc Y.fst Y.snd) :=
    continuousOn_id.inv₀ fun _ hy ↦ ne_of_mem_of_not_mem hy h
  refine hc.image_Icc_of_antitoneOn Y.fst_le_snd ?_
  by_cases hpos : 0 < Y.fst
  · exact inv_antitoneOn_Icc_right hpos
  · exact inv_antitoneOn_Icc_left (lt_of_not_ge fun hneg ↦ h ⟨le_of_not_gt hpos, hneg⟩)

private noncomputable def mulInterval (X Y : NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(mulLower X Y, mulUpper X Y), mulLower_le_mulUpper X Y⟩

private noncomputable def invInterval (Y : NonemptyInterval ℝ) (h : 0 ∉ (Y : Set ℝ)) :
    NonemptyInterval ℝ :=
  ⟨(Y.snd⁻¹, Y.fst⁻¹), nonempty_Icc.mp <| by
    rw [← coe_inv_eq_Icc Y h]
    exact Y.coe_nonempty.inv⟩

/-- **Interval arithmetic operations.** For nonempty closed real intervals `X = [a,b]` and
`Y = [c,d]`, return the intervals with carriers equal to the sets of all pairwise sums,
differences, products, and (only with a proof that `0 ∉ Y`) quotients. In particular, each
contains the result of applying the corresponding real operation to any `x ∈ X` and `y ∈ Y`.
The sum is `[a+c,b+d]`; the difference is `[a-d,b-c]`; the product is the interval from the
minimum to the maximum of `ac, ad, bc, bd`; and the quotient is the product of `X` with
`[1/d,1/c]`. See Hickey, Ju and van Emden, *Interval arithmetic: from principles to implementation*,
§2.1 (Definitions 3–4), §2 (Theorem 2), §4 (Theorem 5), and §4.5. -/
noncomputable def realArithmetic (X Y : NonemptyInterval ℝ) : RealArithmeticResult X Y where
  sum := X + Y
  difference := X - Y
  product := mulInterval X Y
  quotient h := mulInterval X (invInterval Y h)
  sum_set := (Icc_add_Icc X.fst_le_snd Y.fst_le_snd).symm
  difference_set := (Icc_sub_Icc X.fst_le_snd Y.fst_le_snd).symm
  product_set := (pointwise_mul_eq_Icc X Y).symm
  quotient_reciprocal h := (pointwise_mul_eq_Icc X (invInterval Y h)).symm
  quotient_set h := by
    rw [div_eq_mul_inv, coe_inv_eq_Icc Y h]
    exact (pointwise_mul_eq_Icc X (invInterval Y h)).symm
  sum_endpoints := rfl
  difference_endpoints := rfl
  product_endpoints := rfl

end NonemptyInterval
