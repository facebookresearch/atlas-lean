/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Special unitary transformations and horocyclic waves on the complex disc

The entries of the first row specify a special unitary matrix of signature `(1,1)`:
its second row is the conjugate of the reversed first. We use Mathlib's open unit disc,
unit circle and Poisson kernel. Distances use curvature `−1`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex.UnitDisc

private theorem norm_gap (a b z : ℂ) :
    normSq (conj b * z + conj a) - normSq (a * z + b) =
      (normSq a - normSq b) * (1 - normSq z) := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

private theorem gap_pos (a b : ℂ) (hab : normSq a - normSq b = 1) (z : UnitDisc) :
    normSq (a * z + b) < normSq (conj b * z + conj a) := by
  have h := norm_gap a b z
  rw [hab, one_mul] at h
  linarith [z.normSq_lt_one]

private theorem denom_ne (a b : ℂ) (hab : normSq a - normSq b = 1) (z : UnitDisc) :
    conj b * z + conj a ≠ 0 := by
  intro h
  have hlt := gap_pos a b hab z
  rw [h, normSq_zero] at hlt
  exact (normSq_nonneg _).not_gt hlt

/-- For complex `a,b` with `|a|²−|b|²=1` and a point `z` of the open unit disc, the
special unitary matrix with rows `(a,b)` and `(conj b,conj a)` sends `z` to the disc point
`(a*z+b)/(conj b*z+conj a)`.
Sources: P. Chossat (2020), Eq. (18), doi:10.1186/s13408-020-0079-y. -/
def specialUnitaryMap (a b : ℂ) (hab : normSq a - normSq b = 1) (z : UnitDisc) : UnitDisc :=
  mk ((a * z + b) / (conj b * z + conj a)) <| by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (denom_ne a b hab z))]
    have h := gap_pos a b hab z
    simp only [normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (a * (z : ℂ) + b), norm_nonneg (conj b * (z : ℂ) + conj a)]

/-- The determinant-one matrix with `a=1` and `b=0` fixes every point of the open disc.
Sources: P. Chossat (2020), Eq. (18), doi:10.1186/s13408-020-0079-y. -/
@[simp] theorem specialUnitaryMap_one (z : UnitDisc) :
    specialUnitaryMap 1 0 (by simp) z = z := by
  apply coe_injective
  simp [specialUnitaryMap]

private theorem det_mul (a b c d : ℂ) :
    normSq (a * c + b * conj d) - normSq (a * d + b * conj c) =
      (normSq a - normSq b) * (normSq c - normSq d) := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- If `(a,b)` and `(c,d)` are the first rows of determinant-one special unitary matrices
of signature `(1,1)`, their successive fractional linear maps on any disc point agree with
that of their matrix product, whose first row is `(ac+b conj d,ad+b conj c)`.
Sources: derived from P. Chossat (2020), Eq. (18), doi:10.1186/s13408-020-0079-y. -/
theorem specialUnitaryMap_comp (a b c d : ℂ) (hab : normSq a - normSq b = 1)
    (hcd : normSq c - normSq d = 1) (z : UnitDisc) :
    specialUnitaryMap a b hab (specialUnitaryMap c d hcd z) =
      specialUnitaryMap (a * c + b * conj d) (a * d + b * conj c)
        (by rw [det_mul, hab, hcd, one_mul]) z := by
  let v := conj d * (z : ℂ) + conj c
  let u : ℂ := (c * z + d) / v
  have hv : v ≠ 0 := denom_ne c d hcd z
  have hu : u * v = c * z + d := div_mul_cancel₀ _ hv
  apply coe_injective
  change (a * u + b) / (conj b * u + conj a) = _
  rw [← mul_div_mul_right (a * u + b) (conj b * u + conj a) hv]
  simp only [specialUnitaryMap, coe_mk, map_add, map_mul, conj_conj]
  congr 1
  · rw [add_mul, mul_assoc, hu]
    dsimp only [v]
    ring
  · rw [add_mul, mul_assoc, hu]
    dsimp only [v]
    ring

/-- For two points `z,w` of the open unit disc, their curvature `−1` hyperbolic distance
in complex coordinates is `2 artanh |(z−w)/(1−conj(z)w)|`.
Sources: J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., §4.5, ball model;
P. Chossat (2020), metric preceding Prop. 1, doi:10.1186/s13408-020-0079-y. -/
def poincareDistance (z w : UnitDisc) : ℝ :=
  2 * Real.artanh ‖((z : ℂ) - w) / (1 - conj (z : ℂ) * w)‖

/-- For a disc point `z` and unit boundary point `b`, the Poisson kernel is strictly positive.
Sources: derived from the unit-disc Poisson kernel formula and `‖z‖ < 1 = ‖b‖`.
See L. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 4, §6. -/
theorem poissonKernel_pos (z : UnitDisc) (b : Circle) : 0 < poissonKernel 0 z b := by
  have hb : ‖(b : ℂ)‖ = 1 := Circle.norm_coe b
  have hne : (b : ℂ) ≠ z := fun h ↦ z.norm_ne_one ((congrArg norm h).symm.trans hb)
  rw [poissonKernel_def, sub_zero, sub_zero, hb, one_pow]
  exact div_pos (sub_pos.mpr z.sq_norm_lt_one) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _)

/-- For a complex parameter `ρ` and unit point `b`, the ambient extension of the disc wave is
`exp((iρ+1/2) log(P(z,b)))` at `z : ℂ`. On the open unit disc `P` is strictly positive.
The expression elsewhere uses the totalized real logarithm and is not a hyperbolic wave there.
Sources: P. Chossat (2020), Eq. (23), doi:10.1186/s13408-020-0079-y;
S. Helgason, *Groups and Geometric Analysis* (2000), Ch. III. -/
def horocyclicWave (ρ : ℂ) (b : Circle) (z : ℂ) : ℂ :=
  exp ((I * ρ + 1 / 2) * Real.log (poissonKernel 0 z b))

/-- Every horocyclic plane wave, for any complex parameter and unit boundary point, takes the
value one at the disc origin.
Sources: derived from P. Chossat (2020), Eq. (23), doi:10.1186/s13408-020-0079-y. -/
@[simp] theorem horocyclicWave_zero (ρ : ℂ) (b : Circle) : horocyclicWave ρ b 0 = 1 := by
  simp [horocyclicWave, poissonKernel_def, Circle.norm_coe]

end Complex.UnitDisc
