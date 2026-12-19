/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OnePoint.PinchedSuspension.Cylinder
public import MathlibExt.Topology.Sphere.ContinuousLinearEquiv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic

/-!
# Angular and radial coordinates on the planar open annulus
-/

public noncomputable section
open Set Metric
namespace PinchedSuspension

def annulus : Set (ℝ × ℝ) := {p | p.1^2 + p.2^2 ∈ Ioo (1 : ℝ) 2}

private def plane : annulus ≃ₜ {z : ℂ // ‖z‖^2 ∈ Ioo (1 : ℝ) 2} :=
  Complex.equivRealProdCLM.symm.toHomeomorph.subtype fun p => by
    change p.1^2 + p.2^2 ∈ Ioo (1 : ℝ) 2 ↔ ‖(⟨p.1,p.2⟩ : ℂ)‖^2 ∈ _
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private def nonzeroPoint (v : {z : ℂ // ‖z‖^2 ∈ Ioo (1 : ℝ) 2}) : ({0}ᶜ : Set ℂ) :=
  ⟨v.val, fun h => by have e : v.val = 0 := h; have hh := v.property.1; norm_num [e] at hh⟩

private def radial : {z : ℂ // ‖z‖^2 ∈ Ioo (1 : ℝ) 2} ≃ₜ
    sphere (0 : ℂ) 1 × Ioo (0 : ℝ) 1 where
  toFun z := ((homeomorphUnitSphereProd ℂ (nonzeroPoint z)).1,
    ⟨‖z.val‖^2 - 1, by obtain ⟨h,k⟩ := z.property; constructor <;> linarith⟩)
  invFun z := ⟨Real.sqrt (1 + z.2.val) • z.1.val, by
    have ht := z.2.property; have hp : 0 ≤ 1 + z.2.val := by linarith [ht.1]
    rw [norm_smul, mem_sphere_zero_iff_norm.mp z.1.property, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]; constructor <;> linarith [ht.1,ht.2]⟩
  left_inv z := by
    apply Subtype.ext
    change Real.sqrt (1 + (‖z.val‖^2-1)) • ((homeomorphUnitSphereProd ℂ (nonzeroPoint z)).1 : ℂ) = _
    rw [show 1 + (‖z.val‖^2-1) = ‖z.val‖^2 by ring, Real.sqrt_sq (norm_nonneg _)]
    rw [homeomorphUnitSphereProd_apply_fst_coe]; change ‖z.val‖ • (‖z.val‖⁻¹ • z.val) = z.val
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (nonzeroPoint z).property) _
  right_inv z := by
    have hpos : 0 < 1 + z.2.val := by linarith [z.2.property.1]
    let rho : Ioi (0 : ℝ) := ⟨Real.sqrt (1+z.2.val), Real.sqrt_pos.mpr hpos⟩
    apply Prod.ext
    · have eq := congrArg (fun p : sphere (0 : ℂ) 1 × Ioi (0 : ℝ) => p.1)
        ((homeomorphUnitSphereProd ℂ).apply_symm_apply (z.1,rho))
      exact eq
    · apply Subtype.ext; change ‖Real.sqrt (1+z.2.val) • z.1.val‖^2 - 1 = z.2.val
      rw [norm_smul, mem_sphere_zero_iff_norm.mp z.1.property, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]; ring
  continuous_toFun := by unfold nonzeroPoint; fun_prop
  continuous_invFun := by fun_prop

/-- **Squared radius minus one parametrizes the radial interval of the planar annulus.**
For $1<x^2+y^2<2$, angular direction and the height $t=x^2+y^2-1$ give a homeomorphism
to the product of the unit circle and $(0,1)$. The inverse has radius $\sqrt{1+t}$.

Source: Derived here for the annulus compactification posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.5x(1), printed p. 102. -/
def polar : annulus ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Ioo (0 : ℝ) 1 :=
  (plane.trans radial).trans <| Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
    |>.unitSphereHomeomorph.prodCongr (Homeomorph.refl _)

lemma polar_height (v : annulus) : (polar v).2.val = v.val.1^2 + v.val.2^2 - 1 := by
  change ‖(⟨v.val.1,v.val.2⟩ : ℂ)‖^2 - 1 = _
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

end PinchedSuspension
