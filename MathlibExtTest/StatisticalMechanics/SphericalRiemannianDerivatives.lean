/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.StatisticalMechanics.SphericalRiemannianDerivatives
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of spherical Riemannian derivatives

At twice the first coordinate vector in dimension four, a linear function with both radial and
transverse coefficients has a nonzero spherical gradient and Hessian correction. A radial linear
function is stationary with a nonzero correction. An anisotropic quadratic has degree two and a
nonzero projected ambient Hessian; squared radius four and energy four exercise the specialized
homogeneous shifts.

## Main results

The examples apply
[`MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted.spherical_riemannian_derivatives`](https://github.com/facebookresearch/atlas-lean).

The supporting declarations are
`MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives.E`,
`MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives.e`,
`MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives.point`, and
`MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives.gradient_linear`,
`MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives.quadratic`, and
`MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives.gradient_quadratic`.
`MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives.real_degree_energy_shift`
is a corollary at fixed nonzero energy for arbitrary real degree at least one.

Source: A. Auffinger, G. Ben Arous, and J. Černý, *Random Matrices and Complexity of Spin Glasses*,
CPAM 66 (2013), 165–201. In arXiv:1003.1129v2, (3.8)–(3.9) give the conditional Hessian shift
for the pure spherical spin model. https://doi.org/10.1002/cpa.21422

Source: G. Ben Arous, S. Mei, A. Montanari, and M. Nica, *The Landscape of the Spiked Tensor
Model*, CPAM 72 (2019), 2282–2330. In arXiv:1711.05424v2, §4.3, (66)–(67) give the projected
gradient and Hessian of the spiked tensor objective on the unit sphere.
https://doi.org/10.1002/cpa.21861

These passages do not prove the full statement here for arbitrary radius and real homogeneity
degree.
-/

open MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted

namespace MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives

private abbrev E := EuclideanSpace ℝ (Fin 4)
private noncomputable def e (i : Fin 4) : E := EuclideanSpace.single i 1
private noncomputable def point : E := (2 : ℝ) • e 0
private theorem gradient_linear (a : E) : gradient (fun x : E => inner ℝ a x) = fun _ => a := by
  funext x
  have h : HasGradientAt (fun x : E => inner ℝ a x) a x := (innerSL ℝ a).hasFDerivAt
  exact h.gradient

private noncomputable def quadratic (x : E) : ℝ :=
  inner ℝ (e 0) x ^ 2 + 3 * inner ℝ (e 1) x ^ 2
private theorem gradient_quadratic : gradient quadratic =
    fun x : E => (2 * inner ℝ (e 0) x) • e 0 + (6 * inner ℝ (e 1) x) • e 1 := by
  funext x
  have hd := ((innerSL ℝ (e 0)).hasFDerivAt (x := x)).pow 2 |>.add
    (((innerSL ℝ (e 1)).hasFDerivAt (x := x)).pow 2 |>.const_mul 3)
  apply hd.hasGradientAt.gradient.trans
  apply (InnerProductSpace.toDual ℝ E).injective
  ext1 v
  simp [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
    two_smul]; ring

example :
    let T : Submodule ℝ E := (ℝ ∙ point)ᗮ
    let F := fun x : E => inner ℝ (e 0 + e 1) x
    let G := fun x : E => F ((2 / ‖x‖) • x)
    let g := T.orthogonalProjectionOnto (gradient G point)
    e 1 ∈ T ∧ point ∉ T ∧
      T.starProjection (e 0 + e 1) = e 1 ∧
      gradient F point - (1 / 2 : ℝ) • point = e 1 ∧
      (g : E) = e 1 ∧ g ≠ 0 ∧
      T.orthogonalProjectionOnto.comp ((fderiv ℝ (gradient G) point).comp T.subtypeL) =
        -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ T := by
  let T : Submodule ℝ E := (ℝ ∙ point)ᗮ
  let F := fun x : E => inner ℝ (e 0 + e 1) x
  have h := spherical_riemannian_derivatives 4 (by norm_num) 2 (by norm_num) F Set.univ isOpen_univ
    (Set.subset_univ _) (innerSL ℝ (e 0 + e 1)).contDiff.contDiffOn point
    (by simp [point, e, norm_smul])
  have hi : inner ℝ point (gradient F point) = 2 := by
    rw [gradient_linear]
    norm_num [point, e, inner_add_right, real_inner_smul_left,
      EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hmu : inner ℝ point (gradient F point) / 2 ^ 2 = (1 / 2 : ℝ) := by
    rw [hi]
    norm_num
  have hP : T.starProjection (e 0 + e 1) = e 1 := by
    have hp := congrArg (fun M : E →L[ℝ] E => M (e 0 + e 1)) h.2.1
    have hi' : inner ℝ point (e 0 + e 1) = 2 := by
      simpa only [F, gradient_linear] using hi
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hi'] at hp
    norm_num only [point, smul_smul, one_smul, add_sub_cancel_left] at hp
    exact hp
  have hCorrection : gradient F point - (1 / 2 : ℝ) • point = e 1 := by
    have hp := h.2.2.1.2
    rw [hmu] at hp
    exact hp.symm.trans (by simpa only [F, gradient_linear] using hP)
  have hg := h.2.2.1.1
  rw [gradient_linear] at hg
  have hg' := hg.trans hP
  have hH := h.2.2.2.1
  rw [hmu, gradient_linear] at hH
  have hzero : fderiv ℝ (fun _ : E => e 0 + e 1) point = 0 :=
    (hasFDerivAt_const (e 0 + e 1) point).fderiv
  simp only [hzero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    zero_sub] at hH
  refine ⟨(h.1 (e 1)).mpr ?_, ?_, hP, hCorrection, ?_, ?_, ?_⟩
  · norm_num [point, e, real_inner_smul_right, EuclideanSpace.inner_single_left,
      PiLp.single_apply]
  · intro ht
    have ht' := (h.1 point).mp ht
    norm_num [point, e, real_inner_smul_left, real_inner_smul_right,
      EuclideanSpace.inner_single_left, PiLp.single_apply] at ht'
  · exact hg'
  · intro hz
    have hz' : (T.orthogonalProjectionOnto
        (gradient (fun x : E => F ((2 / ‖x‖) • x)) point) : E) = 0 :=
      congrArg Subtype.val hz
    rw [hg'] at hz'
    have hc := congrArg (fun x : E => x 1) hz'
    norm_num [e, PiLp.single_apply] at hc
  · exact hH.trans (neg_smul (1 / 2 : ℝ) (ContinuousLinearMap.id ℝ T)).symm

example :
    let T : Submodule ℝ E := (ℝ ∙ point)ᗮ
    let F := fun x : E => inner ℝ (e 0) x
    let G := fun x : E => F ((2 / ‖x‖) • x)
    T.orthogonalProjectionOnto (gradient G point) = 0 ∧
      gradient F point = (1 / 2 : ℝ) • point ∧
      (∃ c : ℝ, gradient F point = c • point) ∧
      T.orthogonalProjectionOnto.comp ((fderiv ℝ (gradient G) point).comp T.subtypeL) =
        -(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ T := by
  let F := fun x : E => inner ℝ (e 0) x
  have h := spherical_riemannian_derivatives 4 (by norm_num) 2 (by norm_num) F Set.univ isOpen_univ
    (Set.subset_univ _) (innerSL ℝ (e 0)).contDiff.contDiffOn point
    (by simp [point, e, norm_smul])
  have hi : inner ℝ point (gradient F point) = 2 := by
    rw [gradient_linear]
    norm_num [point, e, real_inner_smul_left, EuclideanSpace.inner_single_left,
      PiLp.single_apply]
  have hrad : gradient F point = (1 / 2 : ℝ) • point := by
    simp [F, gradient_linear, point, smul_smul]
  have hmu : inner ℝ point (gradient F point) / 2 ^ 2 = (1 / 2 : ℝ) := by
    rw [hi]
    norm_num
  have hz := h.2.2.2.2.2.1.mpr (by rw [hmu]; exact hrad)
  have hH := h.2.2.2.1
  rw [hmu, gradient_linear] at hH
  have hzero : fderiv ℝ (fun _ : E => e 0) point = 0 :=
    (hasFDerivAt_const (e 0) point).fderiv
  simp only [hzero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    zero_sub] at hH
  exact ⟨hz, hrad, h.2.2.2.2.1.mp hz,
    hH.trans (neg_smul (1 / 2 : ℝ) (ContinuousLinearMap.id ℝ (ℝ ∙ point)ᗮ)).symm⟩

example :
    let T : Submodule ℝ E := (ℝ ∙ point)ᗮ
    let Q := T.orthogonalProjectionOnto
    let P := T.starProjection
    let G := fun x : E => quadratic ((2 / ‖x‖) • x)
    let A := (Q.comp ((fderiv ℝ (gradient quadratic) point).comp P)).comp T.subtypeL
    let H𝕊 := Q.comp ((fderiv ℝ (gradient G) point).comp T.subtypeL)
    inner ℝ point (gradient quadratic point) = 8 ∧
      H𝕊 = A - (2 : ℝ) • ContinuousLinearMap.id ℝ T ∧
      ∀ v : T, (v : E) = e 1 → (A v : E) = (6 : ℝ) • e 1 ∧
        (H𝕊 v : E) = (4 : ℝ) • e 1 := by
  let T : Submodule ℝ E := (ℝ ∙ point)ᗮ
  let Q := T.orthogonalProjectionOnto
  let P := T.starProjection
  let G := fun x : E => quadratic ((2 / ‖x‖) • x)
  let A := (Q.comp ((fderiv ℝ (gradient quadratic) point).comp P)).comp T.subtypeL
  let H𝕊 := Q.comp ((fderiv ℝ (gradient G) point).comp T.subtypeL)
  have hf : ContDiff ℝ 2 quadratic :=
    ((innerSL ℝ (e 0)).contDiff.pow 2).add (contDiff_const.mul ((innerSL ℝ (e 1)).contDiff.pow 2))
  have h := spherical_riemannian_derivatives 4 (by norm_num) 2 (by norm_num)
    quadratic Set.univ isOpen_univ (Set.subset_univ _) hf.contDiffOn point
    (by simp [point, e, norm_smul])
  have hh := h.2.2.2.2.2.2 2 (by norm_num) (by
    intro t _ht x
    simp only [quadratic, real_inner_smul_right, Real.rpow_two]
    ring)
  have hvalue : quadratic point = 4 := by
    norm_num [quadratic, point, e, real_inner_smul_right, EuclideanSpace.inner_single_left,
      PiLp.single_apply]
  have heuler : inner ℝ point (gradient quadratic point) = 8 := by
    calc inner ℝ point (gradient quadratic point) = 2 * quadratic point := hh.1
      _ = 8 := by rw [hvalue]; norm_num
  have hshift : H𝕊 = A - (2 : ℝ) • ContinuousLinearMap.id ℝ T := by
    simpa only [mul_one] using (hh.2.2 (by norm_num)).2 1 (by simpa using hvalue)
  have hradius := (hh.2.2 (by norm_num)).1
  have hgeneral := hh.2.1
  have hcheck : H𝕊 = A - (2 : ℝ) • ContinuousLinearMap.id ℝ T := by
    norm_num [hvalue] at hgeneral hradius
    exact hgeneral.trans (hradius.symm.trans hshift)
  refine ⟨heuler, hcheck, ?_⟩
  intro v hv
  have hP : P (v : E) = (v : E) := T.starProjection_mem_subspace_eq_self v
  have hQ : Q (v : E) = v := T.orthogonalProjectionOnto_mem_subspace_eq_self v
  have hd := ((innerSL ℝ (e 0)).hasFDerivAt (x := point)).const_mul 2 |>.smul_const (e 0)
    |>.add (((innerSL ℝ (e 1)).hasFDerivAt (x := point)).const_mul 6 |>.smul_const (e 1))
  change HasFDerivAt (fun x : E =>
      (2 * inner ℝ (e 0) x) • e 0 + (6 * inner ℝ (e 1) x) • e 1)
    ((2 • innerSL ℝ (e 0)).smulRight (e 0) +
      (6 • innerSL ℝ (e 1)).smulRight (e 1)) point at hd
  have hA : (A v : E) = (6 : ℝ) • e 1 := by
    simp only [A, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.subtype_apply, hP]
    rw [gradient_quadratic, hd.fderiv]
    have hi0 : inner ℝ (e 0) (v : E) = 0 := by
      rw [hv]
      norm_num [e, EuclideanSpace.inner_single_left, PiLp.single_apply]
    have hi1 : inner ℝ (e 1) (v : E) = 1 := by
      rw [hv]
      norm_num [e, EuclideanSpace.inner_single_left, PiLp.single_apply]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, hi0, hi1, mul_zero, mul_one, zero_smul, zero_add]
    rw [← hv, map_smul, hQ]
    rfl
  refine ⟨hA, ?_⟩
  change (H𝕊 v : E) = (4 : ℝ) • e 1
  rw [hshift]
  change (A v : E) - (2 : ℝ) • (v : E) = (4 : ℝ) • e 1
  rw [hA, hv, ← sub_smul]
  norm_num

/-- `MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives.real_degree_energy_shift`
specializes the real-degree Hessian shift to dimension four, radius two, and energy four. -/
private theorem real_degree_energy_shift (F : E → ℝ) (hF : ContDiff ℝ 2 F) (p : ℝ) (hp : 1 ≤ p)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x : E, F (t • x) = t ^ p * F x)
    (hvalue : F point = 4) :
    let T : Submodule ℝ E := (ℝ ∙ point)ᗮ
    let Q := T.orthogonalProjectionOnto
    let G := fun x : E => F ((2 / ‖x‖) • x)
    Q.comp ((fderiv ℝ (gradient G) point).comp T.subtypeL) =
      (Q.comp ((fderiv ℝ (gradient F) point).comp T.starProjection)).comp T.subtypeL -
        p • ContinuousLinearMap.id ℝ T := by
  have h := spherical_riemannian_derivatives 4 (by norm_num) 2 (by norm_num)
    F Set.univ isOpen_univ (Set.subset_univ _) hF.contDiffOn point
    (by simp [point, e, norm_smul])
  simpa only [mul_one] using (h.2.2.2.2.2.2 p hp hhom).2.2 (by norm_num)
    |>.2 1 (by simpa using hvalue)

end MathlibExtTest.StatisticalMechanics.SphericalRiemannianDerivatives
