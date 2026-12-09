/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Determinant

/-!
# Active contraction tensor of smooth muscle

If the fibre basis `b` indexed by `Fin 3` has its first two vectors parallel to the
two collagen families and its third outside their plane, `F = Fe.comp Fa`, `Fa` maps
each basis vector `b i` to `stretch i • b i` with `stretch 0 = stretch 1 = lambdaA`
and `0 < lambdaA`, and `det F = det Fe = 1`, then `Fa` is the sum of the three
rank-one fibre operators through the dual basis, `LinearMap.det Fa = 1`, and
`stretch 2 = lambdaA ^ (-2 : ℤ)`.

This module proves `active_contraction_tensor`: the dual-basis pairing, the rank-one
expansion of `Fa`, `LinearMap.det Fa = 1`, the transverse stretch formula, and the
refined active contraction tensor.

Source: J. Stålhand, A. Klarbring and G. A. Holzapfel,
"A mechanochemical 3D continuum model for smooth muscle contraction under finite strains",
Journal of Theoretical Biology 268 (2011), 120–130,
https://doi.org/10.1016/j.jtbi.2010.10.008. Numbering follows the accepted
manuscript, HAL hal-00642436, Section 2.2, pp. 9–11, decomposition (3)
and equations (4)–(9). Positivity of `lambdaA` is the page's condition.
-/

@[expose] public section

namespace Domains.Biology.Physiology.ActiveContractionTensor

private theorem rank_one_sum (V : Type*) [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 3) ℝ V) (Fa : V →ₗ[ℝ] V) (stretch : Fin 3 → ℝ)
    (h_directions : ∀ i : Fin 3, Fa (b i) = stretch i • b i) :
    Fa = stretch 0 • (b.dualBasis 0).smulRight (b 0) +
      stretch 1 • (b.dualBasis 1).smulRight (b 1) +
      stretch 2 • (b.dualBasis 2).smulRight (b 2) := by
  apply b.ext
  intro j
  rw [h_directions j]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    Module.Basis.dualBasis_apply_self]
  fin_cases j <;> simp

private theorem detFa_eq_one (V : Type*) [AddCommGroup V] [Module ℝ V]
    (F Fe Fa : V →ₗ[ℝ] V)
    (h_decomposition : F = Fe.comp Fa)
    (h_incompressible : LinearMap.det F = 1)
    (h_elastic_incompressible : LinearMap.det Fe = 1) :
    LinearMap.det Fa = 1 := by
  have h := congrArg LinearMap.det h_decomposition
  rw [h_incompressible, LinearMap.det_comp, h_elastic_incompressible, one_mul] at h
  exact h.symm

private theorem toMatrix_diagonal (V : Type*) [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 3) ℝ V) (Fa : V →ₗ[ℝ] V) (stretch : Fin 3 → ℝ)
    (h_directions : ∀ i : Fin 3, Fa (b i) = stretch i • b i) :
    LinearMap.toMatrix b b Fa = Matrix.diagonal stretch := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [LinearMap.toMatrix_apply, h_directions, Module.Basis.repr_self]
  · simp [LinearMap.toMatrix_apply, h_directions, Module.Basis.repr_self, h]

private theorem det_eq_prod (V : Type*) [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 3) ℝ V) (Fa : V →ₗ[ℝ] V) (stretch : Fin 3 → ℝ)
    (h_directions : ∀ i : Fin 3, Fa (b i) = stretch i • b i) :
    LinearMap.det Fa = stretch 0 * stretch 1 * stretch 2 := by
  have hmat := toMatrix_diagonal V b Fa stretch h_directions
  have h := congrArg Matrix.det hmat
  rw [LinearMap.det_toMatrix, Matrix.det_diagonal, Fin.prod_univ_three] at h
  exact h

private theorem third_stretch (stretch : Fin 3 → ℝ) (lambdaA : ℝ)
    (h_stretch₁ : stretch 0 = lambdaA) (h_stretch₂ : stretch 1 = lambdaA)
    (hdet : stretch 0 * stretch 1 * stretch 2 = 1) :
    stretch 2 = lambdaA ^ (-2 : ℤ) := by
  rw [h_stretch₁, h_stretch₂] at hdet
  have h2 : stretch 2 = (lambdaA * lambdaA)⁻¹ :=
    eq_inv_of_mul_eq_one_right hdet
  rw [h2, zpow_neg, zpow_ofNat, pow_two]

/-- In the smooth-muscle model of Stålhand, Klarbring and Holzapfel, let
`F = Fe.comp Fa` be the multiplicative elastic–active decomposition. The reference
fibre basis `b` is indexed by `Fin 3`: indices `0`, `1`, `2` correspond to
Π₁, Π₂, Π₃. Its first two vectors are parallel to the two collagen families,
and its third lies outside their plane. The basis assumption makes explicit the
linear independence needed for the source's dual basis; no orthogonality is assumed.

If `Fa` preserves these fibre directions with stretches `stretch`, with
`stretch 0 = stretch 1 = lambdaA > 0`, then it is the sum of the three rank-one fibre operators.
Incompressibility `det F = det Fe = 1` implies `det Fa = 1` and
`stretch 2 = lambdaA ^ (-2 : ℤ)`, giving the refined active contraction tensor.
Here `b.dualBasis i` is the covector Πⁱ, its evaluation is the source's
Πⁱ · Πⱼ pairing, and `(b.dualBasis i).smulRight (b i)` represents
Πᵢ ⊗ Πⁱ, acting on `x` as `(b.dualBasis i x) • b i`.

Source: J. Stålhand, A. Klarbring and G. A. Holzapfel,
"A mechanochemical 3D continuum model for smooth muscle contraction under finite strains",
Journal of Theoretical Biology 268 (2011), 120–130,
https://doi.org/10.1016/j.jtbi.2010.10.008. Numbering follows the accepted
manuscript, HAL hal-00642436, Section 2.2, pp. 9–11, decomposition (3)
and equations (4)–(9). Positivity of `lambdaA` is the page's condition. -/
public theorem active_contraction_tensor
    (V : Type*) [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 3) ℝ V) (collagen : Fin 2 → V)
    (h_collagen : ∀ i : Fin 2, ∃ t : ℝ, t ≠ 0 ∧ b i.castSucc = t • collagen i)
    (h_transverse : b 2 ∉ Submodule.span ℝ ({b 0, b 1} : Set V))
    (F Fe Fa : V →ₗ[ℝ] V) (stretch : Fin 3 → ℝ) (lambdaA : ℝ)
    (h_decomposition : F = Fe.comp Fa)
    (h_directions : ∀ i : Fin 3, Fa (b i) = stretch i • b i)
    (h_stretch₁ : stretch 0 = lambdaA) (h_stretch₂ : stretch 1 = lambdaA) (h_positive : 0 < lambdaA)
    (h_incompressible : LinearMap.det F = 1)
    (h_elastic_incompressible : LinearMap.det Fe = 1) :
    (∀ i j : Fin 3, b.dualBasis i (b j) = if i = j then 1 else 0) ∧
    Fa = stretch 0 • (b.dualBasis 0).smulRight (b 0) +
      stretch 1 • (b.dualBasis 1).smulRight (b 1) +
      stretch 2 • (b.dualBasis 2).smulRight (b 2) ∧
    LinearMap.det Fa = 1 ∧
    stretch 2 = lambdaA ^ (-2 : ℤ) ∧
    Fa = lambdaA • (b.dualBasis 0).smulRight (b 0) +
      lambdaA • (b.dualBasis 1).smulRight (b 1) +
      (lambdaA ^ (-2 : ℤ)) • (b.dualBasis 2).smulRight (b 2) := by
  have _ := h_collagen
  have _ := h_transverse
  have _ := h_positive
  have hdual : ∀ i j : Fin 3, b.dualBasis i (b j) = if i = j then 1 else 0 :=
    fun i j => by simpa [eq_comm] using b.dualBasis_apply_self i j
  have hFa : Fa = stretch 0 • (b.dualBasis 0).smulRight (b 0) +
      stretch 1 • (b.dualBasis 1).smulRight (b 1) +
      stretch 2 • (b.dualBasis 2).smulRight (b 2) :=
    rank_one_sum V b Fa stretch h_directions
  have hdetFa : LinearMap.det Fa = 1 :=
    detFa_eq_one V F Fe Fa h_decomposition h_incompressible h_elastic_incompressible
  have hdetprod : LinearMap.det Fa = stretch 0 * stretch 1 * stretch 2 :=
    det_eq_prod V b Fa stretch h_directions
  have hstretch2 : stretch 2 = lambdaA ^ (-2 : ℤ) :=
    third_stretch stretch lambdaA h_stretch₁ h_stretch₂ (hdetprod.symm.trans hdetFa)
  have hFa' : Fa = lambdaA • (b.dualBasis 0).smulRight (b 0) +
      lambdaA • (b.dualBasis 1).smulRight (b 1) +
      (lambdaA ^ (-2 : ℤ)) • (b.dualBasis 2).smulRight (b 2) := by
    rw [hFa, h_stretch₁, h_stretch₂, hstretch2]
  exact ⟨hdual, hFa, hdetFa, hstretch2, hFa'⟩

end Domains.Biology.Physiology.ActiveContractionTensor
