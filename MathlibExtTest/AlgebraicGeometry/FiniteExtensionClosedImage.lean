/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteExtensionClosedImage
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The field of definition of the image need not be the field presenting the point. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.FinitePointNormLines
open MathlibExt.AlgebraicGeometry.FiniteExtensionClosedImage

noncomputable section

variable (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]

local instance : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of K)))).hom :=
  inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of K))))

private def toBase : ExtensionPoint (K := K) (E := E) (Over.mk (𝟙 (Spec (.of K)))) :=
  Over.homMk (fieldPoint (K := K) (E := E)).hom (Category.comp_id _)

/-- The image of an extension-valued point of `Spec K` has degree one over `K`, even when the
extension itself has higher degree. -/
private theorem degreeToBase : Module.finrank K (closedImage K E _ (toBase K E)).residue = 1 := by
  let y := (toBase K E).left (IsLocalRing.closedPoint E)
  let φ := Spec.preimage ((Spec (.of K)).fromSpecResidueField y ≫ 𝟙 _)
  let : Algebra K ((Spec (.of K)).residueField y) := φ.hom.toAlgebra
  change Module.finrank K ((Spec (.of K)).residueField y) = 1
  have hp : y.asIdeal.IsPrime := y.isPrime
  have hi : IsIso ((Spec (.of K)).fromSpecResidueField y) := by
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    have hm : CommRingCat.ofHom (algebraMap K y.asIdeal.ResidueField) =
        (Ideal.algEquivResidueFieldOfField y.asIdeal).toRingEquiv.toCommRingCatIso.hom := by
      ext a
      simp [Ideal.algEquivResidueFieldOfField_apply]
    rw [hm]
    infer_instance
  have hi' : IsIso φ := by
    let f := (Spec (.of K)).fromSpecResidueField y ≫ 𝟙 _
    change IsIso (Spec.preimage f)
    exact ⟨⟨Spec.preimage (inv f), by rw [← Spec.preimage_comp, IsIso.inv_hom_id, Spec.preimage_id],
      by rw [← Spec.preimage_comp, IsIso.hom_inv_id, Spec.preimage_id]⟩⟩
  let e : K ≃ₐ[K] ((Spec (.of K)).residueField y) :=
    AlgEquiv.ofBijective (Algebra.ofId _ _) ((ConcreteCategory.isIso_iff_bijective φ).mp hi')
  rw [← e.toLinearEquiv.finrank_eq]
  exact Module.finrank_self K

/-- A complex point of the real base has a proper residue subfield. -/
example : Module.finrank ℝ (closedImage ℝ ℂ _ (toBase ℝ ℂ)).residue < Module.finrank ℝ ℂ := by
  rw [degreeToBase, Complex.finrank_real_complex]
  decide

end
