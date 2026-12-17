/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ZeroNaturality

/-!
# Coefficient naturality of left-derived connecting morphisms

For abelian categories with projective resolutions in the source, a
transformation of additive functors commutes with the original connecting
map in every degree. The same projective horseshoe, mapped by the two
functors, gives a native morphism of homology sequences. Its boundary
naturality transports to the existing left-derived comparison maps.
The coefficient transformation is arbitrary and the functors are required
only to be additive. The category and morphism universes are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Mapping the same horseshoe proves coefficient naturality of the actual boundary. -/
@[reassoc]
theorem LDdelta_naturality_coefficient (α : F ⟶ G) (n : ℕ)
    (S : ShortComplex C) (hS : S.ShortExact) :
    (α.leftDerived (n + 1)).app S.X₃ ≫ LDdelta G n S hS =
      LDdelta F n S hS ≫ (α.leftDerived n).app S.X₁ := by
  let P₁ := projectiveResolution S.X₁
  let P₃ := projectiveResolution S.X₃
  let H := LDhorseshoe S hS
  let τ := NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)
  let φ : LDhorseshoeF F S hS ⟶ LDhorseshoeF G S hS :=
    { τ₁ := τ.app P₁.complex
      τ₂ := τ.app H.middle.complex
      τ₃ := τ.app P₃.complex
      comm₁₂ := (τ.naturality H.i).symm
      comm₂₃ := (τ.naturality H.p).symm }
  have hδ := HomologicalComplex.HomologySequence.δ_naturality φ
    (H.mapped_shortExact F) (H.mapped_shortExact G) (n + 1) n
    (ComplexShape.down_mk _ _ rfl)
  rw [LDdelta_eq G n S hS (H.mapped_shortExact G),
    LDdelta_eq F n S hS (H.mapped_shortExact F),
    ProjectiveResolution.leftDerived_app_eq α P₃ (n + 1),
    ProjectiveResolution.leftDerived_app_eq α P₁ n]
  simp only [P₁, P₃, Category.assoc, Iso.inv_hom_id_assoc]
  simpa only [φ, τ, P₁, P₃, HomologicalComplex.homologyFunctor, Category.assoc] using
    congrArg (fun t => (P₃.isoLeftDerivedObj F (n + 1)).hom ≫ t ≫
      (P₁.isoLeftDerivedObj G n).inv) hδ.symm

end CategoryTheory.LeftDerivedDelta
