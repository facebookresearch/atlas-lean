/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleLocallyConstant

/-!
# Naturality of the constant sheaf on the small étale site in the coefficients

For a scheme `X`, a ring `R : Type (u + 1)` and `R`-modules `M` and `M'`, a morphism
`f : ULift M ⟶ ULift M'` of coefficients induces

* `AlgebraicGeometry.Scheme.Etale.locallyConstantModuleSheafMap`: the morphism of sheaves of
  locally constant functions given by postcomposition with `f`;

and `AlgebraicGeometry.Scheme.Etale.constantSheafIsoLocallyConstantModule_hom_naturality` says that
the identification of the constant sheaf with the sheaf of locally constant functions
(`AlgebraicGeometry.Scheme.Etale.constantSheafIsoLocallyConstantModule`) is natural in the
coefficients.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Etale

variable (X : Scheme.{u}) {R : Type (u + 1)} [Ring R] {M : Type u} [AddCommGroup M] [Module R M]
  {M' : Type u} [AddCommGroup M'] [Module R M']

/-- The morphism of sheaves of locally constant functions on the small étale site induced by a
morphism `f` of coefficients: postcomposition with `f`. -/
def locallyConstantModuleSheafMap
    (f : ModuleCat.of R (ULift.{u + 1} M) ⟶ ModuleCat.of R (ULift.{u + 1} M')) :
    locallyConstantModuleSheaf X R M ⟶ locallyConstantModuleSheaf X R M' :=
  ⟨{ app U := ModuleCat.ofHom
        { toFun s := ULift.up (s.down.map fun m ↦ (f.hom (ULift.up m)).down)
          map_add' s t := ULift.ext (LocallyConstant.ext fun x ↦
            congr_arg ULift.down (map_add f.hom (ULift.up (s.down x)) (ULift.up (t.down x))))
          map_smul' r s := ULift.ext (LocallyConstant.ext fun x ↦
            congr_arg ULift.down (map_smul f.hom r (ULift.up (s.down x)))) }
     naturality U V g := by
       ext s
       rfl }⟩

-- Through the unit of sheafification, the sheafification of `φ` followed by the inverse of
-- `sheafificationIso` is `φ`.
@[reassoc]
lemma toSheafify_comp_map_comp_sheafificationIso_inv {P : X.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R}
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)} (φ : P ⟶ F.obj) :
    toSheafify X.smallEtaleTopology P ≫
      ((presheafToSheaf X.smallEtaleTopology _).map φ ≫ (sheafificationIso F).inv).hom = φ := by
  rw [ObjectProperty.FullSubcategory.comp_hom, sheafificationIso_inv_hom, isoSheafify_inv]
  rw [← sheafifyMap.eq_def, ← toSheafify_naturality_assoc, toSheafify_sheafifyLift,
    Category.comp_id]

-- The isomorphism `constantSheafIsoLocallyConstantModule` restricts to the canonical map from the
-- constant presheaf, sending a value to its constant function.
@[reassoc]
lemma toSheafify_comp_constantSheafIsoLocallyConstantModule_hom :
    toSheafify X.smallEtaleTopology _ ≫ (constantSheafIsoLocallyConstantModule X R M).hom.hom =
      constToLocallyConstantModule X R M :=
  toSheafify_comp_map_comp_sheafificationIso_inv X (F := locallyConstantModuleSheaf X R M)
    (constToLocallyConstantModule X R M)

/-- The identification of the constant sheaf of `R`-modules with the sheaf of locally constant
functions is natural in the coefficients. -/
theorem constantSheafIsoLocallyConstantModule_hom_naturality
    (f : ModuleCat.of R (ULift.{u + 1} M) ⟶ ModuleCat.of R (ULift.{u + 1} M')) :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)).map f ≫
        (constantSheafIsoLocallyConstantModule X R M').hom =
      (constantSheafIsoLocallyConstantModule X R M).hom ≫ locallyConstantModuleSheafMap X f := by
  ext1
  apply sheafify_hom_ext _ _ _ (locallyConstantModuleSheaf X R M').property
  simp only [ObjectProperty.FullSubcategory.comp_hom, constantSheaf, Functor.comp_map]
  rw [← toSheafify_naturality_assoc, toSheafify_comp_constantSheafIsoLocallyConstantModule_hom,
    toSheafify_comp_constantSheafIsoLocallyConstantModule_hom_assoc]
  ext U s
  rfl

end AlgebraicGeometry.Scheme.Etale
