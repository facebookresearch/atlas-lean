/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EtaleTorsorPullback
public import MathlibExt.AlgebraicGeometry.SmallEtaleLocallyConstant
import all MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
import all MathlibExt.AlgebraicGeometry.EtaleTorsorPullback

/-!
# Pulling back locally constant étale sheaves along an isomorphism

Let `α : Y ≅ X` be an isomorphism of schemes. The direct image along `α⁻¹`, which is the inverse
image along `α` (`pullbackIsoPushforwardInv`), sends a sheaf `F` on the small étale site of `X` to
the sheaf `U ↦ F(U ×_{Y, α⁻¹} X)` on that of `Y`.

* `pushforwardSectionsEquiv` and `torsorPullbackSectionsEquiv`: the sections over `U` of the direct
  image of `F`, and of the pulled-back torsor `P ×_X Y` (`torsorPullback`), are those of `F` and of
  `P` over the base change `U ×_{Y, α⁻¹} X`, written with Mathlib's
  `MorphismProperty.Over.pullback`; `torsorPullbackSectionsEquiv_act` describes the action.
* `locallyConstantPushforwardIso`: the direct image of the sheaf of locally constant `M`-valued
  functions on `X` is that on `Y`, as the composite of the identification of the constant sheaf
  with the locally constant functions, `α⁻¹ = (α⁻¹)_*` and `α⁻¹ M ≅ M`.
* `pushforwardSectionsEquiv_locallyConstantPushforwardIso_inv`: on sections, its inverse is
  restriction along the projection `U ×_{Y, α⁻¹} X ⟶ U`, and
  `locallyConstantPushforwardIso_hom_app`: the isomorphism itself is restriction along the inverse
  of that projection.

The base change functor of `EtaleCohomologyFunctoriality` is private, and its direct image is not
exposed; this module reaches them with `import all`, and its two `Equiv.refl` bridges give a
public description of the sections. They are to be re-checked when `EtaleCohomologyFunctoriality`
switches to the base change of the open pull requests #12678/#12713.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality

open CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients

variable {Y X : Scheme.{0}} (α : Y ≅ X)

/-- Sections over `U` of the direct image along `α⁻¹` of a sheaf `F` on the small étale site of
`X` are the sections of `F` over the base change `U ×_{Y, α⁻¹} X`. -/
def pushforwardSectionsEquiv (F : Coefficients X) (U : Y.Etaleᵒᵖ) :
    ((pushforward α.inv).obj F).obj.obj U ≃
      F.obj.obj (op ((MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        α.inv).obj U.unop)) :=
  Equiv.refl _

/-- Sections over `U` of the pulled-back torsor `P ×_X Y` (`torsorPullback`) are the sections of
`P` over the base change `U ×_{Y, α⁻¹} X`. -/
def torsorPullbackSectionsEquiv {M : Coefficients X} (T : SheafTorsor M) (U : Y.Etaleᵒᵖ) :
    (torsorPullback α T).P.obj.obj U ≃
      T.P.obj.obj (op ((MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{0}) ⊤
        α.inv).obj U.unop)) :=
  Equiv.refl _

-- The action on the pulled-back torsor is that of `P` over the base change.
theorem torsorPullbackSectionsEquiv_act {M : Coefficients X} (T : SheafTorsor M) (U : Y.Etaleᵒᵖ)
    (p : (torsorPullback α T).P.obj.obj U) (m : ((pushforward α.inv).obj M).obj.obj U) :
    torsorPullbackSectionsEquiv α T U ((torsorPullback α T).act U p m) =
      T.act _ (torsorPullbackSectionsEquiv α T U p) (pushforwardSectionsEquiv α M U m) := by
  rfl

variable (M : Type) [AddCommGroup M]

/-- **The inverse image of a locally constant sheaf along an isomorphism.** For `α : Y ≅ X`, the
direct image along `α⁻¹` of the sheaf of locally constant `M`-valued functions on the small étale
site of `X` is that of `Y`: the composite of the identification of the constant sheaf with the
locally constant functions (`constantSheafIsoLocallyConstantModule`), `α⁻¹ = (α⁻¹)_*`
(`pullbackIsoPushforwardInv`) and `α⁻¹ M ≅ M` (`constantSheafPullbackIso`). -/
def locallyConstantPushforwardIso :
    (pushforward α.inv).obj (Etale.locallyConstantModuleSheaf X Scalar M) ≅
      Etale.locallyConstantModuleSheaf Y Scalar M :=
  (pushforward α.inv).mapIso (Etale.constantSheafIsoLocallyConstantModule X Scalar M).symm ≪≫
    (pullbackIsoPushforwardInv α).symm.app _ ≪≫ (constantSheafPullbackIso α.hom).app _ ≪≫
      Etale.constantSheafIsoLocallyConstantModule Y Scalar M

-- Restriction along the projection `U ×_{Y, α⁻¹} X ⟶ U`, as a map of sheaves.
private def restrictLocallyConstant :
    Etale.locallyConstantModuleSheaf Y Scalar M ⟶
      (pushforward α.inv).obj (Etale.locallyConstantModuleSheaf X Scalar M) where
  hom :=
    { app U := ModuleCat.ofHom
        { toFun s := ULift.up (s.down.comap ⟨pullback.fst U.unop.hom α.inv,
            (pullback.fst U.unop.hom α.inv).continuous⟩)
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      naturality U V g := by
        ext s
        apply ULift.ext
        ext x
        have h : ((baseChange α.inv).op.map g).unop.left ≫ pullback.fst U.unop.hom α.inv =
            pullback.fst V.unop.hom α.inv ≫ g.unop.left := pullback.lift_fst _ _ _
        exact congrArg s.down (congrArg (fun φ => φ x) h).symm }

-- The adjunct, at the base change of the terminal object, of the map `N_Y ⟶ (α⁻¹)_* (N_X)` given
-- by `α⁻¹ N_X ≅ N_Y` and `α⁻¹ = (α⁻¹)_*`: restriction of the constant section along the counit.
-- The computation of `toPushforwardConstantSheaf_eq` in `EtaleTorsorPullback`, for any module.
private lemma homEquiv_constantSheafPullbackIso_inv (N : ModuleCat.{1} Scalar) :
    (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Scalar)
      (IsTerminal.isTerminalObj (baseChange α.hom) _ terminalIsTerminal)).homEquiv _ _
      ((constantSheafPullbackIso α.hom).inv.app N ≫
        (pullbackIsoPushforwardInv α).hom.app
          ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj N)) =
      (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj N)).app (op (⊤_ X.Etale)) ≫
        ((presheafToSheaf X.smallEtaleTopology _).obj ((Functor.const X.Etaleᵒᵖ).obj N)).obj.map
          ((baseChangeAdjunction α).counit.app (⊤_ X.Etale)).op := by
  let a := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{1} Scalar)
    (terminalIsTerminal (C := X.Etale))).comp (pullbackAdjunction α.hom)
  let b := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Scalar)
    (IsTerminal.isTerminalObj (baseChange α.hom) _ terminalIsTerminal)
  let adj' := (baseChangeAdjunction α).sheafPushforwardContinuous
    (E := ModuleCat.{1} Scalar) Y.smallEtaleTopology X.smallEtaleTopology
  let T' := (baseChange α.hom).obj (⊤_ X.Etale)
  have e1 : (constantSheafPullbackIso α.hom).inv.app N = (b.leftAdjointUniq a).hom.app N :=
    Adjunction.leftAdjointUniq_inv_app a b N
  have e2 := Adjunction.unit_leftAdjointUniq_hom_app b a N
  have e3 : (pullbackAdjunction α.hom).unit.app ((constantSheaf X.smallEtaleTopology _).obj N) ≫
      (pushforward α.hom).map ((pullbackIsoPushforwardInv α).hom.app
        ((constantSheaf X.smallEtaleTopology _).obj N)) =
        adj'.unit.app ((constantSheaf X.smallEtaleTopology _).obj N) :=
    Adjunction.unit_leftAdjointUniq_hom_app (pullbackAdjunction α.hom) adj' _
  have e5 : ((sheafSections Y.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op T')).map
      ((pullbackIsoPushforwardInv α).hom.app ((constantSheaf X.smallEtaleTopology _).obj N)) =
      ((sheafSections X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op (⊤_ X.Etale))).map
        ((pushforward α.hom).map ((pullbackIsoPushforwardInv α).hom.app
          ((constantSheaf X.smallEtaleTopology _).obj N))) :=
    rfl
  rw [Adjunction.homEquiv_naturality_right, e1, Adjunction.homEquiv_unit, e2]
  simp only [a, Adjunction.comp_unit_app, constantSheafAdj, constantPresheafAdj_unit_app,
    Category.id_comp, Category.assoc]
  erw [e5, ← Functor.map_comp, e3]
  simp only [evaluation_obj_map, sheafificationAdjunction_unit_app]
  congr 1

-- `toSheafify` followed by the identification with the locally constant functions is the
-- inclusion of the constant presheaf.
private lemma toSheafify_comp_constantSheafIsoLocallyConstantModule (Z : Scheme.{0}) :
    toSheafify Z.smallEtaleTopology
        ((Functor.const Z.Etaleᵒᵖ).obj (ModuleCat.of Scalar (ULift.{1} M))) ≫
      (Etale.constantSheafIsoLocallyConstantModule Z Scalar M).hom.hom =
      Etale.constToLocallyConstantModule Z Scalar M := by
  have h1 :=
    toSheafify_naturality Z.smallEtaleTopology (Etale.constToLocallyConstantModule Z Scalar M)
  have h2 : toSheafify Z.smallEtaleTopology (Etale.locallyConstantModuleSheaf Z Scalar M).obj ≫
      (sheafificationIso (Etale.locallyConstantModuleSheaf Z Scalar M)).inv.hom = 𝟙 _ := by
    rw [← isoSheafify_hom Z.smallEtaleTopology
      (Etale.locallyConstantModuleSheaf Z Scalar M).property]
    exact Iso.hom_inv_id _
  exact ((congrArg (· ≫ (sheafificationIso (Etale.locallyConstantModuleSheaf Z Scalar M)).inv.hom)
    h1.symm).trans (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))

-- The inverse of `locallyConstantPushforwardIso` is restriction along the base change. Both
-- sides, precomposed with the identification of the constant sheaf, have the constant sections as
-- adjunct at the base change of the terminal object.
private theorem locallyConstantPushforwardIso_inv_eq :
    (locallyConstantPushforwardIso α M).inv = restrictLocallyConstant α M := by
  let b := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{1} Scalar)
    (IsTerminal.isTerminalObj (baseChange α.hom) _ terminalIsTerminal)
  let T' := (baseChange α.hom).obj (⊤_ X.Etale)
  let N := ModuleCat.of Scalar (ULift.{1} M)
  have hL : b.homEquiv _ _ ((Etale.constantSheafIsoLocallyConstantModule Y Scalar M).hom ≫
      restrictLocallyConstant α M) =
      (Etale.constToLocallyConstantModule Y Scalar M).app (op T') ≫
        (restrictLocallyConstant α M).hom.app (op T') := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit]
    simp only [b, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app,
      Category.id_comp, evaluation_obj_map, sheafificationAdjunction_unit_app]
    congr 1
    exact NatTrans.congr_app (toSheafify_comp_constantSheafIsoLocallyConstantModule M Y) (op T')
  have hR : b.homEquiv _ _ ((constantSheafPullbackIso α.hom).inv.app N ≫
      (pullbackIsoPushforwardInv α).hom.app
        ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj N) ≫
      (pushforward α.inv).map (Etale.constantSheafIsoLocallyConstantModule X Scalar M).hom) =
      (Etale.constToLocallyConstantModule X Scalar M).app (op (⊤_ X.Etale)) ≫
        (Etale.locallyConstantModuleSheaf X Scalar M).obj.map
          ((baseChangeAdjunction α).counit.app (⊤_ X.Etale)).op := by
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
      homEquiv_constantSheafPullbackIso_inv]
    have hn := (Etale.constantSheafIsoLocallyConstantModule X Scalar M).hom.hom.naturality
      ((baseChangeAdjunction α).counit.app (⊤_ X.Etale)).op
    erw [Category.assoc, hn, ← Category.assoc]
    exact congrArg (· ≫ (Etale.locallyConstantModuleSheaf X Scalar M).obj.map
      ((baseChangeAdjunction α).counit.app (⊤_ X.Etale)).op)
      (NatTrans.congr_app (toSheafify_comp_constantSheafIsoLocallyConstantModule M X)
        (op (⊤_ X.Etale)))
  rw [← cancel_epi (Etale.constantSheafIsoLocallyConstantModule Y Scalar M).hom]
  apply (b.homEquiv _ _).injective
  rw [hL]
  simp only [locallyConstantPushforwardIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Iso.app_inv, Iso.hom_inv_id_assoc, Category.assoc]
  erw [hR]
  ext m
  apply ULift.ext
  ext x
  rfl

/-- **On sections, `locallyConstantPushforwardIso` is restriction along the base change.** Its
inverse sends a locally constant function `s` on `U` to `s ∘ pr₁` on `U ×_{Y, α⁻¹} X`. -/
theorem pushforwardSectionsEquiv_locallyConstantPushforwardIso_inv (U : Y.Etaleᵒᵖ)
    (s : (Etale.locallyConstantModuleSheaf Y Scalar M).obj.obj U) :
    pushforwardSectionsEquiv α _ U (((locallyConstantPushforwardIso α M).inv.hom.app U).hom s) =
      ULift.up (s.down.comap ⟨pullback.fst U.unop.hom α.inv,
        (pullback.fst U.unop.hom α.inv).continuous⟩) := by
  rw [locallyConstantPushforwardIso_inv_eq]
  rfl

/-- On sections, `locallyConstantPushforwardIso` is restriction along the inverse of the
projection `U ×_{Y, α⁻¹} X ⟶ U`. -/
theorem locallyConstantPushforwardIso_hom_app (U : Y.Etaleᵒᵖ)
    (m : ((pushforward α.inv).obj (Etale.locallyConstantModuleSheaf X Scalar M)).obj.obj U) :
    (((locallyConstantPushforwardIso α M).hom.hom.app U).hom m).down =
      (pushforwardSectionsEquiv α _ U m).down.comap
        ⟨inv (pullback.fst U.unop.hom α.inv),
          (inv (pullback.fst U.unop.hom α.inv)).continuous⟩ := by
  have hm := pushforwardSectionsEquiv_locallyConstantPushforwardIso_inv α M U
    (((locallyConstantPushforwardIso α M).hom.hom.app U).hom m)
  have hi := congrArg (fun φ => (φ.hom.app U).hom m)
    (Iso.hom_inv_id (locallyConstantPushforwardIso α M))
  change ((locallyConstantPushforwardIso α M).inv.hom.app U).hom
      (((locallyConstantPushforwardIso α M).hom.hom.app U).hom m) = m at hi
  rw [hi] at hm
  have key : ∀ s : LocallyConstant U.unop.left M,
      s = (s.comap ⟨pullback.fst U.unop.hom α.inv,
        (pullback.fst U.unop.hom α.inv).continuous⟩).comap
        ⟨inv (pullback.fst U.unop.hom α.inv),
          (inv (pullback.fst U.unop.hom α.inv)).continuous⟩ :=
    fun s ↦ LocallyConstant.ext fun x ↦
      congrArg s (congrArg (fun φ => φ x)
        (IsIso.inv_hom_id (pullback.fst U.unop.hom α.inv))).symm
  exact (key _).trans (congrArg (fun t => LocallyConstant.comap _ t)
    (congrArg ULift.down hm).symm)

end MathlibExt.AlgebraicGeometry.EtaleCohomologyFunctoriality
