/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFunctor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePointwise
public import MathlibExt.CategoryTheory.Sites.InternalCommRingEquivalence
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.Algebra.Category.Ring.Limits

/-!
# Internal modules in sheaves of types

For a commutative-ring-valued sheaf `R`, internal modules in sheaves of types over
`CommRingObj.ofSheaf J R` are equivalent to `SheafOfModules` over the underlying ring-valued
sheaf of `R`. The scalar multiplication is the original action, not a product on the module
carrier. The two functors retain sections, additive operations, semilinear restrictions and
linear morphism functions. The unit and counit have identity functions on all sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj CategoryTheory.InternalSheafAlgebra

namespace CategoryTheory.ModuleObj

universe v u w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

private local instance : ReflectsLimitsOfSize.{v, max v u} (forget RingCat.{w}) where
  reflectsLimitsOfShape :=
    { reflectsLimit {F} :=
        { reflects {c} h := by
            have : HasLimit (F ⋙ forget RingCat.{w}) := ⟨⟨_, h⟩⟩
            have : Small.{w} (F ⋙ forget RingCat.{w}).sections :=
              (Types.hasLimit_iff_small_sections _).mp inferInstance
            let : PreservesLimit F (forget RingCat.{w}) :=
              preservesLimit_of_preserves_limit_cone (RingCat.limitConeIsLimit F)
                (Types.Small.limitConeIsLimit _)
            let := reflectsLimit_of_reflectsIsomorphisms F (forget RingCat.{w})
            exact ⟨isLimitOfReflects (forget RingCat.{w}) h⟩ } }

/-- The underlying ring-valued sheaf of a commutative-ring-valued sheaf `R` has presheaf
`R.obj ⋙ forget₂ CommRingCat RingCat`, without changing the section rings or restriction maps. -/
def underlyingRingSheaf (R : Sheaf J CommRingCat.{w}) : Sheaf J RingCat.{w} where
  obj := R.obj ⋙ forget₂ CommRingCat RingCat
  property := by
    apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget RingCat.{w})
    exact (CommRingObj.sheafCarrier J R).property

/-- When forgetting commutativity preserves sheaves on `J`, the underlying ring-valued sheaf
of `R` is the image of `R` under `sheafCompose` for that forgetful functor. -/
theorem underlyingRingSheaf_eq_sheafCompose
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] (R : Sheaf J CommRingCat.{w}) :
    underlyingRingSheaf J R = (sheafCompose J (forget₂ CommRingCat RingCat)).obj R :=
  rfl

variable (R : Sheaf J CommRingCat.{w})

attribute [local instance] CommRingObj.ofSheaf RingObj.ofFunctor

/-- Forget an internal module in sheaves of types along the inclusion into presheaves.
The resulting internal module over the pointwise ring of `underlyingRingSheaf J R` has the
original underlying presheaf, additive operations, scalar arrow and morphisms. -/
def forgetInternalModuleSheaf : ModuleObjCat (CommRingObj.sheafCarrier J R) ⥤
    ModuleObjCat ((underlyingRingSheaf J R).obj ⋙ forget RingCat) :=
  (sheafToPresheaf J (Type w)).mapModuleObj
    { X := CommRingObj.sheafCarrier J R, ringObj := (CommRingObj.ofSheaf J R).toRingObj }

/-- Evaluate an internal module over the internal ring of `R` into a sheaf of modules over
`underlyingRingSheaf J R`. Its sections and restrictions are those of the original carrier;
its addition, zero, negation and scalar action are evaluations of the original arrows, and
its morphisms have the original component functions. -/
def internalToModuleSheaf : ModuleObjCat (CommRingObj.sheafCarrier J R) ⥤
    SheafOfModules.{w} (underlyingRingSheaf J R) :=
  let F := forgetInternalModuleSheaf J R ⋙
    (pointwiseEquivalence (underlyingRingSheaf J R).obj).functor
  { obj M :=
      { val := F.obj M
        isSheaf := by
          apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat.{w})
          refine (Presheaf.isSheaf_of_iso_iff (J := J) ?_).mpr M.X.property
          exact NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl) }
    map f := ⟨F.map f⟩
    map_id M := SheafOfModules.hom_ext (F.map_id M)
    map_comp f g := SheafOfModules.hom_ext (F.map_comp f g) }

/-- The type-valued sheaf obtained from a sheaf of modules by forgetting first the action and
then the abelian group operations. This retains all original restriction functions. -/
abbrev moduleSheafCarrier (M : SheafOfModules.{w} (underlyingRingSheaf J R)) :
    Sheaf J (Type w) :=
  (sheafCompose J (forget AddCommGrpCat.{w})).obj ((SheafOfModules.toSheaf _).obj M)

/-- The original addition, zero, negation and scalar action of `M`, regarded as internal
operations on its type-valued sheaf carrier. -/
@[reducible]
def ofModuleSheaf (M : SheafOfModules.{w} (underlyingRingSheaf J R)) :
    ModuleObj (CommRingObj.sheafCarrier J R) (moduleSheafCarrier J R M) := by
  let P := (underlyingRingSheaf J R).obj ⋙ forget RingCat
  let N := (pointwiseEquivalence (underlyingRingSheaf J R).obj).inverse.obj M.val
  let Q := N.X
  letI : ModuleObj P Q := N.moduleObj
  letI : AddMonObj (moduleSheafCarrier J R M) :=
    { zero := ⟨AddMonObj.zero (X := Q)⟩
      add := ⟨AddMonObj.add (X := Q)⟩
      zero_add := ObjectProperty.hom_ext _ (AddMonObj.zero_add Q)
      add_zero := ObjectProperty.hom_ext _ (AddMonObj.add_zero Q)
      add_assoc := ObjectProperty.hom_ext _ (AddMonObj.add_assoc Q) }
  letI : AddGrpObj (moduleSheafCarrier J R M) :=
    { toAddMonObj := inferInstance
      neg := ⟨AddGrpObj.neg (X := Q)⟩
      left_neg := ObjectProperty.hom_ext _ (AddGrpObj.left_neg Q)
      right_neg := ObjectProperty.hom_ext _ (AddGrpObj.right_neg Q) }
  letI : ModObj (CommRingObj.sheafCarrier J R) (moduleSheafCarrier J R M) :=
    { smul := ⟨ModObj.smul (M := P) (X := Q)⟩
      one_smul := ObjectProperty.hom_ext _ (ModObj.one_smul (M := P) Q)
      mul_smul := ObjectProperty.hom_ext _ (ModObj.mul_smul (M := P) Q) }
  exact
    { toAddGrpObj := inferInstance
      toModObj := inferInstance
      toIsCommAddMonObj := ⟨by
        apply ObjectProperty.hom_ext
        ext U x
        exact add_comm (G := M.val.obj U) x.2 x.1⟩
      smul_add := ObjectProperty.hom_ext _ (ModuleObj.smul_add P Q)
      add_smul := ObjectProperty.hom_ext _ (ModuleObj.add_smul P Q) }

/-- Assemble a sheaf of modules over `underlyingRingSheaf J R` into an internal module over
`CommRingObj.ofSheaf J R`. The carrier is the sheaf of underlying types, the additive
operations and scalar action are the original pointwise operations, and the morphism
functions are the original sectionwise linear maps. -/
def moduleSheafToInternal : SheafOfModules.{w} (underlyingRingSheaf J R) ⥤
    ModuleObjCat (CommRingObj.sheafCarrier J R) where
  obj M := { X := moduleSheafCarrier J R M, moduleObj := ofModuleSheaf J R M }
  map {M N} f := by
    letI : ModuleObj (CommRingObj.sheafCarrier J R) (moduleSheafCarrier J R M) :=
      ofModuleSheaf J R M
    letI : ModuleObj (CommRingObj.sheafCarrier J R) (moduleSheafCarrier J R N) :=
      ofModuleSheaf J R N
    let g := (pointwiseEquivalence (underlyingRingSheaf J R).obj).inverse.map f.val
    let h : moduleSheafCarrier J R M ⟶ moduleSheafCarrier J R N := ⟨g.hom⟩
    let hlin : IsModuleObjHom (CommRingObj.sheafCarrier J R) h :=
      { toIsAddMonHom :=
          { zero_hom := ObjectProperty.hom_ext _ (IsAddMonHom.zero_hom g.hom)
            add_hom := ObjectProperty.hom_ext _ (IsAddMonHom.add_hom g.hom) }
        toIsModHom := ⟨ObjectProperty.hom_ext _ (IsModHom.smul_hom (f := g.hom))⟩ }
    exact { hom := h, isModuleObjHom := hlin }
  map_id M := ModuleObjCat.hom_ext (by apply ObjectProperty.hom_ext; ext U x; rfl)
  map_comp f g := ModuleObjCat.hom_ext (by apply ObjectProperty.hom_ext; ext U x; rfl)

/-- The component of the unit at an internal module; both carrier maps are sectionwise
identities on the original module. -/
def internalModuleSheafUnit (M : ModuleObjCat (CommRingObj.sheafCarrier J R)) :
    M ≅ (internalToModuleSheaf J R ⋙ moduleSheafToInternal J R).obj M :=
  ModuleObjCat.isoOfCarrier
    (ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)))
    (linear :=
      { toIsAddMonHom :=
          { zero_hom := by apply ObjectProperty.hom_ext; ext U x; rfl
            add_hom := by apply ObjectProperty.hom_ext; ext U x; rfl }
        toIsModHom :=
          { smul_hom := by apply ObjectProperty.hom_ext; ext U x; rfl } })

/-- The component of the counit at a sheaf of modules; both maps at each object of the site
are identity functions on the original sections. -/
def internalModuleSheafCounit (M : SheafOfModules.{w} (underlyingRingSheaf J R)) :
    (moduleSheafToInternal J R ⋙ internalToModuleSheaf J R).obj M ≅ M :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    ((pointwiseEquivalence (underlyingRingSheaf J R).obj).counitIso.app M.val)

/-- For a commutative-ring-valued sheaf `R` on `(C, J)`, internal modules over its associated
internal ring are equivalent to `SheafOfModules` over `underlyingRingSheaf J R`. The functor
and inverse use the actual sectionwise actions; both directions of the unit and counit have
identity functions on sections. Neither construction requires sheafification. -/
def moduleSheafEquivalence : ModuleObjCat (CommRingObj.sheafCarrier J R) ≌
    SheafOfModules.{w} (underlyingRingSheaf J R) where
  functor := internalToModuleSheaf J R
  inverse := moduleSheafToInternal J R
  unitIso := NatIso.ofComponents (internalModuleSheafUnit J R)
    (fun _ ↦ ModuleObjCat.hom_ext (by apply ObjectProperty.hom_ext; ext U x; rfl))
  counitIso := NatIso.ofComponents (internalModuleSheafCounit J R)
    (fun _ ↦ by apply SheafOfModules.hom_ext; ext U x; rfl)
  functor_unitIso_comp _ := by apply SheafOfModules.hom_ext; ext U x; rfl

end CategoryTheory.ModuleObj
