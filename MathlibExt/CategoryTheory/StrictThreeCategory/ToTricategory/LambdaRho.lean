/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.StrictThreeCategory.ToTricategory.Data

/-!
# Equality-induced `λ`/`ρ` unitor comparisons for the strict wrapper (X4 LambdaRho)

For a strict 3-category `C`, this layer installs the left- and
right-unitor-composition components on `StrictThreeCategory.AsTricategory C`:

* left comparison between `lUnitSrc` and `lUnitTgt`, equality-induced from
  strict 1-cell units/associativity via explicit `castTwo` fusion;
* right comparison between `rUnitSrc` and `rUnitTgt`, symmetrically.

Both components preserve observable 3-cells (`eqToHom` only). No
pentagonator, `Mu` unitor, or final tricategory axioms appear here.

Nonclaims: pentagon/unit axioms and any strict-functor conversion are left to
later layers.
-/

@[expose] public section

namespace CategoryTheory
namespace StrictThreeCategory

open Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans Bicategory TricategoryStruct TricategoryData
open TricategoryStruct TricategoryData

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x})

/-- Identity 3-cell as `eqToHom`, proved by `rfl`. -/
private theorem idThree_eqToHom_rfl_aux {a b : C.Obj} {f g : C.One a b}
    {α : C.Two f g} : C.idThree α = eqToHom (rfl : α = α) := by
  rfl

/-- Wrapper `𝟙` on 2-cells is the raw identity 3-cell. -/
private theorem one_eq_idThree_aux {a b : C.Obj} {f g : C.One a b}
    (α : C.Two f g) : (𝟙 α : C.Three α α) = C.idThree α := by
  set_option backward.isDefEq.respectTransparency false in rfl

/-- Horizontal (`compThreeOne`) composite of `eqToHom` 3-cells is `eqToHom`. -/
private theorem compThreeOne_eqToHom_aux {a b : C.Obj} {f g h : C.One a b}
    {α1 β1 : C.Two f g} {α2 β2 : C.Two g h}
    (k1 : α1 = β1) (k2 : α2 = β2) :
    C.compThreeOne (eqToHom k1) (eqToHom k2)
      = eqToHom (congrArg₂ (fun p q => C.compTwoOne p q) k1 k2) := by
  cases k1
  cases k2
  exact C.threeOneId _ _

/-- Zero (`compThreeZero`) composite of `eqToHom` 3-cells is `eqToHom`. -/
private theorem compThreeZero_eqToHom_aux {a b c : C.Obj}
    {f f' : C.One a b} {g g' : C.One b c}
    {α α' : C.Two f f'} {β β' : C.Two g g'}
    (h1 : α = α') (h2 : β = β') :
    C.compThreeZero (eqToHom h1) (eqToHom h2)
      = eqToHom (congrArg₂ (fun p q => C.compTwoZero p q) h1 h2) := by
  cases h1
  cases h2
  exact C.threeZeroId _ _

namespace LambdaRho

open TricategoryStruct TricategoryData

variable {C : StrictThreeCategory.{u, v, w, x}}
variable {a b c : AsTricategory C}

/-- Distributivity of `castTwo` over `compTwoZero`, proved by casing only
variable-side equalities. -/
private theorem compTwoZero_castTwo_aux (C : StrictThreeCategory.{u, v, w, x})
    {a b c : C.Obj}
    {f f' g g' : C.One a b} {h h' k k' : C.One b c}
    {α : C.Two f g} {β : C.Two h k}
    (hf : f = f') (hg : g = g') (hh : h = h') (hk : k = k') :
    C.castTwo (congrArg₂ (fun p q => C.compOne p q) hf hh)
      (congrArg₂ (fun p q => C.compOne p q) hg hk)
      (C.compTwoZero α β)
      = C.compTwoZero (C.castTwo hf hg α) (C.castTwo hh hk β) := by
  cases hf
  cases hg
  cases hh
  cases hk
  rfl

/-- Fusion of two transported identities under `compTwoOne`, proved by casing
only variable-side equalities. -/
private theorem compTwoOne_castTwo_id_fusion (C : StrictThreeCategory.{u, v, w, x})
    {a b : C.Obj}
    {D E F : C.One a b} (h1 : D = E) (h2 : E = F) :
    C.compTwoOne (C.castTwo rfl h1 (C.idTwo D))
      (C.castTwo rfl h2 (C.idTwo E))
      = C.castTwo rfl (h1.trans h2) (C.idTwo D) := by
  cases h1
  cases h2
  exact C.twoOneIdLeft _

/-- Left-unitor-comparison 2-cell equality, over raw `C.Obj`.

Both sides are transported identities along `D = F`, fused explicitly without
destructing fixed `oneAssoc`/`oneIdLeft` witnesses. -/
private theorem leftUnitorComp_eq_aux (C : StrictThreeCategory.{u, v, w, x})
    {a b c : C.Obj}
    (f : C.One a b) (g : C.One b c) :
    C.compTwoZero (C.castTwo rfl (C.oneIdLeft f) (C.idTwo _)) (C.idTwo g)
      = C.compTwoOne
          (C.castTwo rfl (C.oneAssoc (C.idOne a) f g) (C.idTwo _))
          (C.castTwo rfl (C.oneIdLeft (C.compOne f g)) (C.idTwo _)) := by
  have hId : C.compTwoZero (C.idTwo (C.compOne (C.idOne a) f)) (C.idTwo g)
      = C.idTwo (C.compOne (C.compOne (C.idOne a) f) g) := C.twoZeroId
  have hDist := compTwoZero_castTwo_aux C (rfl : C.compOne (C.idOne a) f = C.compOne (C.idOne a) f)
    (C.oneIdLeft f) (rfl : g = g) (rfl : g = g)
    (α := C.idTwo (C.compOne (C.idOne a) f)) (β := C.idTwo g)
  simp only [C.castTwo_rfl] at hDist
  have hLeft : C.compTwoZero (C.castTwo rfl (C.oneIdLeft f) (C.idTwo _)) (C.idTwo g)
      = C.castTwo rfl
          (congrArg₂ (fun p q => C.compOne p q) (C.oneIdLeft f) rfl)
          (C.idTwo (C.compOne (C.compOne (C.idOne a) f) g)) := by
    rw [hId] at hDist
    exact hDist.symm
  have hRight : C.compTwoOne
        (C.castTwo rfl (C.oneAssoc (C.idOne a) f g) (C.idTwo _))
        (C.castTwo rfl (C.oneIdLeft (C.compOne f g)) (C.idTwo _))
      = C.castTwo rfl
          ((C.oneAssoc (C.idOne a) f g).trans (C.oneIdLeft (C.compOne f g)))
          (C.idTwo (C.compOne (C.compOne (C.idOne a) f) g)) :=
    compTwoOne_castTwo_id_fusion C _ _
  rw [hLeft, hRight]

/-- Right-unitor-comparison 2-cell equality, over raw `C.Obj`. -/
private theorem rightUnitorComp_eq_aux (C : StrictThreeCategory.{u, v, w, x})
    {a b c : C.Obj}
    (f : C.One a b) (g : C.One b c) :
    C.compTwoZero (C.idTwo f) (C.castTwo rfl (C.oneIdRight g).symm (C.idTwo _))
      = C.compTwoOne
          (C.castTwo rfl (C.oneIdRight (C.compOne f g)).symm (C.idTwo _))
          (C.castTwo rfl (C.oneAssoc f g (C.idOne c)) (C.idTwo _)) := by
  have hId : C.compTwoZero (C.idTwo f) (C.idTwo g)
      = C.idTwo (C.compOne f g) := C.twoZeroId
  have hDist := compTwoZero_castTwo_aux C (rfl : f = f) (rfl : f = f)
    (rfl : g = g) (C.oneIdRight g).symm
    (α := C.idTwo f) (β := C.idTwo g)
  simp only [C.castTwo_rfl] at hDist
  have hLeft : C.compTwoZero (C.idTwo f)
        (C.castTwo rfl (C.oneIdRight g).symm (C.idTwo _))
      = C.castTwo rfl
          (congrArg₂ (fun p q => C.compOne p q) (rfl : f = f) (C.oneIdRight g).symm)
          (C.idTwo (C.compOne f g)) := by
    rw [hId] at hDist
    exact hDist.symm
  have hRight : C.compTwoOne
        (C.castTwo rfl (C.oneIdRight (C.compOne f g)).symm (C.idTwo _))
        (C.castTwo rfl (C.oneAssoc f g (C.idOne c)) (C.idTwo _))
      = C.castTwo rfl
          ((C.oneIdRight (C.compOne f g)).symm.trans (C.oneAssoc f g (C.idOne c)))
          (C.idTwo (C.compOne f g)) :=
    compTwoOne_castTwo_id_fusion C _ _
  rw [hLeft, hRight]

/-- Left unitor comparison `λ`, equality-induced. -/
public def leftUnitorComp (f : a ⟶ b) (g : b ⟶ c) :
    lUnitSrc f g ≅ lUnitTgt f g :=
  eqToIso (by exact leftUnitorComp_eq_aux C f g)

/-- `λ` is a modification. -/
public theorem leftUnitorComp_naturality {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    ((𝟙 a ◁ₜ u₁) ⊗ₜ u₂) ◁ (leftUnitorComp (C := C) f' g').hom ≫ lUnitTgtNat u₁ u₂ =
      lUnitSrcNat u₁ u₂ ≫ (leftUnitorComp (C := C) f g).hom ▷ (u₁ ⊗ₜ u₂) := by
  set_option backward.isDefEq.respectTransparency false in
    dsimp only [leftUnitorComp, TricategoryData.lUnitSrcNat,
      TricategoryData.lUnitTgtNat, TricategoryData.lUnitNat,
      TricategoryData.assocNat, TricategoryStruct.squareTensorRight,
      TricategoryStruct.whiskerLeft₂, TricategoryStruct.whiskerRight₂,
      TricategoryStruct.tensor₂, TricategoryData.lUnitSrc,
      TricategoryData.lUnitTgt, TricategoryData.assoc₂, TricategoryData.lUnit₂,
      Bicategory.whiskerLeft, Bicategory.whiskerRight,
      TricategoryStruct.comp', StrictThreeCategory.compPseudofunctor,
      StrictThreeCategory.structTricategoryStruct, StrictThreeCategory.structId,
      StrictThreeCategory.dataTricategoryData,
      TricategoryData.associator, TricategoryData.leftUnitor,
      StrictThreeCategory.assocEquiv, StrictThreeCategory.leftUnitorEquiv,
      StrictThreeCategory.assocHom, StrictThreeCategory.lUnitHom,
      Bicategory.Equivalence.mkOfAdjointifyCounit,
      TricategoryStruct.compL_obj, TricategoryStruct.unitL_obj,
      StrictThreeCategory.homBicategory, StrictThreeCategory.homTwoCategory,
      TricategoryStruct.toCategoryStruct, CategoryTheory.bicategoricalComp,
      CategoryTheory.BicategoricalCoherence.iso, CategoryTheory.bicategoricalIso,
      Iso.trans, Iso.refl, Iso.symm, Iso.prod, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, PrelaxFunctor.id, PrelaxFunctorStruct.id,
      Prefunctor.id, Functor.mapIso, Prod.mkHom,
      Bicategory.rightUnitor, Bicategory.leftUnitor,
      Bicategory.associator, Bicategory.whiskerRightIso, Bicategory.whiskerLeftIso,
      Pseudofunctor.id,
      eqToIso]
  set_option backward.isDefEq.respectTransparency false in
    simp only [one_eq_idThree_aux C, idThree_eqToHom_rfl_aux C,
      compThreeOne_eqToHom_aux C, compThreeZero_eqToHom_aux C,
      eqToHom_trans]

/-- Right unitor comparison `ρ`, equality-induced. -/
public def rightUnitorComp (f : a ⟶ b) (g : b ⟶ c) :
    rUnitSrc f g ≅ rUnitTgt f g :=
  eqToIso (by exact rightUnitorComp_eq_aux C f g)

/-- `ρ` is a modification. -/
public theorem rightUnitorComp_naturality {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ◁ (rightUnitorComp (C := C) f' g').hom ≫ rUnitTgtNat u₁ u₂ =
      rUnitSrcNat u₁ u₂ ≫ (rightUnitorComp (C := C) f g).hom ▷ (u₁ ⊗ₜ (u₂ ▷ₜ 𝟙 c)) := by
  set_option backward.isDefEq.respectTransparency false in
    dsimp only [rightUnitorComp, TricategoryData.rUnitSrcNat,
      TricategoryData.rUnitTgtNat, TricategoryData.rUnitInvNat,
      TricategoryData.assocNat, TricategoryStruct.squareTensorLeft,
      TricategoryStruct.whiskerLeft₂, TricategoryStruct.whiskerRight₂,
      TricategoryStruct.tensor₂, TricategoryData.rUnitSrc,
      TricategoryData.rUnitTgt, TricategoryData.assoc₂,
      TricategoryData.rUnit₂Inv,
      Bicategory.whiskerLeft, Bicategory.whiskerRight,
      TricategoryStruct.comp', StrictThreeCategory.compPseudofunctor,
      StrictThreeCategory.structTricategoryStruct, StrictThreeCategory.structId,
      StrictThreeCategory.dataTricategoryData,
      TricategoryData.associator, TricategoryData.rightUnitor,
      StrictThreeCategory.assocEquiv, StrictThreeCategory.rightUnitorEquiv,
      StrictThreeCategory.assocHom, StrictThreeCategory.rUnitInv,
      Bicategory.Equivalence.mkOfAdjointifyCounit,
      TricategoryStruct.compL_obj, TricategoryStruct.unitL_obj,
      StrictThreeCategory.homBicategory, StrictThreeCategory.homTwoCategory,
      TricategoryStruct.toCategoryStruct, CategoryTheory.bicategoricalComp,
      CategoryTheory.BicategoricalCoherence.iso, CategoryTheory.bicategoricalIso,
      Iso.trans, Iso.refl, Iso.symm, Iso.prod, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, PrelaxFunctor.id, PrelaxFunctorStruct.id,
      Prefunctor.id, Functor.mapIso, Prod.mkHom,
      Bicategory.rightUnitor, Bicategory.leftUnitor,
      Bicategory.associator, Bicategory.whiskerRightIso, Bicategory.whiskerLeftIso,
      Pseudofunctor.id,
      eqToIso]
  set_option backward.isDefEq.respectTransparency false in
    simp only [one_eq_idThree_aux C, idThree_eqToHom_rfl_aux C,
      compThreeOne_eqToHom_aux C, compThreeZero_eqToHom_aux C,
      eqToHom_trans]

end LambdaRho

end StrictThreeCategory
end CategoryTheory
