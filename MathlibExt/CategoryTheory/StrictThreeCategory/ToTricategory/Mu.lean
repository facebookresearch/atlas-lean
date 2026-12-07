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
# Equality-induced `μ` unit modification for the strict wrapper (X4 Mu)

For a strict 3-category `C`, this layer installs the equality-induced
`TricategoryCells` unit modification component `Mu` for
`StrictThreeCategory.AsTricategory C`:

* the component iso between `unitSrc` and the identity, equality-induced from
  strict 1-cell units/associativity via explicit `castTwo` fusion, preserving
  all four universes and observable 3-cells;
* its modification naturality, proved by reducing the wrapper pasting to raw
  equality-induced 3-cells after rewriting component homs to accepted `Data`
  `eqToHom` equalities.

No subsingleton collapse is used. No pentagonator, `λ`/`ρ`, or final
tricategory axioms appear here.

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

/-- Distributivity of `castTwo` over `compTwoZero`, proved by casing only
variable-side equalities. -/
private theorem compTwoZero_castTwo_aux_mu (C : StrictThreeCategory.{u, v, w, x})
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
private theorem compTwoOne_castTwo_id_fusion_mu (C : StrictThreeCategory.{u, v, w, x})
    {a b : C.Obj}
    {D E F : C.One a b} (h1 : D = E) (h2 : E = F) :
    C.compTwoOne (C.castTwo rfl h1 (C.idTwo D))
      (C.castTwo rfl h2 (C.idTwo E))
      = C.castTwo rfl (h1.trans h2) (C.idTwo D) := by
  cases h1
  cases h2
  exact C.twoOneIdLeft _

/-- Wrapper `𝟙` on 2-cells is the raw identity 3-cell. -/
private theorem one_eq_idThree_aux {a b : C.Obj} {f g : C.One a b}
    (α : C.Two f g) : (𝟙 α : C.Three α α) = C.idThree α := by
  set_option backward.isDefEq.respectTransparency false in rfl

/-- Identity 3-cell as `eqToHom`, over `C.Obj`. -/
private theorem idThree_eqToHom_rfl {a b : C.Obj} {f g : C.One a b}
    {α : C.Two f g} : C.idThree α = eqToHom (rfl : α = α) := by
  rfl

namespace Mu

variable {C : StrictThreeCategory.{u, v, w, x}}
variable {a b c : AsTricategory C}

/-- Bridge: `unitSrc` parses right-associated as `R ≫ (A ≫ L)`. -/
private theorem unitSrc_bridge (a b c : AsTricategory C) (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.unitSrc f g =
      C.compTwoOne
        (C.compTwoZero
          (C.castTwo rfl (C.oneIdRight f).symm (C.idTwo f))
          (C.idTwo g))
        (C.compTwoOne
          (C.castTwo rfl (C.oneAssoc f (C.idOne b) g) (C.idTwo _))
          (C.compTwoZero (C.idTwo f)
            (C.castTwo rfl (C.oneIdLeft g) (C.idTwo _)))) := by
  rfl

/-- Bridge: the identity 2-cell is the raw identity. -/
private theorem unitTgt_bridge (a b c : AsTricategory C) (f : a ⟶ b) (g : b ⟶ c) :
    (𝟙 (f ≫ g) : f ≫ g ⟶ f ≫ g) = C.idTwo (C.compOne f g) := by
  rfl

/-- Raw source equality in the same right nesting. -/
private theorem unitSrc_raw_eq (C : StrictThreeCategory.{u, v, w, x})
    {a b c : C.Obj} (f : C.One a b) (g : C.One b c) :
    C.compTwoOne
        (C.compTwoZero
          (C.castTwo rfl (C.oneIdRight f).symm (C.idTwo f))
          (C.idTwo g))
        (C.compTwoOne
          (C.castTwo rfl (C.oneAssoc f (C.idOne b) g) (C.idTwo _))
          (C.compTwoZero (C.idTwo f)
            (C.castTwo rfl (C.oneIdLeft g) (C.idTwo _))))
      = C.idTwo (C.compOne f g) := by
  have hId0 : C.compTwoZero (C.idTwo f) (C.idTwo g)
      = C.idTwo (C.compOne f g) := C.twoZeroId
  have hId1 : C.compTwoZero (C.idTwo f) (C.idTwo (C.compOne (C.idOne b) g))
      = C.idTwo (C.compOne f (C.compOne (C.idOne b) g)) := C.twoZeroId
  have hDistR := compTwoZero_castTwo_aux_mu C
    (rfl : f = f) ((C.oneIdRight f).symm) (rfl : g = g) (rfl : g = g)
    (α := C.idTwo f) (β := C.idTwo g)
  simp only [C.castTwo_rfl] at hDistR
  have hR : C.compTwoZero
          (C.castTwo rfl (C.oneIdRight f).symm (C.idTwo f)) (C.idTwo g)
        = C.castTwo rfl
            (congrArg₂ (fun p q => C.compOne p q) (C.oneIdRight f).symm rfl)
            (C.idTwo (C.compOne f g)) := by
    rw [hId0] at hDistR
    exact hDistR.symm
  have hDistL := compTwoZero_castTwo_aux_mu C
    (rfl : f = f) (rfl : f = f)
    (rfl : C.compOne (C.idOne b) g = C.compOne (C.idOne b) g) (C.oneIdLeft g)
    (α := C.idTwo f) (β := C.idTwo (C.compOne (C.idOne b) g))
  simp only [C.castTwo_rfl] at hDistL
  have hL : C.compTwoZero (C.idTwo f)
          (C.castTwo rfl (C.oneIdLeft g) (C.idTwo _))
        = C.castTwo rfl
            (congrArg₂ (fun p q => C.compOne p q)
              (rfl : f = f) (C.oneIdLeft g))
            (C.idTwo (C.compOne f (C.compOne (C.idOne b) g))) := by
    rw [hId1] at hDistL
    exact hDistL.symm
  rw [hR, hL]
  rw [← C.twoOneAssoc]
  rw [compTwoOne_castTwo_id_fusion_mu C
    (congrArg₂ (fun p q => C.compOne p q) (C.oneIdRight f).symm rfl)
    (C.oneAssoc f (C.idOne b) g)]
  rw [compTwoOne_castTwo_id_fusion_mu C
    ((congrArg₂ (fun p q => C.compOne p q) (C.oneIdRight f).symm rfl).trans
      (C.oneAssoc f (C.idOne b) g))
    (congrArg₂ (fun p q => C.compOne p q) (rfl : f = f) (C.oneIdLeft g))]
  have hLoop :
      (((congrArg₂ (fun p q => C.compOne p q)
          (C.oneIdRight f).symm (rfl : g = g)).trans
        (C.oneAssoc f (C.idOne b) g)).trans
        (congrArg₂ (fun p q => C.compOne p q)
          (rfl : f = f) (C.oneIdLeft g))) =
        (rfl : C.compOne f g = C.compOne f g) :=
    Subsingleton.elim _ _
  rw [hLoop, C.castTwo_rfl]

/-- Wrapper source equality from the bridges and the raw equality. -/
private theorem unitSrc_eq_wrapper (C : StrictThreeCategory.{u, v, w, x})
    {a b c : AsTricategory C} (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.unitSrc f g = 𝟙 (f ≫ g) := by
  rw [unitSrc_bridge a b c f g, unitTgt_bridge a b c f g]
  exact unitSrc_raw_eq C f g

/-- `μ` component, equality-induced. -/
public def unitor (f : a ⟶ b) (g : b ⟶ c) :
    TricategoryData.unitSrc f g ≅ 𝟙 (f ≫ g) :=
  eqToIso (by exact unitSrc_eq_wrapper C f g)

/-- `μ` is a modification. -/
public theorem unitor_naturality {f f' : a ⟶ b} {g g' : b ⟶ c}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') :
    (u₁ ⊗ₜ u₂) ◁ (unitor (C := C) f' g').hom ≫ TricategoryData.unitTgtNat u₁ u₂ =
      TricategoryData.unitSrcNat u₁ u₂ ≫ (unitor (C := C) f g).hom ▷ (u₁ ⊗ₜ u₂) := by
  have hMu1 : (unitor (C := C) f' g').hom
      = eqToHom (unitSrc_eq_wrapper C f' g') := rfl
  have hMu2 : (unitor (C := C) f g).hom
      = eqToHom (unitSrc_eq_wrapper C f g) := rfl
  rw [hMu1, hMu2]
  set_option backward.isDefEq.respectTransparency false in
    dsimp only [TricategoryData.unitSrcNat, TricategoryData.unitTgtNat,
      TricategoryData.rUnitInvNat, TricategoryData.assocNat, TricategoryData.lUnitNat,
      TricategoryStruct.squareTensorRight, TricategoryStruct.squareTensorLeft,
      TricategoryStruct.whiskerLeft₂, TricategoryStruct.whiskerRight₂,
      TricategoryStruct.tensor₂, TricategoryData.unitSrc,
      TricategoryData.assoc₂, TricategoryData.rUnit₂Inv, TricategoryData.lUnit₂,
      Bicategory.whiskerLeft, Bicategory.whiskerRight,
      TricategoryStruct.comp', StrictThreeCategory.compPseudofunctor,
      StrictThreeCategory.structTricategoryStruct, StrictThreeCategory.structId,
      StrictThreeCategory.dataTricategoryData,
      TricategoryData.associator, TricategoryData.rightUnitor, TricategoryData.leftUnitor,
      StrictThreeCategory.assocEquiv, StrictThreeCategory.rightUnitorEquiv,
      StrictThreeCategory.leftUnitorEquiv, StrictThreeCategory.assocHom,
      StrictThreeCategory.rUnitInv, StrictThreeCategory.lUnitHom,
      Bicategory.Equivalence.mkOfAdjointifyCounit,
      TricategoryStruct.compL_obj, TricategoryStruct.unitL_obj, TricategoryStruct.unitR_obj,
      StrictThreeCategory.homBicategory, StrictThreeCategory.homTwoCategory,
      TricategoryStruct.toCategoryStruct, CategoryTheory.bicategoricalComp,
      CategoryTheory.BicategoricalCoherence.iso, CategoryTheory.bicategoricalIso,
      Iso.trans, Iso.refl, Iso.symm, Iso.prod, PrelaxFunctor.map₂Iso,
      PrelaxFunctor.mapFunctor, PrelaxFunctor.id, PrelaxFunctorStruct.id,
      Prefunctor.id, Functor.mapIso, Prod.mkHom,
      Bicategory.rightUnitor, Bicategory.leftUnitor,
      Bicategory.associator, Bicategory.whiskerRightIso, Bicategory.whiskerLeftIso,
      Pseudofunctor.id, eqToIso]
  set_option backward.isDefEq.respectTransparency false in
    simp only [one_eq_idThree_aux C, idThree_eqToHom_rfl C,
      compThreeOne_eqToHom C, compThreeZero_eqToHom C, eqToHom_trans]

end Mu

end StrictThreeCategory
end CategoryTheory
