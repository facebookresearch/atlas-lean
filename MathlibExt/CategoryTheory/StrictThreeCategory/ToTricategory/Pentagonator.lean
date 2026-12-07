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
# Equality-induced pentagonator for the strict wrapper (X4 Pentagonator)

For a strict 3-category `C`, this layer installs the equality-induced
pentagonator modification component for `StrictThreeCategory.AsTricategory C`:

* `pentSrc` transports the identity 2-cell along `congrArg (· ≫ i)`
  (`C.oneAssoc f g h`), then `C.oneAssoc f (g ≫ h) i`, then
  `congrArg (f ≫ ·)` (`C.oneAssoc g h i`);
* `pentTgt` transports along `C.oneAssoc (f ≫ g) h i`, then
  `C.oneAssoc f g (h ≫ i)`.

Both paths share endpoints, so the component is `eqToIso` of the fused
transported-identity equality. Fixed associativity witnesses are retained;
proof irrelevance fires only after explicit `castTwo` fusion. No subsingleton
collapse is used. Modification naturality is proved by reducing the wrapper
pasting to raw equality-induced 3-cells, following the accepted `Mu` recipe.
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
private theorem compTwoZero_castTwo_aux_pen (C : StrictThreeCategory.{u, v, w, x})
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
private theorem compTwoOne_castTwo_id_fusion_pen (C : StrictThreeCategory.{u, v, w, x})
    {a b : C.Obj}
    {D E F : C.One a b} (h1 : D = E) (h2 : E = F) :
    C.compTwoOne (C.castTwo rfl h1 (C.idTwo D))
      (C.castTwo rfl h2 (C.idTwo E))
      = C.castTwo rfl (h1.trans h2) (C.idTwo D) := by
  cases h1
  cases h2
  exact C.twoOneIdLeft _

/-- Zero-composition of `eqToHom` 3-cells is `eqToHom`, over `C.Obj`. -/
private theorem compThreeZero_eqToHom_pen (C : StrictThreeCategory.{u, v, w, x})
    {a b c : C.Obj}
    {f f' : C.One a b} {g g' : C.One b c}
    {α α' : C.Two f f'} {β β' : C.Two g g'}
    (h1 : α = α') (h2 : β = β') :
    C.compThreeZero (eqToHom h1) (eqToHom h2)
      = eqToHom (congrArg₂ (fun p q => C.compTwoZero p q) h1 h2) := by
  cases h1
  cases h2
  exact C.threeZeroId _ _

/-- Wrapper `𝟙` on 2-cells is the raw identity 3-cell. -/
private theorem one_eq_idThree_aux_pen {a b : C.Obj} {f g : C.One a b}
    (α : C.Two f g) : (𝟙 α : C.Three α α) = C.idThree α := by
  set_option backward.isDefEq.respectTransparency false in rfl

/-- Identity 3-cell as `eqToHom`, over `C.Obj`. -/
private theorem idThree_eqToHom_pen {a b : C.Obj} {f g : C.One a b}
    {α : C.Two f g} : C.idThree α = eqToHom (rfl : α = α) := by
  rfl

/-- Horizontal composite of `eqToHom` 3-cells is `eqToHom`, over `C.Obj`. -/
private theorem compThreeOne_eqToHom_pen {a b : C.Obj} {f g h : C.One a b}
    {α1 β1 : C.Two f g} {α2 β2 : C.Two g h}
    (k1 : α1 = β1) (k2 : α2 = β2) :
    C.compThreeOne (eqToHom k1) (eqToHom k2)
      = eqToHom (congrArg₂ (fun p q => C.compTwoOne p q) k1 k2) := by
  cases k1
  cases k2
  exact C.threeOneId _ _

namespace Pentagonator

variable {C : StrictThreeCategory.{u, v, w, x}}
variable {a b c d e : AsTricategory C}

/-- Bridge: wrapper `pentSrc` is the right-nested raw `C` chain. -/
private theorem pentSrc_bridge (a b c d e : AsTricategory C)
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    TricategoryData.pentSrc f g h i =
      C.compTwoOne
        (C.compTwoZero (C.castTwo rfl (C.oneAssoc f g h) (C.idTwo _)) (C.idTwo i))
        (C.compTwoOne
          (C.castTwo rfl (C.oneAssoc f (C.compOne g h) i) (C.idTwo _))
          (C.compTwoZero (C.idTwo f) (C.castTwo rfl (C.oneAssoc g h i) (C.idTwo _)))) := by
  rfl

/-- Bridge: wrapper `pentTgt` is the raw two-step `C` chain. -/
private theorem pentTgt_bridge (a b c d e : AsTricategory C)
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    TricategoryData.pentTgt f g h i =
      C.compTwoOne
        (C.castTwo rfl (C.oneAssoc (C.compOne f g) h i) (C.idTwo _))
        (C.castTwo rfl (C.oneAssoc f g (C.compOne h i)) (C.idTwo _)) := by
  rfl

/-- Left whiskered associator is a transported identity. -/
private theorem whisker_src_left (C : StrictThreeCategory.{u, v, w, x})
    {a b c d e : C.Obj} (f : C.One a b) (g : C.One b c) (h : C.One c d)
    (i : C.One d e) :
    C.compTwoZero (C.castTwo rfl (C.oneAssoc f g h) (C.idTwo _)) (C.idTwo i)
      = C.castTwo rfl
          (congrArg₂ (fun p q => C.compOne p q) (C.oneAssoc f g h) rfl)
          (C.idTwo _) := by
  have hId : C.compTwoZero (C.idTwo (C.compOne (C.compOne f g) h)) (C.idTwo i)
      = C.idTwo (C.compOne (C.compOne (C.compOne f g) h) i) := C.twoZeroId
  have hDist := compTwoZero_castTwo_aux_pen C
    (rfl : C.compOne (C.compOne f g) h = C.compOne (C.compOne f g) h)
    (C.oneAssoc f g h) (rfl : i = i) (rfl : i = i)
    (α := C.idTwo (C.compOne (C.compOne f g) h)) (β := C.idTwo i)
  simp only [C.castTwo_rfl] at hDist
  rw [hId] at hDist
  exact hDist.symm

/-- Right whiskered associator is a transported identity. -/
private theorem whisker_src_right (C : StrictThreeCategory.{u, v, w, x})
    {a b c d e : C.Obj} (f : C.One a b) (g : C.One b c) (h : C.One c d)
    (i : C.One d e) :
    C.compTwoZero (C.idTwo f) (C.castTwo rfl (C.oneAssoc g h i) (C.idTwo _))
      = C.castTwo rfl
          (congrArg₂ (fun p q => C.compOne p q) (rfl : f = f) (C.oneAssoc g h i))
          (C.idTwo _) := by
  have hId : C.compTwoZero (C.idTwo f) (C.idTwo (C.compOne (C.compOne g h) i))
      = C.idTwo (C.compOne f (C.compOne (C.compOne g h) i)) := C.twoZeroId
  have hDist := compTwoZero_castTwo_aux_pen C
    (rfl : f = f) (rfl : f = f)
    (rfl : C.compOne (C.compOne g h) i = C.compOne (C.compOne g h) i)
    (C.oneAssoc g h i)
    (α := C.idTwo f) (β := C.idTwo (C.compOne (C.compOne g h) i))
  simp only [C.castTwo_rfl] at hDist
  rw [hId] at hDist
  exact hDist.symm

/-- Fused source path as one transported identity. -/
private theorem pentSrc_fused (C : StrictThreeCategory.{u, v, w, x})
    {a b c d e : C.Obj} (f : C.One a b) (g : C.One b c) (h : C.One c d)
    (i : C.One d e) :
    C.compTwoOne
        (C.compTwoZero (C.castTwo rfl (C.oneAssoc f g h) (C.idTwo _)) (C.idTwo i))
        (C.compTwoOne
          (C.castTwo rfl (C.oneAssoc f (C.compOne g h) i) (C.idTwo _))
          (C.compTwoZero (C.idTwo f) (C.castTwo rfl (C.oneAssoc g h i) (C.idTwo _))))
      = C.castTwo rfl
          ((congrArg₂ (fun p q => C.compOne p q) (C.oneAssoc f g h) rfl).trans
            ((C.oneAssoc f (C.compOne g h) i).trans
              (congrArg₂ (fun p q => C.compOne p q) (rfl : f = f) (C.oneAssoc g h i))))
          (C.idTwo _) := by
  rw [whisker_src_left C f g h i, whisker_src_right C f g h i]
  rw [compTwoOne_castTwo_id_fusion_pen C
    (C.oneAssoc f (C.compOne g h) i)
    (congrArg₂ (fun p q => C.compOne p q) (rfl : f = f) (C.oneAssoc g h i))]
  rw [compTwoOne_castTwo_id_fusion_pen C
    (congrArg₂ (fun p q => C.compOne p q) (C.oneAssoc f g h) rfl)
    ((C.oneAssoc f (C.compOne g h) i).trans
      (congrArg₂ (fun p q => C.compOne p q) (rfl : f = f) (C.oneAssoc g h i)))]

/-- Fused target path as one transported identity. -/
private theorem pentTgt_fused (C : StrictThreeCategory.{u, v, w, x})
    {a b c d e : C.Obj} (f : C.One a b) (g : C.One b c) (h : C.One c d)
    (i : C.One d e) :
    C.compTwoOne
        (C.castTwo rfl (C.oneAssoc (C.compOne f g) h i) (C.idTwo _))
        (C.castTwo rfl (C.oneAssoc f g (C.compOne h i)) (C.idTwo _))
      = C.castTwo rfl
          ((C.oneAssoc (C.compOne f g) h i).trans (C.oneAssoc f g (C.compOne h i)))
          (C.idTwo _) := by
  rw [compTwoOne_castTwo_id_fusion_pen C _ _]

/-- Wrapper source equals wrapper target, via fused transports and proof
irrelevance applied only after fusion. -/
private theorem pent_eq_wrapper (C : StrictThreeCategory.{u, v, w, x})
    {a b c d e : AsTricategory C}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    TricategoryData.pentSrc f g h i = TricategoryData.pentTgt f g h i := by
  rw [pentSrc_bridge a b c d e f g h i, pentTgt_bridge a b c d e f g h i]
  rw [pentSrc_fused C f g h i, pentTgt_fused C f g h i]

/-- Pentagonator component, equality-induced. -/
public def pentagonator (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    TricategoryData.pentSrc f g h i ≅ TricategoryData.pentTgt f g h i :=
  eqToIso (by exact pent_eq_wrapper C f g h i)

/-- Pentagonator is a modification. -/
public theorem pentagonator_naturality {f f' : a ⟶ b} {g g' : b ⟶ c}
    {h h' : c ⟶ d} {i i' : d ⟶ e}
    (u₁ : f ⟶ f') (u₂ : g ⟶ g') (u₃ : h ⟶ h') (u₄ : i ⟶ i') :
    (((u₁ ⊗ₜ u₂) ⊗ₜ u₃) ⊗ₜ u₄) ◁ (pentagonator (C := C) f' g' h' i').hom ≫
        TricategoryData.pentTgtNat u₁ u₂ u₃ u₄ =
      TricategoryData.pentSrcNat u₁ u₂ u₃ u₄ ≫
        (pentagonator (C := C) f g h i).hom ▷ (u₁ ⊗ₜ (u₂ ⊗ₜ (u₃ ⊗ₜ u₄))) := by
  have hPent1 : (pentagonator (C := C) f' g' h' i').hom
      = eqToHom (pent_eq_wrapper C f' g' h' i') := rfl
  have hPent2 : (pentagonator (C := C) f g h i).hom
      = eqToHom (pent_eq_wrapper C f g h i) := rfl
  rw [hPent1, hPent2]
  -- Reduce the wrapper pasting to raw equality-induced 3-cells, following
  -- the accepted `Mu` recipe: unfold the full wrapper stack at once (so no
  -- mixed `AsTricategory`/`C.Obj` states arise), then fuse with raw bridges.
  set_option backward.isDefEq.respectTransparency false in
    dsimp only [TricategoryData.pentSrcNat, TricategoryData.pentTgtNat,
      TricategoryData.assocNat,
      TricategoryStruct.squareTensorRight, TricategoryStruct.squareTensorLeft,
      TricategoryStruct.whiskerLeft₂, TricategoryStruct.whiskerRight₂,
      TricategoryStruct.tensor₂, TricategoryData.pentSrc,
      TricategoryData.pentTgt, TricategoryData.assoc₂,
      Bicategory.whiskerLeft, Bicategory.whiskerRight,
      TricategoryStruct.comp', StrictThreeCategory.compPseudofunctor,
      StrictThreeCategory.structTricategoryStruct, StrictThreeCategory.structId,
      StrictThreeCategory.dataTricategoryData,
      TricategoryData.associator,
      StrictThreeCategory.assocEquiv,
      StrictThreeCategory.assocHom,
      Bicategory.Equivalence.mkOfAdjointifyCounit,
      TricategoryStruct.compL_obj,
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
  -- This `simp` closes the goal outright (verified: with `eqToHom_trans`
  -- every bridge fires and no goals remain, as in the accepted `Mu` layer,
  -- which likewise ends without a trailing normalizer call). A trailing
  -- `bicat_normalize` was tried and proven vacuous here: with transitivity
  -- fusion it reports no goals; without it, no stage closes.
  set_option backward.isDefEq.respectTransparency false in
    simp only [one_eq_idThree_aux_pen C, idThree_eqToHom_pen C,
      compThreeOne_eqToHom_pen C, compThreeZero_eqToHom_pen C,
      eqToHom_trans]

end Pentagonator

end StrictThreeCategory
end CategoryTheory
