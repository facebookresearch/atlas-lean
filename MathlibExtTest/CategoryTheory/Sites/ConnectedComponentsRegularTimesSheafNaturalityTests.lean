/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularTimesSheafNaturality
import Mathlib.GroupTheory.Perm.Basic

/-! Forget the Boolean label of a permutation point, before or after taking components. -/

open CategoryTheory Limits Opposite CategoryTheory.Sheaf.RegularProduct

noncomputable section

namespace RegularTimesSheafNaturalityTest

private abbrev G := Equiv.Perm (Fin 3)
private abbrev J : GrothendieckTopology (SingleObj G) := ⊥
private abbrev star := op (SingleObj.star G)
private abbrev R := CategoryTheory.Sheaf.RegularSquare.regular G
private abbrev g : G := Equiv.swap 0 1 * Equiv.swap 1 2

private abbrev move (k : G) : star ⟶ star :=
  (show SingleObj.star G ⟶ SingleObj.star G from k).op

private abbrev source : Sheaf J (Type) :=
  ⟨{ obj := fun _ ↦ Fin 3 × Bool
     map := fun f ↦ ↾fun x ↦ ((f.unop : G).symm x.1, x.2)
     map_id := by intros; rfl
     map_comp := by intros; rfl }, Presheaf.isSheaf_bot _⟩

private abbrev target : Sheaf J (Type) :=
  ⟨{ obj := fun _ ↦ Fin 3
     map := fun f ↦ ↾fun x ↦ (f.unop : G).symm x
     map_id := by intros; rfl
     map_comp := by intros; rfl }, Presheaf.isSheaf_bot _⟩

private def forgetLabel : source ⟶ target :=
  ⟨{ app := fun _ ↦ ↾fun x ↦ x.1, naturality := by intros; rfl }⟩

-- The two distinct sections have the same image, and restriction by `g⁻¹` moves a point.
example : ((0 : Fin 3), false) ≠ (0, true) ∧
    forgetLabel.hom.app star ((0 : Fin 3), false) = forgetLabel.hom.app star (0, true) ∧
    source.obj.map (move g⁻¹) ((0 : Fin 3), false) = (1, false) := by
  exact ⟨by decide, rfl, rfl⟩

private abbrev Q := (R ⨯ source).obj
private abbrev T := (R ⨯ target).obj
private abbrev QPair := sectionPairIso G source star
private abbrev TPair := sectionPairIso G target star
private abbrev productMap := (prod.functor.obj R).map forgetLabel
private abbrev sourceGenerator (k : G) (x : Fin 3 × Bool) :=
  colimit.ι Q star (QPair.inv (k, x))

-- Read the native product map by its two product legs, independently of the comparison.
private theorem product_value (k : G) (x : Fin 3 × Bool) :
    productMap.hom.app star (QPair.inv (k, x)) = TPair.inv (k, x.1) := by
  let p := QPair.inv (k, x)
  apply TPair.toEquiv.injective
  change TPair.hom (productMap.hom.app star p) = TPair.hom (TPair.inv (k, x.1))
  rw [Iso.inv_hom_id_apply]
  apply Prod.ext
  · rw [sectionPairIso_fst]
    have h : productMap ≫ (prod.fst : R ⨯ target ⟶ R) =
        (prod.fst : R ⨯ source ⟶ R) := by
      change prod.map (𝟙 R) forgetLabel ≫ prod.fst = _
      simp
    refine (congrArg (fun f : R ⨯ source ⟶ R ↦ f.hom.app star p) h).trans ?_
    rw [← sectionPairIso_fst]
    dsimp only [p]
    rw [Iso.inv_hom_id_apply]
  · rw [sectionPairIso_snd]
    have h : productMap ≫ (prod.snd : R ⨯ target ⟶ target) = prod.snd ≫ forgetLabel :=
      prod.map_snd (𝟙 R) forgetLabel
    refine (congrArg (fun f : R ⨯ source ⟶ target ↦ f.hom.app star p) h).trans ?_
    change forgetLabel.hom.app star ((prod.snd : R ⨯ source ⟶ source).hom.app star p) = x.1
    rw [← sectionPairIso_snd]
    have hp : QPair.hom p = (k, x) := by
      dsimp only [p]
      rw [Iso.inv_hom_id_apply]
    rw [hp]
    rfl

private abbrev leftPath (x : Fin 3 × Bool) := (componentsNatIso G).hom.app target
  ((prod.functor.obj R ⋙ Sheaf.colimUnderlyingPresheaf.{0, 0, 0} J).map forgetLabel
    (sourceGenerator g x))

private abbrev rightPath (x : Fin 3 × Bool) :=
  forgetLabel.hom.app star ((componentsNatIso G).hom.app source (sourceGenerator g x))

-- Map a product generator with the native `colimMap`, then descend the target cocone.
private theorem left_value (x : Fin 3 × Bool) : leftPath x = g x.1 := by
  let p := QPair.inv (g, x)
  have hMap :
      (prod.functor.obj R ⋙ Sheaf.colimUnderlyingPresheaf.{0, 0, 0} J).map forgetLabel
        (sourceGenerator g x) = colimit.ι T star (TPair.inv (g, x.1)) :=
    (ConcreteCategory.congr_hom (ι_colimMap productMap.hom star) p).trans
      (congrArg (fun q ↦ colimit.ι T star q) (product_value g x))
  refine (congrArg (fun c ↦ (componentsNatIso G).hom.app target c) hMap).trans ?_
  let q := TPair.inv (g, x.1)
  change colimit.desc T (anchoredCocone G target) (colimit.ι T star q) = _
  refine (ConcreteCategory.congr_hom (colimit.ι_desc (anchoredCocone G target) star) q).trans ?_
  change target.obj.map (move ((TPair.hom q).1⁻¹)) (TPair.hom q).2 = _
  have hq : TPair.hom q = (g, x.1) := by
    dsimp only [q]
    rw [Iso.inv_hom_id_apply]
  rw [hq]
  rfl

-- Descend the source cocone first, and apply the native sheaf map to its value.
private theorem right_value (x : Fin 3 × Bool) : rightPath x = g x.1 := by
  let p := QPair.inv (g, x)
  have hSource : (componentsNatIso G).hom.app source (sourceGenerator g x) = (g x.1, x.2) := by
    change colimit.desc Q (anchoredCocone G source) (colimit.ι Q star p) = _
    refine (ConcreteCategory.congr_hom (colimit.ι_desc (anchoredCocone G source) star) p).trans ?_
    change source.obj.map (move ((QPair.hom p).1⁻¹)) (QPair.hom p).2 = _
    have hp : QPair.hom p = (g, x) := by
      dsimp only [p]
      rw [Iso.inv_hom_id_apply]
    rw [hp]
    rfl
  exact (congrArg (fun y : Fin 3 × Bool ↦ forgetLabel.hom.app star y) hSource).trans rfl

example : leftPath (0, false) = (1 : Fin 3) ∧ leftPath (1, true) = (2 : Fin 3) :=
  ⟨(left_value _).trans (show g (0 : Fin 3) = 1 by decide),
   (left_value _).trans (show g (1 : Fin 3) = 2 by decide)⟩

example : rightPath (0, false) = (1 : Fin 3) ∧ rightPath (1, true) = (2 : Fin 3) :=
  ⟨(right_value _).trans (show g (0 : Fin 3) = 1 by decide),
   (right_value _).trans (show g (1 : Fin 3) = 2 by decide)⟩

-- Read the inverse path on the anchored section by applying the actual product and colimit maps.
example : (prod.functor.obj R ⋙ Sheaf.colimUnderlyingPresheaf.{0, 0, 0} J).map forgetLabel
    ((componentsNatIso G).inv.app source ((2 : Fin 3), true)) =
      colimit.ι T star (TPair.inv (1, (2 : Fin 3))) := by
  let p := QPair.inv (1, ((2 : Fin 3), true))
  change (prod.functor.obj R ⋙ Sheaf.colimUnderlyingPresheaf.{0, 0, 0} J).map forgetLabel
    (colimit.ι Q star p) = _
  exact (ConcreteCategory.congr_hom (ι_colimMap productMap.hom star) p).trans
    (congrArg (fun q ↦ colimit.ι T star q) (product_value 1 (2, true)))

example : (componentsNatIso G).inv.app target (forgetLabel.hom.app star ((2 : Fin 3), true)) =
    colimit.ι T star (TPair.inv (1, (2 : Fin 3))) := rfl

end RegularTimesSheafNaturalityTest
