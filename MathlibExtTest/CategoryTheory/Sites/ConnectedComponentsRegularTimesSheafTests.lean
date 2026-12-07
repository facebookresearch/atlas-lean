/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.Perm.Basic
import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularTimesSheaf

/-! The regular representable times the three-point permutation sheaf. -/

noncomputable section

open CategoryTheory Limits Opposite CategoryTheory.Sheaf.RegularProduct

namespace RegularTimesSheafTest

private abbrev G := Equiv.Perm (Fin 3)
private abbrev J : GrothendieckTopology (SingleObj G) := ⊥
private abbrev star := op (SingleObj.star G)
private abbrev a : G := Equiv.swap 0 1
private abbrev b : G := Equiv.swap 1 2

private abbrev points : Sheaf J (Type) :=
  ⟨{ obj := fun _ ↦ Fin 3
     map := fun f ↦ ↾fun i ↦ (f.unop : G).symm i
     map_id := by
       intro X
       apply ConcreteCategory.hom_ext
       intro i
       rfl
     map_comp := by
       intro X Y Z f h
       apply ConcreteCategory.hom_ext
       intro i
       rfl }, Presheaf.isSheaf_bot _⟩

private abbrev R := CategoryTheory.Sheaf.RegularSquare.regular G
private abbrev P := R ⨯ points
private abbrev Q := P.obj
private abbrev pairIso := sectionPairIso G points star

private abbrev move (g : G) : star ⟶ star :=
  (show SingleObj.star G ⟶ SingleObj.star G from g).op

private abbrev gen (g : G) (i : Fin 3) := colimit.ι Q star (pairIso.inv (g, i))

-- A nonidentity group element fixes a point of the second sheaf.
example : b ≠ (1 : G) ∧ points.obj.map (move b) (0 : Fin 3) = 0 := by
  constructor
  · intro hb
    have wrong := congrArg (fun g : G ↦ g (1 : Fin 3)) hb
    change (2 : Fin 3) = 1 at wrong
    exact (by decide : (2 : Fin 3) ≠ 1) wrong
  · change b.symm (0 : Fin 3) = 0
    decide

-- Restriction by the inverse group arrow reads the permutation itself on this presheaf.
example : componentsEquiv G points (gen (a * b) 0) = (1 : Fin 3) :=
  (componentsEquiv_ι G points (a * b) (0 : Fin 3)).trans
    (show (a * b) (0 : Fin 3) = 1 by decide)

example : componentsEquiv G points (gen (b * a) 0) = (2 : Fin 3) :=
  (componentsEquiv_ι G points (b * a) (0 : Fin 3)).trans
    (show (b * a) (0 : Fin 3) = 2 by decide)

private abbrev anchored := pairIso.inv ((1 : G), (2 : Fin 3))
private abbrev firstProjection : P ⟶ R := prod.fst
private abbrev secondProjection : P ⟶ points := prod.snd

-- Compute each forward value directly from the actual cocone and product projections.
example : componentsEquiv G points (gen (a * b) 0) = (1 : Fin 3) ∧
    componentsEquiv G points (gen (b * a) 0) = (2 : Fin 3) := by
  constructor
  · let p := pairIso.inv (a * b, (0 : Fin 3))
    change colimit.desc Q (anchoredCocone G points) (colimit.ι Q star p) = _
    refine (ConcreteCategory.congr_hom (colimit.ι_desc (anchoredCocone G points) star) p).trans ?_
    have hp₁ : firstProjection.hom.app star p = a * b := by
      rw [← sectionPairIso_fst G points, Iso.inv_hom_id_apply]
    have hp₂ : secondProjection.hom.app star p = (0 : Fin 3) := by
      rw [← sectionPairIso_snd G points, Iso.inv_hom_id_apply]
    change points.obj.map (move ((pairIso.hom p).1⁻¹)) (pairIso.hom p).2 = _
    rw [sectionPairIso_fst, sectionPairIso_snd, hp₁, hp₂]
    change ((a * b)⁻¹ : G).symm (0 : Fin 3) = 1
    decide
  · let p := pairIso.inv (b * a, (0 : Fin 3))
    change colimit.desc Q (anchoredCocone G points) (colimit.ι Q star p) = _
    refine (ConcreteCategory.congr_hom (colimit.ι_desc (anchoredCocone G points) star) p).trans ?_
    have hp₁ : firstProjection.hom.app star p = b * a := by
      rw [← sectionPairIso_fst G points, Iso.inv_hom_id_apply]
    have hp₂ : secondProjection.hom.app star p = (0 : Fin 3) := by
      rw [← sectionPairIso_snd G points, Iso.inv_hom_id_apply]
    change points.obj.map (move ((pairIso.hom p).1⁻¹)) (pairIso.hom p).2 = _
    rw [sectionPairIso_fst, sectionPairIso_snd, hp₁, hp₂]
    change ((b * a)⁻¹ : G).symm (0 : Fin 3) = 2
    decide

private theorem anchored_fst : firstProjection.hom.app star anchored = (1 : G) := by
  rw [← sectionPairIso_fst G points, Iso.inv_hom_id_apply]

private theorem anchored_snd : secondProjection.hom.app star anchored = (2 : Fin 3) := by
  rw [← sectionPairIso_snd G points, Iso.inv_hom_id_apply]

-- Independently compute the translated representative of the inverse at the point `2`.
private theorem anchored_translate : Q.map (move (a * b)) anchored = pairIso.inv (a * b, 1) := by
  apply pairIso.toEquiv.injective
  change pairIso.hom (Q.map (move (a * b)) anchored) = pairIso.hom (pairIso.inv (a * b, 1))
  rw [Iso.inv_hom_id_apply]
  apply Prod.ext
  · rw [sectionPairIso_fst]
    have h := ConcreteCategory.congr_hom (firstProjection.hom.naturality (move (a * b))) anchored
    change firstProjection.hom.app star (Q.map (move (a * b)) anchored) =
      (show G from firstProjection.hom.app star anchored) * (a * b) at h
    exact h.trans ((congrArg (fun g : G ↦ g * (a * b)) anchored_fst).trans (one_mul _))
  · rw [sectionPairIso_snd]
    have h := ConcreteCategory.congr_hom (secondProjection.hom.naturality (move (a * b))) anchored
    change secondProjection.hom.app star (Q.map (move (a * b)) anchored) =
      points.obj.map (move (a * b)) (secondProjection.hom.app star anchored) at h
    rw [h, anchored_snd]
    change (a * b).symm (2 : Fin 3) = 1
    decide

example : (componentsEquiv G points).symm (2 : Fin 3) = gen (a * b) 1 := by
  have h := ConcreteCategory.congr_hom (colimit.w Q (move (a * b))) anchored
  change colimit.ι Q star (Q.map (move (a * b)) anchored) = colimit.ι Q star anchored at h
  rw [anchored_translate] at h
  exact (componentsEquiv_symm_apply G points (2 : Fin 3)).trans h.symm

end RegularTimesSheafTest
