/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.ConnectedComponentsRegularProduct
import Mathlib.Data.ZMod.Basic

/-! Two different orbits of the square of the regular two-element group sheaf. -/

open CategoryTheory Limits Opposite CategoryTheory.Sheaf.RegularSquare

noncomputable section

private abbrev G := Multiplicative (ZMod 2)
private abbrev ε : G := Multiplicative.ofAdd 1
private abbrev star := op (SingleObj.star G)
private abbrev Q := (square G).obj

private lemma epsilon_ne_one : ε ≠ (1 : G) := by decide

private lemma same_orbit : colimit.ι Q star (ε, ε) = colimit.ι Q star (1, 1) := by
  let f : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from ε).op
  have h := ConcreteCategory.congr_hom (colimit.w Q f) ((1, 1) : G × G)
  change colimit.ι Q star (1 * ε, 1 * ε) = _ at h
  simpa only [one_mul] using h

private lemma diagonal_value :
    colimit.desc Q (orbitCocone G) (colimit.ι Q star (ε, ε)) = (1 : G) := by
  have h := ConcreteCategory.congr_hom (colimit.ι_desc (orbitCocone G) star) ((ε, ε) : G × G)
  exact h.trans (mul_inv_cancel ε)

private lemma off_diagonal_value :
    colimit.desc Q (orbitCocone G) (colimit.ι Q star (ε, 1)) = ε := by
  have h := ConcreteCategory.congr_hom (colimit.ι_desc (orbitCocone G) star) ((ε, 1) : G × G)
  exact h.trans (by change ε * (1 : G)⁻¹ = ε; simp)

-- The explicit descent separates the two actual cocone generators.
example : colimit.ι Q star (ε, ε) ≠ colimit.ι Q star (ε, 1) := by
  intro h
  have hv := congrArg (fun x ↦ colimit.desc Q (orbitCocone G) x) h
  exact epsilon_ne_one (off_diagonal_value.symm.trans (hv.symm.trans diagonal_value))

example : colimit.ι Q star (ε, ε) = colimit.ι Q star (1, 1) := same_orbit

-- Both projections are the native product legs, including on the off-diagonal generator.
example : (fst G).hom.app star ((ε, 1) : G × G) = ε ∧
    (snd G).hom.app star ((ε, 1) : G × G) = (1 : G) := ⟨rfl, rfl⟩

private abbrev components := CategoryTheory.Sheaf.colimUnderlyingPresheaf.{0, 0, 0}
  (⊥ : GrothendieckTopology (SingleObj G))

example :
    prod.lift (components.map (fst G)) (components.map (snd G)) (colimit.ι Q star (ε, 1)) =
      prod.lift (components.map (fst G)) (components.map (snd G)) (colimit.ι Q star (ε, ε)) := by
  have := regular_components_subsingleton G
  have : Subsingleton ((components.obj (regular G)) ⨯ (components.obj (regular G))) :=
    (Types.binaryProductIso _ _).toEquiv.injective.subsingleton
  exact Subsingleton.elim _ _

example : IsLimit (BinaryFan.mk (fst G) (snd G)) := squareIsProduct G

private abbrev regularPresheaf := (regular G).obj
private abbrev regularClass (g : G) := colimit.ι regularPresheaf star g
private abbrev comparison := prod.lift (components.map (fst G)) (components.map (snd G))
private abbrev firstLeg : components.obj (regular G) ⨯ components.obj (regular G) ⟶
    components.obj (regular G) := prod.fst
private abbrev secondLeg : components.obj (regular G) ⨯ components.obj (regular G) ⟶
    components.obj (regular G) := prod.snd

private lemma comparison_first (a b : G) :
    firstLeg (comparison (colimit.ι Q star (a, b))) = regularClass a := by
  calc
    _ = components.map (fst G) (colimit.ι Q star (a, b)) :=
      ConcreteCategory.congr_hom (prod.lift_fst (components.map (fst G))
        (components.map (snd G))) ((colimit.ι Q star) (a, b))
    _ = _ := ConcreteCategory.congr_hom (ι_colimMap (fst G).hom star) ((a, b) : G × G)

private lemma comparison_second (a b : G) :
    secondLeg (comparison (colimit.ι Q star (a, b))) = regularClass b := by
  calc
    _ = components.map (snd G) (colimit.ι Q star (a, b)) :=
      ConcreteCategory.congr_hom (prod.lift_snd (components.map (fst G))
        (components.map (snd G))) ((colimit.ι Q star) (a, b))
    _ = _ := ConcreteCategory.congr_hom (ι_colimMap (snd G).hom star) ((a, b) : G × G)

private abbrev diagonal := colimit.ι Q star (ε, ε)
private abbrev offDiagonal := colimit.ι Q star (ε, 1)

-- Compute each leg on each generator before identifying any regular classes.
example : firstLeg (comparison diagonal) = regularClass ε ∧
    secondLeg (comparison diagonal) = regularClass ε ∧
    firstLeg (comparison offDiagonal) = regularClass ε ∧
    secondLeg (comparison offDiagonal) = regularClass (1 : G) :=
  ⟨comparison_first ε ε, comparison_second ε ε, comparison_first ε 1, comparison_second ε 1⟩

private lemma regular_epsilon_eq_one : regularClass ε = regularClass (1 : G) := by
  let translate : star ⟶ star := (show SingleObj.star G ⟶ SingleObj.star G from ε).op
  have h := ConcreteCategory.congr_hom (colimit.w regularPresheaf translate) (1 : G)
  change regularClass ((1 : G) * ε) = regularClass (1 : G) at h
  simpa only [one_mul] using h

example : comparison diagonal = comparison offDiagonal := by
  let a : PUnit ⟶ _ := ↾fun _ ↦ comparison diagonal
  let b : PUnit ⟶ _ := ↾fun _ ↦ comparison offDiagonal
  have hab : a = b := by
    apply prod.hom_ext
    · apply ConcreteCategory.hom_ext
      intro _
      exact (comparison_first ε ε).trans (comparison_first ε 1).symm
    · apply ConcreteCategory.hom_ext
      intro _
      exact (comparison_second ε ε).trans
        (regular_epsilon_eq_one.trans (comparison_second ε 1).symm)
  exact ConcreteCategory.congr_hom hab PUnit.unit
