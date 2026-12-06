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
