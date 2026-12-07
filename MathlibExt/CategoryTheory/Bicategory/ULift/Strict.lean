/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.ULift.Biequivalence
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Strictness of the actual independent bicategory universe lift

The given strict source identities, composition and coherence cells are
lifted through the actual independent object/one-cell/two-cell lift.
Strictness is relative to the explicitly supplied source bicategory.
Both source universes and all chosen strict equality isomorphisms remain.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

open CategoryTheory
open scoped Bicategory

private theorem lifted_eqToHom_down.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) :
    letI : Bicategory.{w, v} B := b
    letI : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
      universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    ∀ {a c : ULift.{uL} B} {f g : a ⟶ c} (p : f = g),
      (eqToHom p).down = eqToHom (congrArg (fun z => z.objDown.down) p) := by
  let : Bicategory.{w, v} B := b
  let : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  intro a c f g p
  cases p
  rfl

/-- The actual independent universe lift of a strict bicategory remains strict with the same lifted source data. -/
theorem universeLift_strict.{w, v, u, wL, vL, uL}
    (B : Type u) (b : Bicategory.{w, v} B) (s : @Bicategory.Strict B b) :
    let bL := universeLiftBicategory.{w, v, u, wL, vL, uL} B b
    @Bicategory.Strict (ULift.{uL} B) bL := by
  let : Bicategory.{w, v} B := b
  let : Bicategory.Strict B := s
  let : Bicategory.{max w wL, max v vL} (ULift.{uL} B) :=
    universeLiftBicategory.{w, v, u, wL, vL, uL} B b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a c f
    apply ULift.ext
    exact Bicategory.Strict.id_comp f.objDown.down
  · intro a c f
    apply ULift.ext
    exact Bicategory.Strict.comp_id f.objDown.down
  · intro a c d e f g h
    apply ULift.ext
    exact Bicategory.Strict.assoc f.objDown.down g.objDown.down h.objDown.down
  · intro a c f
    apply Iso.ext
    apply ULift.ext
    erw [eqToIso.hom, lifted_eqToHom_down]
    change (λ_ f.objDown.down).hom = eqToHom (Bicategory.Strict.id_comp f.objDown.down)
    rw [Bicategory.Strict.leftUnitor_eqToIso]
    rfl
  · intro a c f
    apply Iso.ext
    apply ULift.ext
    erw [eqToIso.hom, lifted_eqToHom_down]
    change (ρ_ f.objDown.down).hom = eqToHom (Bicategory.Strict.comp_id f.objDown.down)
    rw [Bicategory.Strict.rightUnitor_eqToIso]
    rfl
  · intro a c d e f g h
    apply Iso.ext
    apply ULift.ext
    erw [eqToIso.hom, lifted_eqToHom_down]
    change (α_ f.objDown.down g.objDown.down h.objDown.down).hom =
      eqToHom (Bicategory.Strict.assoc f.objDown.down g.objDown.down h.objDown.down)
    rw [Bicategory.Strict.associator_eqToIso]
    rfl

end CategoryTheory.Bicategory
