/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.Shapes.IteratedCoequalizer
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Iterated quotients with nontrivial relations

Both coordinate relations identify a Boolean with its complement. The object
and relation summands are `Bool`, and the face maps are different functions.
The comparison preserves generators and the imposed complement relation.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits

namespace IteratedCoequalizerBoolTest

private abbrev target : PUnit × PUnit → Type := fun _ => Bool
private abbrev innerRelations : PUnit × (PUnit × PUnit) → Type := fun _ => Bool
private abbrev outerRelations : (PUnit × PUnit) × PUnit → Type := fun _ => Bool
private abbrev mixedRelations : (PUnit × PUnit) × (PUnit × PUnit) → Type := fun _ => Bool

private abbrev firstInner (p : PUnit × (PUnit × PUnit)) :
    innerRelations p ⟶ target (p.1, p.2.1) := 𝟙 Bool
private abbrev secondInner (p : PUnit × (PUnit × PUnit)) :
    innerRelations p ⟶ target (p.1, p.2.2) := TypeCat.ofHom Bool.not
private abbrev firstMixed (p : (PUnit × PUnit) × (PUnit × PUnit)) :
    mixedRelations p ⟶ outerRelations (p.1, p.2.1) := 𝟙 Bool
private abbrev secondMixed (p : (PUnit × PUnit) × (PUnit × PUnit)) :
    mixedRelations p ⟶ outerRelations (p.1, p.2.2) := TypeCat.ofHom Bool.not
private abbrev firstOuter (p : (PUnit × PUnit) × PUnit) :
    outerRelations p ⟶ target (p.1.1, p.2) := 𝟙 Bool
private abbrev secondOuter (p : (PUnit × PUnit) × PUnit) :
    outerRelations p ⟶ target (p.1.2, p.2) := TypeCat.ofHom Bool.not

private abbrev rowObjects (a : PUnit) : PUnit → Type := fun b => target (a, b)
private abbrev rowRelations (a : PUnit) : PUnit × PUnit → Type :=
  fun bb => innerRelations (a, bb)
private abbrev rowLeft (a : PUnit) : (∐ rowRelations a) ⟶ ∐ rowObjects a :=
  Sigma.desc fun bb => firstInner (a, bb) ≫ Sigma.ι (rowObjects a) bb.1
private abbrev rowRight (a : PUnit) : (∐ rowRelations a) ⟶ ∐ rowObjects a :=
  Sigma.desc fun bb => secondInner (a, bb) ≫ Sigma.ι (rowObjects a) bb.2
private abbrev rowQuotient (a : PUnit) := coequalizer (rowLeft a) (rowRight a)
private def rowGenerator (a b : PUnit) : target (a, b) ⟶ rowQuotient a :=
  Sigma.ι (rowObjects a) b ≫ coequalizer.π (rowLeft a) (rowRight a)

private theorem row_balance (a : PUnit) (bb : PUnit × PUnit) :
    firstInner (a, bb) ≫ rowGenerator a bb.1 =
      secondInner (a, bb) ≫ rowGenerator a bb.2 := by
  have h := congrArg (fun k => Sigma.ι (rowRelations a) bb ≫ k)
    (coequalizer.condition (rowLeft a) (rowRight a))
  simpa only [rowLeft, rowRight, rowGenerator, Category.assoc,
    Sigma.ι_comp_desc_assoc] using h

private theorem first_compatible (aa bb : PUnit × PUnit) :
    (firstMixed (aa, bb) ≫ firstOuter (aa, bb.1)) ≫ rowGenerator aa.1 bb.1 =
      (secondMixed (aa, bb) ≫ firstOuter (aa, bb.2)) ≫
        rowGenerator aa.1 bb.2 := by
  simpa only [firstMixed, firstOuter, secondMixed, Category.comp_id,
    Category.id_comp] using row_balance aa.1 bb

private theorem second_compatible (aa bb : PUnit × PUnit) :
    (firstMixed (aa, bb) ≫ secondOuter (aa, bb.1)) ≫ rowGenerator aa.2 bb.1 =
      (secondMixed (aa, bb) ≫ secondOuter (aa, bb.2)) ≫
        rowGenerator aa.2 bb.2 := by
  rcases aa with ⟨⟨⟩, ⟨⟩⟩
  rcases bb with ⟨⟨⟩, ⟨⟩⟩
  have h := row_balance PUnit.unit (PUnit.unit, PUnit.unit)
  have hFlip : (TypeCat.ofHom Bool.not : Bool ⟶ Bool) ≫ TypeCat.ofHom Bool.not =
      𝟙 Bool := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext b
    cases b <;> rfl
  simpa only [firstMixed, secondMixed, secondOuter, firstInner, secondInner,
    Category.id_comp, hFlip] using h.symm

private def comparison :=
  IteratedCoequalizer.fubiniIso target innerRelations firstInner secondInner
    outerRelations mixedRelations firstMixed secondMixed firstOuter secondOuter
    first_compatible second_compatible

example (p : PUnit × (PUnit × PUnit)) : ¬ Nonempty (IsInitial (innerRelations p)) := by
  rintro ⟨h⟩
  have hMaps := h.hom_ext
    (TypeCat.ofHom (fun _ : Bool => false)) (TypeCat.ofHom (fun _ : Bool => true))
  have hBool := congrArg (fun f : Bool ⟶ Bool => f false) hMaps
  cases hBool

example : firstInner (PUnit.unit, (PUnit.unit, PUnit.unit)) ≠
    secondInner (PUnit.unit, (PUnit.unit, PUnit.unit)) := by
  intro h
  have hBool := congrArg (fun f => f false) h
  cases hBool

example (a b : PUnit) : rowGenerator a b false = rowGenerator a b true := by
  have h := row_balance a (b, b)
  exact congrArg (fun f => f false) h

example (a b : PUnit) :=
  (IteratedCoequalizer.fubiniIso_generators target innerRelations firstInner secondInner
    outerRelations mixedRelations firstMixed secondMixed firstOuter secondOuter
    first_compatible second_compatible a b).1

example (a b : PUnit) :=
  (IteratedCoequalizer.fubiniIso_generators target innerRelations firstInner secondInner
    outerRelations mixedRelations firstMixed secondMixed firstOuter secondOuter
    first_compatible second_compatible a b).2

example : comparison.hom ≫ comparison.inv = 𝟙 _ := comparison.hom_inv_id
example : comparison.inv ≫ comparison.hom = 𝟙 _ := comparison.inv_hom_id

end IteratedCoequalizerBoolTest
