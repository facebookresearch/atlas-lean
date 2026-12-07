/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.PiZeroConnectedCofan
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Two component fibers and their induced coproduct on pi-zero

The constant simplicial set on Bool has two distinct component labels. A label detector
is defined from the actual edge relation. The component inclusions preserve their labels,
and their genuine coproduct cofan induces a colimiting cofan on pi-zero. A cofan that sends
both fibers to the false component is not colimiting.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace ComponentCofanBoolTests

private abbrev X : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj Bool
private def label : SSet.π₀ X → Bool :=
  SSet.π₀.lift (fun x : X _⦋0⦌ => x) (fun _ _ e => e.src_eq.symm.trans e.tgt_eq)
private def cfalse : SSet.π₀ X := SSet.π₀.mk false
private def ctrue : SSet.π₀ X := SSet.π₀.mk true

private lemma label_mk (x : Bool) : label (SSet.π₀.mk (X := X) x) = x :=
  SSet.π₀.lift_mk (X := X) _ _ x

private lemma labels_ne : cfalse ≠ ctrue := by
  intro h
  have hb := congrArg label h
  change false = true at hb
  exact (by decide : false ≠ true) hb

private abbrev falseComponent : SSet.{0} := SSet.π₀.component cfalse
private abbrev trueComponent : SSet.{0} := SSet.π₀.component ctrue
private def falsePoint : falseComponent _⦋0⦌ := ⟨false, rfl⟩
private def truePoint : trueComponent _⦋0⦌ := ⟨true, rfl⟩

example : cfalse ≠ ctrue := labels_ne

example : false ∈ (SSet.π₀.component cfalse).obj (op ⦋0⦌) := rfl

example : false ∉ (SSet.π₀.component ctrue).obj (op ⦋0⦌) := by
  intro h
  exact labels_ne (show cfalse = ctrue from h)

example : SSet.IsConnected falseComponent := inferInstance
example : SSet.IsConnected trueComponent := inferInstance

example : label (SSet.mapπ₀ (SSet.π₀.component cfalse).ι
    (SSet.π₀.mk falsePoint)) = false := by
  rw [SSet.mapπ₀_mk]
  exact label_mk false

example : label (SSet.mapπ₀ (SSet.π₀.component ctrue).ι
    (SSet.π₀.mk truePoint)) = true := by
  rw [SSet.mapπ₀_mk]
  exact label_mk true

example : IsColimit (SSet.π₀Functor.mapCocone (SSet.π₀.cofan X)) :=
  SSet.π₀.isColimitMapCoconeOfIsColimitOfConnected
    (fun c : SSet.π₀ X => (SSet.π₀.component c : SSet))
    (SSet.π₀.cofan X) (SSet.π₀.isColimitCofan X)

private def collapsedCofan : Cofan (fun c : SSet.π₀ X =>
    SSet.π₀ (SSet.π₀.component c : SSet)) :=
  Cofan.mk (SSet.π₀ X) (fun _ => ↾fun _ => cfalse)

example : ¬ Nonempty (IsColimit collapsedCofan) := by
  rintro ⟨hc⟩
  obtain ⟨⟨c⟩, z, hz⟩ := Types.jointly_surjective_of_isColimit hc ctrue
  exact labels_ne (show cfalse = ctrue from hz)

end ComponentCofanBoolTests
