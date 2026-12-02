/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeUniversalProperty
import MathlibExt.AlgebraicTopology.SimplicialCategory.StrictCategory

/-!
# The quiver underlying a two-object suspension

The suspension quiver has distinct objects left and right, with K as its sole generating Hom and
empty generating Homs elsewhere. Its free enriched category has no generating arrow from right
or to left. Every forward path consists of a single generator, and every path to left starts at
left.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.CoherentRealization.HomSuspensionGenerators
open SimplicialEnrichment SimplicialQuiver

/-- The lifted two-element type of suspension object labels. -/
abbrev Objects := ULift.{u} (Fin 2)

/-- The left object of the suspension quiver. -/
def left : Objects.{u} := ULift.up 0

/-- The right object of the suspension quiver. -/
def right : Objects.{u} := ULift.up 1

/-- The two suspension object labels are distinct. -/
theorem left_ne_right : left.{u} ≠ right := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)

/-- The empty simplicial set. -/
abbrev empty : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{u + 1}

/-- The simplicial quiver with K from left to right and empty Homs at every other pair. -/
def quiver (K : SSet.{u}) : SimplicialQuiver.Data Objects.{u} where
  Hom a b := if a = left ∧ b = right then K else empty.{u}

/-- The generating forward Hom of the suspension quiver is K. -/
theorem quiver_forward (K : SSet.{u}) : (quiver K).Hom left right = K := by
  simp only [quiver, and_self, ite_true]

/-- If (a, b) is not (left, right), its generating Hom is empty. -/
theorem quiver_other (K : SSet.{u}) (a b : Objects.{u}) (h : ¬(a = left ∧ b = right)) :
    (quiver K).Hom a b = empty.{u} := by
  simp only [quiver, ite_eq_right h]

/-- The free simplicially enriched category on the suspension quiver of K. -/
def carrier (K : SSet.{u}) : Carrier.{u} :=
  SimplicialQuiver.free (quiver K)

/-- Every generating simplex has source left and target right. -/
theorem generator_endpoints (K : SSet.{u}) {n : SimplexCategoryᵒᵖ} {a b : Objects.{u}}
    (x : ((quiver K).Hom a b).obj n) : a = left ∧ b = right := by
  classical
  by_contra h
  have hK := quiver_other K a b h
  have hEmpty : IsEmpty (((quiver K).Hom a b).obj n) := by
    rw [hK]
    change IsEmpty PEmpty.{u + 1}
    infer_instance
  exact hEmpty.false x

/-- There is no generating simplex with source right. -/
theorem no_generator_from_right (K : SSet.{u}) {n : SimplexCategoryᵒᵖ} {b : Objects.{u}}
    (x : ((quiver K).Hom right b).obj n) : False :=
  left_ne_right (generator_endpoints K x).1.symm

/-- There is no generating simplex with target left. -/
theorem no_generator_to_left (K : SSet.{u}) {n : SimplexCategoryᵒᵖ} {a : Objects.{u}}
    (x : ((quiver K).Hom a left).obj n) : False :=
  left_ne_right (generator_endpoints K x).2

/-- A path with target left has source left. -/
theorem path_to_left (K : SSet.{u}) {n : SimplexCategoryᵒᵖ} {a : Objects.{u}}
    (p : SimplicialQuiver.Path (quiver K) n a left) : a = left := by
  let _ : Quiver Objects.{u} := SimplicialQuiver.quiverAt (quiver K) n
  cases p with
  | nil => rfl
  | cons p x => exact False.elim (no_generator_to_left K x)

/-- Every path from left to left is the empty identity path. -/
theorem path_left_left (K : SSet.{u}) {n : SimplexCategoryᵒᵖ}
    (p : SimplicialQuiver.Path (quiver K) n left left) : p = @Quiver.Path.nil Objects.{u}
      (SimplicialQuiver.quiverAt (quiver K) n) left := by
  let _ : Quiver Objects.{u} := SimplicialQuiver.quiverAt (quiver K) n
  cases p with
  | nil => rfl
  | cons p x => exact False.elim (no_generator_to_left K x)

/-- Every path from left to right consists of a single generating simplex of K. -/
theorem path_forward (K : SSet.{u}) {n : SimplexCategoryᵒᵖ}
    (p : SimplicialQuiver.Path (quiver K) n left right) :
    ∃ x : ((quiver K).Hom left right).obj n, p = @Quiver.Hom.toPath Objects.{u}
      (SimplicialQuiver.quiverAt
      (quiver K) n) left right x := by
  let _ : Quiver Objects.{u} := SimplicialQuiver.quiverAt (quiver K) n
  cases p with
  | @cons b c p x =>
    obtain ⟨hb, hc⟩ := generator_endpoints K x
    subst b
    have hp := path_left_left K p
    exact ⟨x, by rw [hp]; rfl⟩

end CategoryTheory.CoherentRealization.HomSuspensionGenerators
