/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.FirstHornBatch
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Attaching a second horn at a specified new vertex

The first probe extends by a constant edge when the second horn is attached
at the endpoint of occurrence zero.
-/

public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits FirstHornBatch
open scoped Simplicial

namespace SecondHornPushout

private def collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))

private abbrev hornVertex : Δ[0] ⟶ Horn := SSet.horn.ι (0 : Fin 2) 1 (by decide)

private theorem hornVertex_inclusion : hornVertex ≫ hornInclusion = q₀ :=
  SSet.horn.ι_ι (0 : Fin 2) 1 (by decide)

private theorem collapse_atVertex : q₀ ≫ collapse = 𝟙 (Δ[0] : SSet.{0}) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.obj₀Equiv.injective
  have onlyOne (left right : Fin 1) : left = right := by
    fin_cases left
    fin_cases right
    rfl
  exact onlyOne _ _

private theorem endpoints_ne : q₀ ≠ q₁ := by
  intro same
  have vertex_eq := congrArg (fun map : (Δ[0] : SSet.{0}) ⟶ Δ[1] =>
    SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv map)) same
  have zero_eq_one : (0 : Fin 2) = 1 := by
    simpa only [q₀, q₁, SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_zero_eq_const,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using vertex_eq
  exact (show (0 : Fin 2) ≠ 1 by decide) zero_eq_one

private def attachAt (vertex : Δ[0] ⟶ X₁) : Horn ⟶ X₁ :=
  hornInclusion ≫ collapse ≫ vertex

private theorem attachAt_vertex (vertex : Δ[0] ⟶ X₁) :
    hornVertex ≫ attachAt vertex = vertex := by
  simp only [attachAt, ← Category.assoc, hornVertex_inclusion, collapse_atVertex,
    Category.id_comp]

/-- The actual horn attaching map at the first batch's new endpoint `y`. -/
def attachAtY : Horn ⟶ X₁ := attachAt y

/-- The attaching map is the horn collapse followed by the named endpoint `y`. -/
theorem attachAtY_eq :
    attachAtY = hornInclusion ≫
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : Δ[1] ⟶ Δ[0]) ≫ y := by
  unfold attachAtY attachAt collapse
  rfl

/-- The chosen pushout for the second attachment. -/
abbrev X₂ := pushout attachAtY hornInclusion

/-- The transition from the chosen first batch to the second pushout. -/
def advance : X₁ ⟶ X₂ := pushout.inl attachAtY hornInclusion

/-- The characteristic edge of the second attachment. -/
def lateCell : Δ[1] ⟶ X₂ := pushout.inr attachAtY hornInclusion

private theorem secondPushout_condition :
    attachAtY ≫ advance = hornInclusion ≫ lateCell :=
  pushout.condition (f := attachAtY) (g := hornInclusion)

/-- The attaching map and characteristic edge satisfy the actual pushout square. -/
theorem attachAtY_pushout : attachAtY ≫ advance = hornInclusion ≫ lateCell :=
  secondPushout_condition

/-- The included endpoint of the new edge is the image of the actual `y`. -/
theorem lateCell_atY : q₀ ≫ lateCell = y ≫ advance := by
  calc
    q₀ ≫ lateCell = hornVertex ≫ (hornInclusion ≫ lateCell) := by
      rw [← Category.assoc, hornVertex_inclusion]
    _ = hornVertex ≫ (attachAtY ≫ advance) :=
      congrArg (fun leg : Horn ⟶ X₂ => hornVertex ≫ leg) secondPushout_condition.symm
    _ = y ≫ advance := by rw [← Category.assoc, attachAtY, attachAt_vertex]

/-- The value of the extended probe on the new edge. -/
def probeEdge : (Δ[1] : SSet.{0}) ⟶ Δ[1] := collapse ≫ q₁

private theorem probe_agrees_atY : attachAtY ≫ probe₀ = hornInclusion ≫ probeEdge := by
  simp only [attachAtY, attachAt, probeEdge, Category.assoc, probe₀_vertices.2.1]

/-- Extend the actual first probe along the second chosen pushout. -/
def probe₀plus : X₂ ⟶ Δ[1] := pushout.desc probe₀ probeEdge probe_agrees_atY

/-- The extension agrees with the first probe and with the prescribed edge map. -/
theorem probe₀plus_legs :
    advance ≫ probe₀plus = probe₀ ∧ lateCell ≫ probe₀plus = probeEdge :=
  ⟨pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

/-- The images of the old vertices have the same values under the extended probe. -/
theorem probe₀plus_vertices :
    (x ≫ advance) ≫ probe₀plus = q₀ ∧
      (y ≫ advance) ≫ probe₀plus = q₁ ∧ (z ≫ advance) ≫ probe₀plus = q₀ := by
  simpa only [Category.assoc, probe₀plus_legs.1] using probe₀_vertices

private theorem probe_rejects (vertex : Δ[0] ⟶ X₁) (atZero : vertex ≫ probe₀ = q₀) :
    attachAt vertex ≫ probe₀ ≠ hornInclusion ≫ probeEdge := by
  intro agrees
  have atVertex := congrArg (fun leg : Horn ⟶ Δ[1] => hornVertex ≫ leg) agrees
  apply endpoints_ne
  simpa only [probeEdge, ← Category.assoc, attachAt_vertex, hornVertex_inclusion,
    collapse_atVertex, Category.id_comp, atZero] using atVertex

/-- The same probe and edge maps would not glue at either of the other old vertices. -/
private theorem probe_rejects_other_vertices :
    (attachAt x ≫ probe₀ ≠ hornInclusion ≫ probeEdge) ∧
      (attachAt z ≫ probe₀ ≠ hornInclusion ≫ probeEdge) :=
  ⟨probe_rejects x probe₀_vertices.1, probe_rejects z probe₀_vertices.2.2⟩

/-- The two actual pushout transitions, in order. -/
abbrev twoSteps : ComposableArrows SSet.{0} 2 := ComposableArrows.mk₂ x advance

private abbrev probeSteps : ComposableArrows SSet.{0} 2 :=
  ComposableArrows.mk₂ q₀ (𝟙 (Δ[1] : SSet.{0}))

/-- The two consecutive maps and their actual composite. -/
theorem twoSteps_maps :
    twoSteps.map' 0 1 = x ∧ twoSteps.map' 1 2 = advance ∧
      twoSteps.map' 0 2 = x ≫ advance := by
  have first : twoSteps.map' 0 1 = x := by dsimp [twoSteps]
  have second : twoSteps.map' 1 2 = advance := by dsimp [twoSteps]
  refine ⟨first, second, ?_⟩
  calc
    twoSteps.map' 0 2 = twoSteps.map' 0 1 ≫ twoSteps.map' 1 2 :=
      twoSteps.map'_comp 0 1 2
    _ = x ≫ advance := congrArg₂ (fun f g => f ≫ g) first second

private def probeComparison : twoSteps ⟶ probeSteps :=
  ComposableArrows.homMk₂ (𝟙 (Δ[0] : SSet.{0})) probe₀ probe₀plus
    (by
      change x ≫ probe₀ = (𝟙 (Δ[0] : SSet.{0})) ≫ q₀
      rw [Category.id_comp, probe₀_vertices.1])
    (by
      change advance ≫ probe₀plus = probe₀ ≫ (𝟙 (Δ[1] : SSet.{0}))
      rw [Category.comp_id, probe₀plus_legs.1])

/-- The diagram comparison uses the same probes at the two pushouts. -/
private theorem probeComparison_components :
    probeComparison.app 0 = 𝟙 (Δ[0] : SSet.{0}) ∧ probeComparison.app 1 = probe₀ ∧
      probeComparison.app 2 = probe₀plus := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [probeComparison, ComposableArrows.homMk₂_app_zero]
  · simp only [probeComparison, ComposableArrows.homMk₂_app_one]
  · simp only [probeComparison, ComposableArrows.homMk₂_app_two]

end SecondHornPushout
