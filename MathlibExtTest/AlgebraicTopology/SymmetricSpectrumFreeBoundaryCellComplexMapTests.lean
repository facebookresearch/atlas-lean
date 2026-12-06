/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumFreeBoundaryCellComplex

/-!
# Tests: transporting the two-step cell complex along a map of base spectra

A map `h : X₀ ⟶ X₀'` carries the chosen two-step history with attaching maps `g₁`, `g₂` to the
chosen history with attaching maps `g₁ ≫ h` and `g₂ ≫ u₁`, where `u₁` and `u₂` are the induced maps
of chosen pushouts (Mathlib's `pushout.map`). Together with `h` they form a map between the
composable arrows of the two relative cell complexes over `Fin 3`. The labels, cell families,
coproduct maps and cell index maps of both attachment clauses are unchanged; the transported clauses
have top maps `g₁ ≫ h` and `g₂ ≫ u₁`; each right leg and each target cofan leg is carried to the
corresponding leg, both for the unwrapped clauses and for the clauses stored in the complexes; and
the root arrow is transported, `root ≫ u₂ = h ≫ root'`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MathlibExt.SpectraSource Simplicial HomotopicalAlgebra
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize

section General

variable {ι₁ ι₂ : Type} (n₁ m₁ : ι₁ → ℕ) (n₂ m₂ : ι₂ → ℕ) {X₀ X₀' : SymmetricSpectrum}
  (g₁ : (∐ fun i => boundarySource (n₁ i) (m₁ i)) ⟶ X₀)
  (g₂ : (∐ fun i => boundarySource (n₂ i) (m₂ i)) ⟶ stage₁ n₁ m₁ g₁) (h : X₀ ⟶ X₀')

/-- The first stage map, induced by `h`. -/
abbrev u₁ : stage₁ n₁ m₁ g₁ ⟶ stage₁ n₁ m₁ (g₁ ≫ h) :=
  pushout.map g₁ (batchMap n₁ m₁) (g₁ ≫ h) (batchMap n₁ m₁) h (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- The second stage map, induced by `u₁`. -/
abbrev u₂ : stage₂ n₁ m₁ n₂ m₂ g₁ g₂ ⟶ stage₂ n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) :=
  pushout.map g₂ (batchMap n₂ m₂) (g₂ ≫ u₁ n₁ m₁ g₁ h) (batchMap n₂ m₂) (u₁ n₁ m₁ g₁ h) (𝟙 _)
    (𝟙 _) (by simp) (by simp)

/-- **The map of composable arrows** of the two complexes, with components `h`, `u₁`, `u₂`. -/
def historyMap :
    historyArrows n₁ m₁ n₂ m₂ g₁ g₂ ⟶
      historyArrows n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) :=
  ComposableArrows.homMk₂ h (u₁ n₁ m₁ g₁ h) (u₂ n₁ m₁ n₂ m₂ g₁ g₂ h)
    (pushout.inl_desc _ _ _) (pushout.inl_desc _ _ _)

/-- The root arrow is transported. -/
theorem root_transport :
    connecting n₁ m₁ n₂ m₂ g₁ g₂ ≫ u₂ n₁ m₁ n₂ m₂ g₁ g₂ h =
      h ≫ connecting n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) := by
  rw [connecting, Category.assoc, pushout.inl_desc, ← Category.assoc, pushout.inl_desc,
    Category.assoc]

/-- The transported clauses keep the labels, coproduct maps and cell index maps, and their top
maps are the transported attaching maps. -/
example (j : Fin 3) :
    (attach₁ n₁ m₁ n₂ m₂ (g₁ ≫ h) j).π = Sum.inl ∧
      (attach₁ n₁ m₁ n₂ m₂ (g₁ ≫ h) j).m = batchMap n₁ m₁ ∧
      (attach₁ n₁ m₁ n₂ m₂ (g₁ ≫ h) j).g₁ = g₁ ≫ h :=
  ⟨rfl, rfl, rfl⟩
example (j : Fin 3) :
    (attach₂ n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) j).π = Sum.inr ∧
      (attach₂ n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) j).m = batchMap n₂ m₂ ∧
      (attach₂ n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) j).g₁ = g₂ ≫ u₁ n₁ m₁ g₁ h :=
  ⟨rfl, rfl, rfl⟩

/-- Each right leg is carried to the transported right leg. -/
theorem attach₁_g₂_transport (j : Fin 3) :
    (attach₁ n₁ m₁ n₂ m₂ g₁ j).g₂ ≫ u₁ n₁ m₁ g₁ h = (attach₁ n₁ m₁ n₂ m₂ (g₁ ≫ h) j).g₂ := by
  change pushout.inr _ _ ≫ u₁ n₁ m₁ g₁ h = pushout.inr _ _
  rw [pushout.inr_desc, Category.id_comp]

theorem attach₂_g₂_transport (j : Fin 3) :
    (attach₂ n₁ m₁ n₂ m₂ g₁ g₂ j).g₂ ≫ u₂ n₁ m₁ n₂ m₂ g₁ g₂ h =
      (attach₂ n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) j).g₂ := by
  change pushout.inr _ _ ≫ u₂ n₁ m₁ n₂ m₂ g₁ g₂ h = pushout.inr _ _
  rw [pushout.inr_desc, Category.id_comp]

/-- Each target cofan leg of each clause is carried to the transported leg. -/
theorem attach₁_leg_transport (j : Fin 3) (i : ι₁) :
    (attach₁ n₁ m₁ n₂ m₂ g₁ j).cofan₂.inj i ≫ (attach₁ n₁ m₁ n₂ m₂ g₁ j).g₂ ≫
        u₁ n₁ m₁ g₁ h =
      (attach₁ n₁ m₁ n₂ m₂ (g₁ ≫ h) j).cofan₂.inj i ≫
        (attach₁ n₁ m₁ n₂ m₂ (g₁ ≫ h) j).g₂ := by
  rw [attach₁_g₂_transport]
  rfl

theorem attach₂_leg_transport (j : Fin 3) (i : ι₂) :
    (attach₂ n₁ m₁ n₂ m₂ g₁ g₂ j).cofan₂.inj i ≫ (attach₂ n₁ m₁ n₂ m₂ g₁ g₂ j).g₂ ≫
        u₂ n₁ m₁ n₂ m₂ g₁ g₂ h =
      (attach₂ n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) j).cofan₂.inj i ≫
        (attach₂ n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h) j).g₂ := by
  rw [attach₂_g₂_transport]
  rfl

/-- The clauses stored in the complex, after the successor arrow isomorphism, have the right legs of
the unwrapped clauses. -/
theorem stored₁_g₂ (h0 : ¬ IsMax (0 : Fin 3)) :
    ((twoStepCellComplex n₁ m₁ n₂ m₂ g₁ g₂).attachCells 0 h0).g₂ =
      (attach₁ n₁ m₁ n₂ m₂ g₁ 0).g₂ := by
  change (attach₁ n₁ m₁ n₂ m₂ g₁ _).g₂ ≫ _ = _
  exact Category.comp_id _

theorem stored₂_g₂ (h1 : ¬ IsMax (1 : Fin 3)) :
    ((twoStepCellComplex n₁ m₁ n₂ m₂ g₁ g₂).attachCells 1 h1).g₂ =
      (attach₂ n₁ m₁ n₂ m₂ g₁ g₂ 1).g₂ := by
  change (attach₂ n₁ m₁ n₂ m₂ g₁ g₂ _).g₂ ≫ _ = _
  exact Category.comp_id _

/-- **Both stored clauses are transported.** The right leg of each clause stored in the complex is
carried to the right leg of the corresponding stored clause of the transported complex. -/
theorem stored₁_g₂_transport (h0 : ¬ IsMax (0 : Fin 3)) :
    ((twoStepCellComplex n₁ m₁ n₂ m₂ g₁ g₂).attachCells 0 h0).g₂ ≫ u₁ n₁ m₁ g₁ h =
      ((twoStepCellComplex n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h)).attachCells 0 h0).g₂ := by
  rw [stored₁_g₂, stored₁_g₂]
  exact attach₁_g₂_transport n₁ m₁ n₂ m₂ g₁ h 0

theorem stored₂_g₂_transport (h1 : ¬ IsMax (1 : Fin 3)) :
    ((twoStepCellComplex n₁ m₁ n₂ m₂ g₁ g₂).attachCells 1 h1).g₂ ≫ u₂ n₁ m₁ n₂ m₂ g₁ g₂ h =
      ((twoStepCellComplex n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h)).attachCells 1 h1).g₂ := by
  rw [stored₂_g₂, stored₂_g₂]
  exact attach₂_g₂_transport n₁ m₁ n₂ m₂ g₁ g₂ h 1

/-- The stored clauses of the transported complex keep the labels and coproduct maps. -/
example (h0 : ¬ IsMax (0 : Fin 3)) :
    ((twoStepCellComplex n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h)).attachCells 0 h0).π =
        Sum.inl ∧
      ((twoStepCellComplex n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h)).attachCells 0 h0).m =
        batchMap n₁ m₁ :=
  ⟨rfl, rfl⟩
example (h1 : ¬ IsMax (1 : Fin 3)) :
    ((twoStepCellComplex n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h)).attachCells 1 h1).π =
        Sum.inr ∧
      ((twoStepCellComplex n₁ m₁ n₂ m₂ (g₁ ≫ h) (g₂ ≫ u₁ n₁ m₁ g₁ h)).attachCells 1 h1).m =
        batchMap n₂ m₂ :=
  ⟨rfl, rfl⟩

end General

section Fixture

/-- Batch `1`: `true ↦ (1, 2)`, `false ↦ (2, 1)`. Batch `2`: `true ↦ (1, 1)`, `false ↦ (3, 2)`. -/
def lvl₁ : Bool → ℕ := fun b => if b then 1 else 2
def dim₁ : Bool → ℕ := fun b => if b then 2 else 1
def lvl₂ : Bool → ℕ := fun b => if b then 1 else 3
def dim₂ : Bool → ℕ := fun b => if b then 1 else 2

/-! The base map `h` is the chosen pushout leg `pushout.inl g₀ (batchMap lvl₂ dim₂)` attaching a
batch `2` along `g₀`; no isomorphism or nonidentity property of `h` is asserted. -/

variable {X₀ : SymmetricSpectrum} (g₁ : (∐ fun b => boundarySource (lvl₁ b) (dim₁ b)) ⟶ X₀)
  (g₂ : (∐ fun b => boundarySource (lvl₂ b) (dim₂ b)) ⟶ stage₁ lvl₁ dim₁ g₁)
  (g₀ : (∐ fun b => boundarySource (lvl₂ b) (dim₂ b)) ⟶ X₀)

example := historyMap lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ (pushout.inl g₀ (batchMap lvl₂ dim₂))
example := root_transport lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ (pushout.inl g₀ (batchMap lvl₂ dim₂))
example := attach₁_leg_transport lvl₁ dim₁ lvl₂ dim₂ g₁ (pushout.inl g₀ (batchMap lvl₂ dim₂)) 0
  true
example := attach₁_leg_transport lvl₁ dim₁ lvl₂ dim₂ g₁ (pushout.inl g₀ (batchMap lvl₂ dim₂)) 0
  false
example := attach₂_leg_transport lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ (pushout.inl g₀ (batchMap lvl₂ dim₂))
  1 true
example := attach₂_leg_transport lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ (pushout.inl g₀ (batchMap lvl₂ dim₂))
  1 false
example (h0 : ¬ IsMax (0 : Fin 3)) :=
  stored₁_g₂_transport lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ (pushout.inl g₀ (batchMap lvl₂ dim₂)) h0
example (h1 : ¬ IsMax (1 : Fin 3)) :=
  stored₂_g₂_transport lvl₁ dim₁ lvl₂ dim₂ g₁ g₂ (pushout.inl g₀ (batchMap lvl₂ dim₂)) h1

/-- Both complexes exist over the same cell family. -/
example := twoStepCellComplex lvl₁ dim₁ lvl₂ dim₂ g₁ g₂
example := twoStepCellComplex lvl₁ dim₁ lvl₂ dim₂ (g₁ ≫ pushout.inl g₀ (batchMap lvl₂ dim₂))
  (g₂ ≫ u₁ lvl₁ dim₁ g₁ (pushout.inl g₀ (batchMap lvl₂ dim₂)))

end Fixture
