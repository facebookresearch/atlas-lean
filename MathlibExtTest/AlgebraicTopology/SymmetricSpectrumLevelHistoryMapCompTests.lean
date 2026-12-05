/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.SymmetricSpectrumLevelEvaluation

/-!
# Consumer: composition of induced maps of attachment histories, at a level

The induced map of a chosen attachment along a base map `h` is Mathlib's `pushout.map` of the spans
`(g, φ)` and `(g ≫ h, φ)` with components `h, 𝟙, 𝟙`. Two such maps along `h` and `h'` compose,
by Mathlib's `pushout.map_comp`, to the induced map along `h ≫ h'` into the chosen pushout of
`((g ≫ h) ≫ h', φ)`. At every level, through the level-evaluation module, each
attaching leg of each map and of the composite is checked separately, and all three attaching
squares are level pushouts. The identity span map is the identity (`pushout.map_id`), while the
fixture uses nonidentity attachment legs `h` and `h'`. No lifting property or model structure is
used.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MathlibExt.SpectraSource Simplicial
open MathlibExt.SpectraSource.SymmetricSpectrum.LevelEvaluation

attribute [local instance] symmetricSpectrum_hasColimitsOfSize levelEvaluation_preservesColimits

/-- The literal free boundary generator and the coproduct map of a labelled batch. -/
abbrev gen (n m : ℕ) : boundarySource n m ⟶ boundaryTarget n m :=
  (PointedSSet.addBasepoint ⋙ SymmetricSpectrum.free n).map (SSet.boundary m).ι

abbrev batch {ι : Type} (n m : ι → ℕ) :
    (∐ fun i => boundarySource (n i) (m i)) ⟶ ∐ fun i => boundaryTarget (n i) (m i) :=
  Limits.Sigma.map fun i => gen (n i) (m i)

/-- The induced map of chosen attachments along `h`: Mathlib's `pushout.map`. -/
abbrev hmap {ι : Type} (n m : ι → ℕ) {X X' : SymmetricSpectrum}
    (g : (∐ fun i => boundarySource (n i) (m i)) ⟶ X) (h : X ⟶ X') :
    pushout g (batch n m) ⟶ pushout (g ≫ h) (batch n m) :=
  pushout.map g (batch n m) (g ≫ h) (batch n m) h (𝟙 _) (𝟙 _) (by simp) (by simp)

section Composition

variable {ι : Type} (n m : ι → ℕ) {X X' X'' : SymmetricSpectrum}
  (g : (∐ fun i => boundarySource (n i) (m i)) ⟶ X) (h : X ⟶ X') (h' : X' ⟶ X'') (k : ℕ)

/-- Composition: the two induced maps compose to the induced map along `h ≫ h'`. -/
theorem hmap_comp : hmap n m g h ≫ hmap n m (g ≫ h) h' =
    pushout.map g (batch n m) ((g ≫ h) ≫ h') (batch n m) (h ≫ h') (𝟙 _ ≫ 𝟙 _) (𝟙 _ ≫ 𝟙 _)
      (by simp) (by simp) :=
  pushout.map_comp (𝟙 _) (𝟙 _) h h' (𝟙 _) (𝟙 _) _ _ _ _

/-- The left attaching leg of one induced map at level `k`. -/
theorem level_hmap_inl :
    (SymmetricSpectrum.evaluation k).map (pushout.inl g (batch n m)) ≫
        (SymmetricSpectrum.evaluation k).map (hmap n m g h) =
      (SymmetricSpectrum.evaluation k).map h ≫
        (SymmetricSpectrum.evaluation k).map (pushout.inl (g ≫ h) (batch n m)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, pushout.inl_desc]

/-- The right attaching leg of one induced map at level `k`. -/
theorem level_hmap_inr :
    (SymmetricSpectrum.evaluation k).map (pushout.inr g (batch n m)) ≫
        (SymmetricSpectrum.evaluation k).map (hmap n m g h) =
      (SymmetricSpectrum.evaluation k).map (pushout.inr (g ≫ h) (batch n m)) := by
  rw [← Functor.map_comp, pushout.inr_desc, Category.id_comp]

/-- The left attaching leg of the composite at level `k`. -/
theorem level_hmap_comp_inl :
    (SymmetricSpectrum.evaluation k).map (pushout.inl g (batch n m)) ≫
        (SymmetricSpectrum.evaluation k).map (hmap n m g h ≫ hmap n m (g ≫ h) h') =
      (SymmetricSpectrum.evaluation k).map (h ≫ h') ≫
        (SymmetricSpectrum.evaluation k).map (pushout.inl ((g ≫ h) ≫ h') (batch n m)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, hmap_comp, pushout.inl_desc]

/-- The right attaching leg of the composite at level `k`. -/
theorem level_hmap_comp_inr :
    (SymmetricSpectrum.evaluation k).map (pushout.inr g (batch n m)) ≫
        (SymmetricSpectrum.evaluation k).map (hmap n m g h ≫ hmap n m (g ≫ h) h') =
      (SymmetricSpectrum.evaluation k).map (pushout.inr ((g ≫ h) ≫ h') (batch n m)) := by
  rw [← Functor.map_comp, hmap_comp, pushout.inr_desc, Category.id_comp, Category.id_comp]

/-- The level image of the composite is the composite of the level images. -/
example : (SymmetricSpectrum.evaluation k).map (hmap n m g h ≫ hmap n m (g ≫ h) h') =
    (SymmetricSpectrum.evaluation k).map (hmap n m g h) ≫
      (SymmetricSpectrum.evaluation k).map (hmap n m (g ≫ h) h') :=
  Functor.map_comp _ _ _

/-- All three chosen attaching squares are level pushouts. -/
example := level_isPushout (IsPushout.of_hasPushout g (batch n m)) k
example := level_isPushout (IsPushout.of_hasPushout (g ≫ h) (batch n m)) k
example := level_isPushout (IsPushout.of_hasPushout ((g ≫ h) ≫ h') (batch n m)) k

/-- Identity control: the induced map of the identity span map is the identity. -/
example : pushout.map g (batch n m) g (batch n m) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) =
    𝟙 (pushout g (batch n m)) :=
  pushout.map_id

end Composition

section Fixture

/-- Batch `1`: `true ↦ (1, 2)`, `false ↦ (2, 1)`. Batch `2`: `true ↦ (1, 1)`, `false ↦ (3, 2)`. -/
def lvl₁ : Bool → ℕ := fun b => if b then 1 else 2
def dim₁ : Bool → ℕ := fun b => if b then 2 else 1
def lvl₂ : Bool → ℕ := fun b => if b then 1 else 3
def dim₂ : Bool → ℕ := fun b => if b then 1 else 2

example : lvl₁ true = 1 ∧ dim₁ true = 2 ∧ lvl₁ false = 2 ∧ dim₁ false = 1 ∧
    lvl₂ true = 1 ∧ dim₂ true = 1 ∧ lvl₂ false = 3 ∧ dim₂ false = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! Nonidentity base maps: `h` attaches a batch-`2` cell family along `g₀` to `Y`, and `h'`
attaches a batch-`1` family along `g₀'` to the result. -/

variable {Y : SymmetricSpectrum} (g : (∐ fun b => boundarySource (lvl₁ b) (dim₁ b)) ⟶ Y)
  (g₀ : (∐ fun b => boundarySource (lvl₂ b) (dim₂ b)) ⟶ Y)
  (g₀' : (∐ fun b => boundarySource (lvl₁ b) (dim₁ b)) ⟶ pushout g₀ (batch lvl₂ dim₂))

example := hmap_comp lvl₁ dim₁ g (pushout.inl g₀ (batch lvl₂ dim₂))
  (pushout.inl g₀' (batch lvl₁ dim₁))
example := level_hmap_inl lvl₁ dim₁ g (pushout.inl g₀ (batch lvl₂ dim₂)) 3
example := level_hmap_inr lvl₁ dim₁ g (pushout.inl g₀ (batch lvl₂ dim₂)) 3
example := level_hmap_inl lvl₁ dim₁ (g ≫ pushout.inl g₀ (batch lvl₂ dim₂))
  (pushout.inl g₀' (batch lvl₁ dim₁)) 3
example := level_hmap_inr lvl₁ dim₁ (g ≫ pushout.inl g₀ (batch lvl₂ dim₂))
  (pushout.inl g₀' (batch lvl₁ dim₁)) 3
example := level_hmap_comp_inl lvl₁ dim₁ g (pushout.inl g₀ (batch lvl₂ dim₂))
  (pushout.inl g₀' (batch lvl₁ dim₁)) 3
example := level_hmap_comp_inr lvl₁ dim₁ g (pushout.inl g₀ (batch lvl₂ dim₂))
  (pushout.inl g₀' (batch lvl₁ dim₁)) 3

end Fixture

#print axioms hmap_comp
#print axioms level_hmap_comp_inl
#print axioms level_hmap_comp_inr
