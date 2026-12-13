/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.HomologyCoverageNaturality

/-!
# Composition of original cycle and boundary lifting transport

Two commuting coefficient squares transport the same original cycle and
boundary witnesses through their actual maps. Native cycle-map and component
composition identifies this with direct transport through the composite.

For a detected boundary, monicity is needed only for the original homology
map that supplies the witness. The intermediate homology map need not be
monic: the already supplied boundary witness is simply transported.
No new choice of homology model or boundary-lifting factory is made.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R]
  {S₀ T₀ S₁ T₁ S₂ T₂ : ShortComplex (ModuleCat.{v} R)}

/-- Two actual coefficient squares successively carry the original
cycle, boundary and prescribed target cycle to the final square. -/
theorem cycle_boundary_lift_naturality_comp
    (φ₀ : S₀ ⟶ T₀) (φ₁ : S₁ ⟶ T₁) (φ₂ : S₂ ⟶ T₂)
    (α₀₁ : S₀ ⟶ S₁) (α₁₂ : S₁ ⟶ S₂) (β₀₁ : T₀ ⟶ T₁) (β₁₂ : T₁ ⟶ T₂)
    (w₀₁ : φ₀ ≫ β₀₁ = α₀₁ ≫ φ₁) (w₁₂ : φ₁ ≫ β₁₂ = α₁₂ ≫ φ₂)
    (x : S₀.cycles) (b : T₀.X₁) (z : T₀.cycles)
    (h : cyclesMap φ₀ x + T₀.toCycles b = z) :
    cyclesMap φ₂ (cyclesMap α₁₂ (cyclesMap α₀₁ x)) +
        T₂.toCycles (β₁₂.τ₁ (β₀₁.τ₁ b)) =
      cyclesMap β₁₂ (cyclesMap β₀₁ z) :=
  cycle_boundary_lift_naturality φ₁ φ₂ α₁₂ β₁₂ w₁₂
    (cyclesMap α₀₁ x) (β₀₁.τ₁ b) (cyclesMap β₀₁ z)
    (cycle_boundary_lift_naturality φ₀ φ₁ α₀₁ β₀₁ w₀₁ x b z h)

/-- The two-stage lift has exactly the direct composite's cycle and boundary
values, by native composition of the original short-complex maps. -/
theorem cycle_boundary_lift_naturality_composite
    (φ₀ : S₀ ⟶ T₀) (φ₁ : S₁ ⟶ T₁) (φ₂ : S₂ ⟶ T₂)
    (α₀₁ : S₀ ⟶ S₁) (α₁₂ : S₁ ⟶ S₂) (β₀₁ : T₀ ⟶ T₁) (β₁₂ : T₁ ⟶ T₂)
    (w₀₁ : φ₀ ≫ β₀₁ = α₀₁ ≫ φ₁) (w₁₂ : φ₁ ≫ β₁₂ = α₁₂ ≫ φ₂)
    (x : S₀.cycles) (b : T₀.X₁) (z : T₀.cycles)
    (h : cyclesMap φ₀ x + T₀.toCycles b = z) :
    cyclesMap φ₂ (cyclesMap (α₀₁ ≫ α₁₂) x) +
        T₂.toCycles ((β₀₁ ≫ β₁₂).τ₁ b) =
      cyclesMap (β₀₁ ≫ β₁₂) z := by
  simpa only [cyclesMap_comp, comp_τ₁, ModuleCat.comp_apply] using
    cycle_boundary_lift_naturality_comp φ₀ φ₁ φ₂ α₀₁ α₁₂ β₀₁ β₁₂
      w₀₁ w₁₂ x b z h

/-- An original monic homology map supplies one boundary witness whose
two successive source and target transports satisfy the final detection
condition. No monicity is required of the intermediate homology map. -/
theorem cycle_boundary_detection_lift_naturality_comp
    (φ₀ : S₀ ⟶ T₀) (φ₁ : S₁ ⟶ T₁) (φ₂ : S₂ ⟶ T₂)
    (α₀₁ : S₀ ⟶ S₁) (α₁₂ : S₁ ⟶ S₂) (β₀₁ : T₀ ⟶ T₁) (β₁₂ : T₁ ⟶ T₂)
    (w₀₁ : φ₀ ≫ β₀₁ = α₀₁ ≫ φ₁) (w₁₂ : φ₁ ≫ β₁₂ = α₁₂ ≫ φ₂)
    [Mono (homologyMap φ₀)] (x : S₀.cycles) (b : T₀.X₁)
    (h : cyclesMap φ₀ x = T₀.toCycles b) :
    ∃ a : S₀.X₁, S₀.toCycles a = x ∧
      S₂.toCycles (α₁₂.τ₁ (α₀₁.τ₁ a)) = cyclesMap α₁₂ (cyclesMap α₀₁ x) ∧
      cyclesMap φ₂ (cyclesMap α₁₂ (cyclesMap α₀₁ x)) =
        T₂.toCycles (β₁₂.τ₁ (β₀₁.τ₁ b)) := by
  obtain ⟨a, ha, ha₁, ht₁⟩ :=
    cycle_boundary_detection_lift_naturality φ₀ φ₁ α₀₁ β₀₁ w₀₁ x b h
  refine ⟨a, ha, ?_,
    cycle_boundary_detection_naturality φ₁ φ₂ α₁₂ β₁₂ w₁₂
      (cyclesMap α₀₁ x) (β₀₁.τ₁ b) ht₁⟩
  have hn := congrArg (fun k : S₁.X₁ ⟶ S₂.cycles => k (α₀₁.τ₁ a))
    (toCycles_naturality α₁₂)
  change cyclesMap α₁₂ (S₁.toCycles (α₀₁.τ₁ a)) =
    S₂.toCycles (α₁₂.τ₁ (α₀₁.τ₁ a)) at hn
  rw [ha₁] at hn
  exact hn.symm

end CategoryTheory.ShortComplex
