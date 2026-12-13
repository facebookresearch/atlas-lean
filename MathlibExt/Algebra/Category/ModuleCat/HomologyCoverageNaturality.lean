/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyCoverageNaturality
public import MathlibExt.Algebra.Category.ModuleCat.HomologyEpicCoverage
public import MathlibExt.Algebra.Category.ModuleCat.HomologyMonicDetection

/-!
# Naturality of original cycle and boundary lifting witnesses

A commuting square of module short-complex maps carries a source cycle,
a target boundary and their prescribed target cycle to the corresponding
original witnesses in the new square. A detected boundary condition is
transported by the same maps. When the first homology map is monic, its
native boundary lift also has the explicit transported source-boundary
equation. No homology isomorphism is part of the data.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.ShortComplex

variable {R : Type u} [Ring R]
  {S T S' T' : ShortComplex (ModuleCat.{v} R)}

/-- An actual source-cycle lift modulo an original target boundary is
transported through the original maps of a commuting coefficient square. -/
theorem cycle_boundary_lift_naturality
    (φ : S ⟶ T) (φ' : S' ⟶ T') (α : S ⟶ S') (β : T ⟶ T')
    (w : φ ≫ β = α ≫ φ') (x : S.cycles) (b : T.X₁) (z : T.cycles)
    (h : cyclesMap φ x + T.toCycles b = z) :
    cyclesMap φ' (cyclesMap α x) + T'.toCycles (β.τ₁ b) = cyclesMap β z := by
  have hn := (biprod.inl : S.cycles ⟶ S.cycles ⊞ T.X₁) ≫=
    homologyCycleBoundaryCover_naturality φ φ' α β w
  have hc : cyclesMap φ ≫ cyclesMap β = cyclesMap α ≫ cyclesMap φ' := by
    simpa only [Category.assoc, inl_homologyCycleBoundaryCover_assoc,
      biprod.inl_map_assoc, inl_homologyCycleBoundaryCover] using hn
  have hcx := congrArg (fun a : S.cycles ⟶ T'.cycles => a x) hc
  have hbb := congrArg (fun a : T.X₁ ⟶ T'.cycles => a b) (toCycles_naturality β)
  have ht := congrArg (cyclesMap β) h
  change (cyclesMap β).hom (cyclesMap φ x + T.toCycles b) = cyclesMap β z at ht
  rw [map_add, hcx, hbb] at ht
  exact ht

/-- The original condition that a cycle image is a target boundary is
preserved by the same commuting square and its actual first component. -/
theorem cycle_boundary_detection_naturality
    (φ : S ⟶ T) (φ' : S' ⟶ T') (α : S ⟶ S') (β : T ⟶ T')
    (w : φ ≫ β = α ≫ φ') (x : S.cycles) (b : T.X₁)
    (h : cyclesMap φ x = T.toCycles b) :
    cyclesMap φ' (cyclesMap α x) = T'.toCycles (β.τ₁ b) := by
  have hl : cyclesMap φ x + T.toCycles 0 = T.toCycles b := by
    simpa only [map_zero, add_zero] using h
  have ht := cycle_boundary_lift_naturality φ φ' α β w x 0 (T.toCycles b) hl
  simp only [map_zero, add_zero] at ht
  have hb := congrArg (fun a : T.X₁ ⟶ T'.cycles => a b) (toCycles_naturality β)
  exact ht.trans hb

/-- A monic actual homology map supplies the original source-boundary lift
of a detected cycle, and both that lift and its target condition transport
through the square. Monicity of α or β is not required. -/
theorem cycle_boundary_detection_lift_naturality
    (φ : S ⟶ T) (φ' : S' ⟶ T') (α : S ⟶ S') (β : T ⟶ T')
    (w : φ ≫ β = α ≫ φ') [Mono (homologyMap φ)]
    (x : S.cycles) (b : T.X₁) (h : cyclesMap φ x = T.toCycles b) :
    ∃ a : S.X₁, S.toCycles a = x ∧
      S'.toCycles (α.τ₁ a) = cyclesMap α x ∧
      cyclesMap φ' (cyclesMap α x) = T'.toCycles (β.τ₁ b) := by
  obtain ⟨a, ha⟩ := (mono_homologyMap_iff_cycle_boundary_detection φ).mp
    inferInstance x b h
  refine ⟨a, ha, ?_, cycle_boundary_detection_naturality φ φ' α β w x b h⟩
  have hn := congrArg (fun k : S.X₁ ⟶ S'.cycles => k a) (toCycles_naturality α)
  change cyclesMap α (S.toCycles a) = S'.toCycles (α.τ₁ a) at hn
  rw [ha] at hn
  exact hn.symm

end CategoryTheory.ShortComplex
