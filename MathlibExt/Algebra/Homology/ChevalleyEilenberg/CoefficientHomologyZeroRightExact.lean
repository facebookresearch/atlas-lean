/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CoefficientHomologyZeroNaturality

/-!
# Right exactness of actual degree-zero CE coefficient homology

A surjective native Lie-module map sends the coefficient action span
onto the target action span. Its actual degree-zero CE homology map is
surjective. For a right exact sequence of native coefficient modules,
every class in the kernel of the second homology map lifts through the
first homology map. These facts follow from the actual action-span
quotient description, with no flatness or projectivity assumptions.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ChevalleyEilenberg.CoefficientHomologyZero

variable (R : Type u) [CommRing R]
variable (L : Type v) [LieRing L] [LieAlgebra R L]
variable {A B D : Type w}
  [AddCommGroup A] [Module R A] [LieRingModule L A] [LieModule R L A]
  [AddCommGroup B] [Module R B] [LieRingModule L B] [LieModule R L B]
  [AddCommGroup D] [Module R D] [LieRingModule L D] [LieModule R L D]

/-- A surjective native Lie-module map sends the actual action span onto the target action span. -/
theorem actionSpan_map_eq (g : B →ₗ⁅R,L⁆ D) (hg : Function.Surjective g) :
    (actionSpan R L B).map g.toLinearMap = actionSpan R L D := by
  apply le_antisymm
  · exact Submodule.map_le_iff_le_comap.mpr (actionSpan_le_comap R L g)
  · apply Submodule.span_le.mpr
    rintro z ⟨⟨x, d⟩, rfl⟩
    obtain ⟨b, rfl⟩ := hg d
    apply Submodule.mem_map.mpr
    exact ⟨⁅x, b⁆, lie_mem_actionSpan R L B x b, LieModuleHom.map_lie g x b⟩

/-- Surjective native Lie-module maps induce surjective actual degree-zero CE homology maps. -/
theorem homologyMap_surjective (g : B →ₗ⁅R,L⁆ D) (hg : Function.Surjective g) :
    Function.Surjective (HomologicalComplex.homologyMap (coefficientComplexMap R L B g) 0) := by
  intro z
  obtain ⟨d, rfl⟩ := classMap_surjective R L D z
  obtain ⟨b, rfl⟩ := hg d
  exact ⟨classOf R L B b, classOf_naturality R L g b⟩

/-- Surjective native Lie-module maps induce surjective actual coefficient coinvariant maps. -/
theorem coinvariantsMap_surjective (g : B →ₗ⁅R,L⁆ D) (hg : Function.Surjective g) :
    Function.Surjective (coinvariantsMap R L g) := by
  intro z
  obtain ⟨d, rfl⟩ := (actionSpan R L D).mkQ_surjective z
  obtain ⟨b, rfl⟩ := hg d
  exact ⟨(actionSpan R L B).mkQ b, coinvariantsMap_mkQ R L g b⟩

/-- A zero composite of actual Lie-module coefficient maps gives a zero native H₀ composite. -/
theorem homologyMap_comp_eq_zero (f : A →ₗ⁅R,L⁆ B) (g : B →ₗ⁅R,L⁆ D)
    (hfg : ∀ a : A, g (f a) = 0) :
    (HomologicalComplex.homologyMap (coefficientComplexMap R L B g) 0).hom.comp
      (HomologicalComplex.homologyMap (coefficientComplexMap R L A f) 0).hom = 0 := by
  apply homology_ext R L A ((coefficientComplex R L D).homology 0)
  intro a
  simp only [LinearMap.comp_apply, classOf_naturality, hfg, map_zero, LinearMap.zero_apply]

/-- Every class in the kernel of the second native H₀ map lifts through the first in a right exact sequence. -/
theorem homologyMap_kernel_lift (f : A →ₗ⁅R,L⁆ B) (g : B →ₗ⁅R,L⁆ D)
    (hfg : ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) (hg : Function.Surjective g)
    (z : (coefficientComplex R L B).homology 0)
    (hz : HomologicalComplex.homologyMap (coefficientComplexMap R L B g) 0 z = 0) :
    ∃ y : (coefficientComplex R L A).homology 0,
      HomologicalComplex.homologyMap (coefficientComplexMap R L A f) 0 y = z := by
  obtain ⟨b, rfl⟩ := classMap_surjective R L B z
  rw [classOf_naturality] at hz
  have hspan : g b ∈ actionSpan R L D := (classOf_eq_zero_iff R L D (g b)).mp hz
  rw [← actionSpan_map_eq R L g hg] at hspan
  obtain ⟨t, ht, hgt⟩ := Submodule.mem_map.mp hspan
  have hker : g (b - t) = 0 := by
    rw [map_sub, hgt, sub_self]
  obtain ⟨a, ha⟩ := (hfg (b - t)).mp hker
  refine ⟨classOf R L A a, ?_⟩
  rw [classOf_naturality]
  change classMap R L B (f a) = classMap R L B b
  rw [ha, map_sub, (classOf_eq_zero_iff R L B t).mpr ht, sub_zero]

/-- Actual degree-zero CE coefficient homology preserves right exactness, expressed by kernel and image. -/
theorem homologyMap_kernel_iff_image (f : A →ₗ⁅R,L⁆ B) (g : B →ₗ⁅R,L⁆ D)
    (hfg : ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b) (hg : Function.Surjective g)
    (z : (coefficientComplex R L B).homology 0) :
    HomologicalComplex.homologyMap (coefficientComplexMap R L B g) 0 z = 0 ↔
      ∃ y : (coefficientComplex R L A).homology 0,
        HomologicalComplex.homologyMap (coefficientComplexMap R L A f) 0 y = z := by
  constructor
  · exact homologyMap_kernel_lift R L f g hfg hg z
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := classMap_surjective R L A y
    rw [classOf_naturality, classOf_naturality,
      (hfg (f a)).mpr ⟨a, rfl⟩, map_zero]

end ChevalleyEilenberg.CoefficientHomologyZero
