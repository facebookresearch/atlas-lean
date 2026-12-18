/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NativeIntegerConeClasses
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# Nonzero, noninvertible original integer cone-square homology controls

The actual comparisons are multiplication by four and eight on the native
single integer complex. Their native cone scalar-two maps have nonzero
degree-zero homology effects, detected by the original cyclic observations.
These homology maps are not epic. The original forward `(1,2)` and backward
`(2,1)` strict endpoint squares have nonzero homology and compose to those
noninvertible scalar maps in both original cone objects.

No expected homology model, flatness or degree-zero replacement of the
native cone is assumed. Source: derived here from exact native observations.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.NativeConeSquare

namespace MathlibExtTest.NativeIntegerCone

/-- **The original multiplication-by-four comparison is genuinely nonzero.**

Its original single degree-zero component sends one to four in the integer
module. This prevents the clients from using a zero-comparison model.

Source: the native single-complex component. -/
theorem comparison_four_ne_zero : comparison 4 ≠ 0 := by
  intro h
  have hx := congrArg (fun f => (f.f 0).hom (1 : ℤ)) h
  change (4 : ℤ) = 0 at hx
  norm_num at hx

/-- **The original multiplication-by-eight comparison is genuinely nonzero.**

Its original single component sends one to eight, independently of homology.

Source: the native single-complex component. -/
theorem comparison_eight_ne_zero : comparison 8 ≠ 0 := by
  intro h
  have hx := congrArg (fun f => (f.f 0).hom (1 : ℤ)) h
  change (8 : ℤ) = 0 at hx
  norm_num at hx

/-- **The actual four-cone scalar map has nonzero native homology.**

The original unit followed by scalar two and the cyclic observation evaluates
to two modulo four. Thus this native homology map is not zero.

Source: the exact scalar unit observation. -/
theorem scalar_four_homology_ne_zero : H.map (scalarConeMap 4 2) ≠ 0 := by
  intro hz
  have hx := scalar_unit_one 4 2
  rw [hz, comp_zero, zero_comp] at hx
  change (0 : ZMod 4) = 2 at hx
  exact (by decide : (0 : ZMod 4) ≠ 2) hx

/-- **The actual eight-cone scalar map also has nonzero native homology.**

The same original construction evaluates to two modulo eight.

Source: the exact scalar unit observation. -/
theorem scalar_eight_homology_ne_zero : H.map (scalarConeMap 8 2) ≠ 0 := by
  intro hz
  have hx := scalar_unit_one 8 2
  rw [hz, comp_zero, zero_comp] at hx
  change (0 : ZMod 8) = 2 at hx
  exact (by decide : (0 : ZMod 8) ≠ 2) hx

private theorem cyclic_four_two_not_surjective :
    ¬ Function.Surjective ((2 : ℤ) • 𝟙 (Cyclic 4)) := by
  intro h
  obtain ⟨x, hx⟩ := h 1
  change (2 : ℤ) • x = (1 : ZMod 4) at hx
  fin_cases x <;> norm_num at hx

private theorem cyclic_eight_two_not_surjective :
    ¬ Function.Surjective ((2 : ℤ) • 𝟙 (Cyclic 8)) := by
  intro h
  obtain ⟨x, hx⟩ := h 1
  change (2 : ℤ) • x = (1 : ZMod 8) at hx
  fin_cases x <;> norm_num at hx

private theorem scalar_homology_not_epi (n : ℕ) [NeZero n]
    (h : ¬ Function.Surjective ((2 : ℤ) • 𝟙 (Cyclic n))) :
    ¬ Epi (H.map (scalarConeMap n 2)) := by
  intro he
  have hs := (ModuleCat.epi_iff_surjective _).1 he
  have ho := (ModuleCat.epi_iff_surjective _).1 (observeClass_epi n)
  apply h
  intro z
  obtain ⟨x, hx⟩ := ho z
  obtain ⟨y, hy⟩ := hs x
  refine ⟨observeClass n y, ?_⟩
  have hr := congrArg (fun f => f y) (scalar_observeClass n 2)
  rw [hy, hx] at hr
  exact hr.symm

/-- **The actual nonzero four-cone homology map is not epic.**

The original cyclic observation is epic; surjectivity of the cone homology
map would force surjectivity of doubling on `ZMod 4`, which fails at one.

Source: actual observation naturality and cyclic endpoint failure. -/
theorem scalar_four_homology_not_epi : ¬ Epi (H.map (scalarConeMap 4 2)) :=
  scalar_homology_not_epi 4 cyclic_four_two_not_surjective

/-- **The actual nonzero eight-cone homology map is not epic.**

The identical argument uses the original eight-cone observation and `ZMod 8`.

Source: actual observation naturality and cyclic endpoint failure. -/
theorem scalar_eight_homology_not_epi : ¬ Epi (H.map (scalarConeMap 8 2)) :=
  scalar_homology_not_epi 8 cyclic_eight_two_not_surjective

/-- **The actual four-cone scalar map is not a chain isomorphism.**

An actual chain Iso would map to an Iso under native homology and hence to
an epic map, contradicting the original cyclic observation.

Source: native functors preserve actual Isos. -/
theorem scalar_four_not_isIso : ¬ IsIso (scalarConeMap 4 2) := by
  intro h
  letI := h
  exact scalar_four_homology_not_epi inferInstance

/-- **The actual eight-cone scalar map is not a chain isomorphism.**

This is the same original observation argument on the other native cone.

Source: native functors preserve actual Isos. -/
theorem scalar_eight_not_isIso : ¬ IsIso (scalarConeMap 8 2) := by
  intro h
  letI := h
  exact scalar_eight_homology_not_epi inferInstance

private theorem forward_square :
    comparison 4 ≫ S.map ((2 : ℤ) • 𝟙 Z) = S.map (𝟙 Z) ≫ comparison 8 := by
  rw [comparison, comparison, ← S.map_comp, ← S.map_comp]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (2 : ℤ) * (4 * z) = 8 * z
  ring

private theorem backward_square :
    comparison 8 ≫ S.map (𝟙 Z) = S.map ((2 : ℤ) • 𝟙 Z) ≫ comparison 4 := by
  rw [comparison, comparison, ← S.map_comp, ← S.map_comp]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (8 : ℤ) * z = 4 * (2 * z)
  ring

/-- **The original `(1,2)` strict square gives the native four-to-eight cone map.**

Its two original integer maps satisfy the actual comparison square. The
native cone construction, rather than an expected homology map, is used.

Source: native strict cone map. -/
def fourToEight : Cone 4 ⟶ Cone 8 := mappingCone.map (comparison 4) (comparison 8)
  (S.map (𝟙 Z)) (S.map ((2 : ℤ) • 𝟙 Z)) (by exact forward_square)

/-- **The original `(2,1)` strict square gives the native eight-to-four cone map.**

The reversed actual comparison relation uses the other original endpoint pair.

Source: native strict cone map. -/
def eightToFour : Cone 8 ⟶ Cone 4 := mappingCone.map (comparison 8) (comparison 4)
  (S.map ((2 : ℤ) • 𝟙 Z)) (S.map (𝟙 Z)) (by exact backward_square)

/-- **The forward native cone homology map has the original nonzero residue two.**

The original four-cone unit and eight-cone observation read the right endpoint
doubling as two modulo eight. No homology model is supplied.

Source: the exact native square observation. -/
theorem fourToEight_observed_one :
    ((unitClass 4 ≫ H.map fourToEight) ≫ observeClass 8) (1 : ℤ) = (2 : ZMod 8) := by
  rw [fourToEight, unit_square_observation]
  rfl

/-- **The backward native cone homology map has the original nonzero residue one.**

The actual right endpoint is identity, so the original eight-cone unit is
read as one by the native four-cone cyclic observation.

Source: the exact native square observation. -/
theorem eightToFour_observed_one :
    ((unitClass 8 ≫ H.map eightToFour) ≫ observeClass 4) (1 : ℤ) = (1 : ZMod 4) := by
  rw [eightToFour, unit_square_observation]
  rfl

/-- **The original forward native cone map has nonzero degree-zero homology.**

Its actual residue two is nonzero modulo eight.

Source: the original native square observation. -/
theorem fourToEight_homology_ne_zero : H.map fourToEight ≠ 0 := by
  intro hz
  have hx := fourToEight_observed_one
  rw [hz, comp_zero, zero_comp] at hx
  change (0 : ZMod 8) = 2 at hx
  exact (by decide : (0 : ZMod 8) ≠ 2) hx

/-- **The original backward native cone map has nonzero degree-zero homology.**

Its actual residue one is nonzero modulo four.

Source: the original native square observation. -/
theorem eightToFour_homology_ne_zero : H.map eightToFour ≠ 0 := by
  intro hz
  have hx := eightToFour_observed_one
  rw [hz, comp_zero, zero_comp] at hx
  change (0 : ZMod 4) = 1 at hx
  exact (by decide : (0 : ZMod 4) ≠ 1) hx

/-- **The original forward/backward pair composes to four-cone scalar two.**

The native square-composition law retains both actual endpoint compositions.

Source: native cone-map composition. -/
theorem four_eight_four : fourToEight ≫ eightToFour = scalarConeMap 4 2 := by
  rw [fourToEight, eightToFour, ← mappingCone.map_comp]
  simp only [scalarConeMap, Functor.map_id, Category.id_comp, Category.comp_id]

/-- **The opposite original composition is eight-cone scalar two.**

This is an equality on the other original cone, not an identification of
the four- and eight-cone homology objects.

Source: native cone-map composition. -/
theorem eight_four_eight : eightToFour ≫ fourToEight = scalarConeMap 8 2 := by
  rw [eightToFour, fourToEight, ← mappingCone.map_comp]
  simp only [scalarConeMap, Functor.map_id, Category.id_comp, Category.comp_id]

end MathlibExtTest.NativeIntegerCone
