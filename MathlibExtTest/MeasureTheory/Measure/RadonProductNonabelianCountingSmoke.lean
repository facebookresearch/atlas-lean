/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

import MathlibExt.MeasureTheory.Group.CountingHaar
import MathlibExt.MeasureTheory.Measure.RadonProduct.Haar
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.NormNum

/-!
# Nonabelian finite counting and Radon-product translation

The actual group is S3×S3 with its discrete Borel topology. The transpositions
g=(01) and h=(12) do not commute. The sample {(1,1),(h*g,g)} is not invariant
under inversion. Left multiplication by (g,1) sends its second point to
(g*h*g,g), whereas right multiplication sends it to (h,g).

The Radon product of the genuine counting Haar factors is identified by its
defining iterated integral, and the sample has mass2 before and after actual
left translation. No measure, Haar or regularity dictionary is fabricated.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace RadonProductNonabelianCountingSmoke

private abbrev S3 := Equiv.Perm (Fin 3)
private instance : TopologicalSpace S3 := ⊥
private instance : DiscreteTopology S3 := ⟨rfl⟩
private instance : MeasurableSpace S3 := borel S3
private instance : BorelSpace S3 := ⟨rfl⟩
private instance : IsTopologicalGroup S3 where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology
private instance : MeasurableSpace (S3 × S3) := borel (S3 × S3)
private instance : BorelSpace (S3 × S3) := ⟨rfl⟩

private def g : S3 := Equiv.swap 0 1
private def h : S3 := Equiv.swap 1 2
private def translateBy : S3 × S3 := (g, 1)

private theorem g_ne_one : g ≠ (1 : S3) := by
  intro heq
  have he := congrArg (fun p : S3 => p 0) heq
  norm_num [g, Equiv.swap_apply_def] at he

private theorem gh_ne_hg : g * h ≠ h * g := by
  intro heq
  have he := congrArg (fun p : S3 => p 0) heq
  change g (h 0) = h (g 0) at he
  norm_num [g, h, Equiv.swap_apply_def] at he

private theorem ghg_ne_h : g * h * g ≠ h := by
  intro heq
  have he := congrArg (fun p : S3 => p 0) heq
  change g (h (g 0)) = h 0 at he
  norm_num [g, h, Equiv.swap_apply_def] at he

private def sample : Finset (S3 × S3) := by
  classical
  exact {(1,1), (h*g,g)}

private def leftSample : Finset (S3 × S3) := by
  classical
  exact {(g,1), (g*h*g,g)}

private def rightSample : Finset (S3 × S3) := by
  classical
  exact {(g,1), (h,g)}

private def leftImage : Set (S3 × S3) :=
  (fun z : S3 × S3 => translateBy * z) '' (sample : Set (S3 × S3))

private def rightImage : Set (S3 × S3) :=
  (fun z : S3 × S3 => z * translateBy) '' (sample : Set (S3 × S3))

private theorem g_inv : g⁻¹ = g := by
  change (Equiv.swap (0 : Fin 3) 1).symm = Equiv.swap 0 1
  exact Equiv.symm_swap _ _

private theorem h_inv : h⁻¹ = h := by
  change (Equiv.swap (1 : Fin 3) 2).symm = Equiv.swap 1 2
  exact Equiv.symm_swap _ _

private theorem leftImage_eq : leftImage = (leftSample : Set (S3 × S3)) := by
  classical
  simp only [leftImage, sample, Finset.coe_insert, Finset.coe_singleton,
    image_insert_eq, image_singleton, leftSample, translateBy, Prod.mk_mul_mk,
    mul_one, one_mul, mul_assoc]

private theorem rightImage_eq : rightImage = (rightSample : Set (S3 × S3)) := by
  classical
  have hgg : g * g = (1 : S3) := by
    simpa only [g_inv] using (inv_mul_cancel g)
  simp only [rightImage, sample, Finset.coe_insert, Finset.coe_singleton,
    image_insert_eq, image_singleton, rightSample, translateBy, Prod.mk_mul_mk,
    mul_one, one_mul, mul_assoc, hgg]

private def productCount : @Measure (S3 × S3) (borel (S3 × S3)) :=
  Measure.radonProd (Measure.count : Measure S3) (Measure.count : Measure S3)

private theorem productCount_eq_count :
    productCount = (Measure.count : Measure (S3 × S3)) := by
  letI : productCount.Regular :=
    Measure.regular_radonProd (Measure.count : Measure S3) (Measure.count : Measure S3)
  letI : (Measure.count : Measure (S3 × S3)).Regular :=
    Measure.regular_count_of_discrete
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  rw [productCount, Measure.integral_radonProd]
  simp only [integral_count]
  exact (Fintype.sum_prod_type (fun z : S3 × S3 => f z)).symm

private theorem sample_mass : productCount (sample : Set (S3 × S3)) = 2 := by
  classical
  rw [productCount_eq_count, Measure.count_apply_finset]
  have hne : ((1 : S3), (1 : S3)) ≠ (h*g,g) := by
    intro hpair
    exact g_ne_one (congrArg Prod.snd hpair).symm
  simp [sample, hne]

/-- The source counting Haar modular character is evaluated on a genuinely noncommuting element. -/
example : g * h ≠ h * g ∧ Measure.modularCharacter (g*h : S3) = 1 :=
  ⟨gh_ne_hg, Measure.modularCharacter_eq_one_of_discrete _⟩

/-- The original finite sample is nonsymmetric: its inverse second point is absent. -/
example : ((h*g,g)⁻¹ : S3 × S3) = (g*h,g) ∧
    (g*h,g) ∉ (sample : Set (S3 × S3)) := by
  constructor
  · change ((h*g)⁻¹, g⁻¹) = (g*h,g)
    simp only [mul_inv_rev, g_inv, h_inv]
  · classical
    simp only [sample, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨_, hg⟩ | ⟨hgh, _⟩)
    · exact g_ne_one hg
    · exact gh_ne_hg hgh

/-- Left and right translations have different literal image coordinates in S3×S3. -/
example : leftImage = (leftSample : Set (S3 × S3)) ∧
    rightImage = (rightSample : Set (S3 × S3)) ∧
    (g*h*g,g) ∈ leftImage ∧ (g*h*g,g) ∉ rightImage := by
  refine ⟨leftImage_eq, rightImage_eq, ?_, ?_⟩
  · classical
    rw [leftImage_eq]
    simp [leftSample]
  · classical
    rw [rightImage_eq]
    simp only [rightSample, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff, Prod.mk.injEq]
    rintro (⟨_, hg⟩ | ⟨hghg, _⟩)
    · exact g_ne_one hg
    · exact ghg_ne_h hghg

/-- The actual Riesz Radon product gives the nonsymmetric sample its explicit two-point mass. -/
example : productCount (sample : Set (S3 × S3)) = 2 :=
  sample_mass

/-- The producer's real left-translation map is measure preserving for the actual Radon product. -/
example : MeasurePreserving (fun z : S3 × S3 => translateBy * z)
    productCount productCount :=
  Measure.measurePreserving_mulLeft_radonProd
    (Measure.count : Measure S3) (Measure.count : Measure S3) translateBy

/-- Left-image mass is obtained from the producer's map law and actual left-preimage orientation. -/
example : productCount leftImage = 2 := by
  classical
  have hpre : (fun z : S3 × S3 => translateBy * z) ⁻¹' leftImage =
      (sample : Set (S3 × S3)) := by
    ext z
    constructor
    · rintro ⟨y, hy, he⟩
      have hyz : y = z := mul_left_cancel he
      simpa only [hyz] using hy
    · intro hz
      exact ⟨z, hz, rfl⟩
  have hmeas : MeasurableSet leftImage := by
    rw [leftImage_eq]
    exact Finset.measurableSet leftSample
  have hmap := congrArg (fun mu : Measure (S3 × S3) => mu leftImage)
    (Measure.map_mulLeft_radonProd (Measure.count : Measure S3)
      (Measure.count : Measure S3) translateBy)
  have hleft : Measurable (fun z : S3 × S3 => translateBy * z) :=
    (Measure.measurePreserving_mulLeft_radonProd (Measure.count : Measure S3)
      (Measure.count : Measure S3) translateBy).measurable
  rw [Measure.map_apply hleft hmeas, hpre] at hmap
  exact hmap.symm.trans sample_mass

end RadonProductNonabelianCountingSmoke

