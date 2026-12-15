/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Tactic

/-!
# Coherent corrections of projective lifts in short exact sequences

Native projectivity gives lifts through the actual right projection.
For an original sequence morphism their compatibility defect is killed
by the target projection, so the monic left inclusion determines a unique
correction. These corrections satisfy the original composition law.
They do not assert naturality of the native chosen projective factors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Limits CategoryTheory.Preadditive

namespace CategoryTheory.ShortComplex

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {S T U : ShortComplex C} {P : C} [Projective P]

/-- Native projectivity lifts an original right-term morphism through the actual epi projection. -/
def projectiveRightLift (hS : S.ShortExact) (x : P ⟶ S.X₃) : P ⟶ S.X₂ := by
  letI : Epi S.g := hS.epi_g
  exact Projective.factorThru x S.g

/-- The projective lift retains the original right-term morphism. -/
@[reassoc (attr := simp)]
theorem projectiveRightLift_g (hS : S.ShortExact) (x : P ⟶ S.X₃) :
    projectiveRightLift hS x ≫ S.g = x := by
  letI : Epi S.g := hS.epi_g
  exact Projective.factorThru_comp x S.g

/-- The original morphism's chosen projective lifts have an actual middle-term defect. -/
def projectiveRightLiftDefect (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (x : P ⟶ S.X₃) : P ⟶ T.X₂ :=
  projectiveRightLift hT (x ≫ φ.τ₃) - projectiveRightLift hS x ≫ φ.τ₂

/-- The compatibility defect lies in the kernel of the original target projection. -/
@[reassoc (attr := simp)]
theorem projectiveRightLiftDefect_g (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (x : P ⟶ S.X₃) :
    projectiveRightLiftDefect hS hT φ x ≫ T.g = 0 := by
  simp only [projectiveRightLiftDefect, sub_comp, projectiveRightLift_g,
    Category.assoc, φ.comm₂₃, projectiveRightLift_g_assoc, sub_self]

/-- Exactness and the original monic inclusion give the unique left correction. -/
def projectiveRightLiftCorrection (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (x : P ⟶ S.X₃) : P ⟶ T.X₁ := by
  letI : Mono T.f := hT.mono_f
  exact hT.exact.lift (projectiveRightLiftDefect hS hT φ x)
    (projectiveRightLiftDefect_g hS hT φ x)

/-- The canonical correction reads the actual difference of the two original chosen lifts. -/
@[reassoc (attr := simp)]
theorem projectiveRightLiftCorrection_f (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (x : P ⟶ S.X₃) :
    projectiveRightLiftCorrection hS hT φ x ≫ T.f =
      projectiveRightLiftDefect hS hT φ x := by
  letI : Mono T.f := hT.mono_f
  exact hT.exact.lift_f _ _

/-- Adding the canonical correction gives the actual chosen target lift. -/
theorem projectiveRightLift_corrected (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (x : P ⟶ S.X₃) :
    projectiveRightLift hS x ≫ φ.τ₂ + projectiveRightLiftCorrection hS hT φ x ≫ T.f =
      projectiveRightLift hT (x ≫ φ.τ₃) := by
  rw [projectiveRightLiftCorrection_f, projectiveRightLiftDefect]
  abel

/-- The original inclusion makes the correction independent of all proof choices. -/
theorem projectiveRightLiftCorrection_unique (hS : S.ShortExact) (hT : T.ShortExact)
    (φ : S ⟶ T) (x : P ⟶ S.X₃) (a : P ⟶ T.X₁)
    (ha : a ≫ T.f = projectiveRightLiftDefect hS hT φ x) :
    a = projectiveRightLiftCorrection hS hT φ x := by
  haveI : Mono T.f := hT.mono_f
  apply (cancel_mono T.f).1
  rw [ha, projectiveRightLiftCorrection_f]

/-- Zero correction is precisely compatibility of the original chosen projective lifts. -/
theorem projectiveRightLiftCorrection_eq_zero_iff
    (hS : S.ShortExact) (hT : T.ShortExact) (φ : S ⟶ T) (x : P ⟶ S.X₃) :
    projectiveRightLiftCorrection hS hT φ x = 0 ↔
      projectiveRightLift hT (x ≫ φ.τ₃) = projectiveRightLift hS x ≫ φ.τ₂ := by
  haveI : Mono T.f := hT.mono_f
  rw [← cancel_mono T.f, zero_comp, projectiveRightLiftCorrection_f,
    projectiveRightLiftDefect, sub_eq_zero]

/-- Identity sequence maps have zero correction for the actual same projective lift. -/
@[simp]
theorem projectiveRightLiftCorrection_id (hS : S.ShortExact) (x : P ⟶ S.X₃) :
    projectiveRightLiftCorrection hS hS (𝟙 S) x = 0 := by
  apply (projectiveRightLiftCorrection_eq_zero_iff hS hS (𝟙 S) x).2
  simp

/-- The actual lift defects obey the original composition law. -/
theorem projectiveRightLiftDefect_comp
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
    (φ : S ⟶ T) (ψ : T ⟶ U) (x : P ⟶ S.X₃) :
    projectiveRightLiftDefect hS hU (φ ≫ ψ) x =
      projectiveRightLiftDefect hT hU ψ (x ≫ φ.τ₃) +
        projectiveRightLiftDefect hS hT φ x ≫ ψ.τ₂ := by
  simp only [projectiveRightLiftDefect, comp_τ₂, comp_τ₃, Category.assoc,
    sub_comp]
  abel

/-- The unique left corrections form a cocycle under original sequence composition. -/
theorem projectiveRightLiftCorrection_comp
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
    (φ : S ⟶ T) (ψ : T ⟶ U) (x : P ⟶ S.X₃) :
    projectiveRightLiftCorrection hS hU (φ ≫ ψ) x =
      projectiveRightLiftCorrection hT hU ψ (x ≫ φ.τ₃) +
        projectiveRightLiftCorrection hS hT φ x ≫ ψ.τ₁ := by
  haveI : Mono U.f := hU.mono_f
  apply (cancel_mono U.f).1
  simp only [add_comp, Category.assoc, ψ.comm₁₂,
    projectiveRightLiftCorrection_f, projectiveRightLiftCorrection_f_assoc]
  exact projectiveRightLiftDefect_comp hS hT hU φ ψ x

end CategoryTheory.ShortComplex
