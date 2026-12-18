/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeResolution
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The canonical cofree two-term cochain tower

The cofree resolution difference of an inverse sequence X is a morphism of inverse sequences.
Putting this actual morphism in cochain degrees zero and one gives a complex in the sequence
category. The native complex-of-functors construction gives its tower of stage complexes.
Each stage has original X_n as degree-zero homology and zero homology in every positive degree.
Successor truncation maps have the native finite-prefix sections in each cochain degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped ZeroObject

universe u v

namespace CategoryTheory.Limits.SequentialCofree

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The two original cofree resolution terms, followed by zero sequence objects. -/
abbrev objects (X : ℕᵒᵖ ⥤ C) : ℕ → (ℕᵒᵖ ⥤ C)
  | 0 => (sequentialCofreeFunctor C).obj X
  | 1 => (sequentialCofreeSecondFunctor C).obj X
  | n + 2 => 0

/-- The actual cofree difference is the only nonzero consecutive differential. -/
def differential (X : ℕᵒᵖ ⥤ C) : ∀ n : ℕ, objects C X n ⟶ objects C X (n + 1)
  | 0 => sequentialCofreeDifference C X
  | n + 1 => 0

/-- The cofree difference, placed in degrees zero and one, is a genuine native cochain complex.
-/
abbrev complex (X : ℕᵒᵖ ⥤ C) : CochainComplex (ℕᵒᵖ ⥤ C) ℕ :=
  CochainComplex.of (objects C X) (differential C X) (fun n => by
    cases n <;> simp only [differential, comp_zero, zero_comp])

/-- Native passage from a complex of sequence-valued objects to its tower of stage complexes. -/
abbrev tower (X : ℕᵒᵖ ⥤ C) : ℕᵒᵖ ⥤ CochainComplex C ℕ :=
  (complex C X).asFunctor

/-- The n-th stage of the actual cofree cochain tower. -/
abbrev stage (X : ℕᵒᵖ ⥤ C) (n : ℕ) : CochainComplex C ℕ :=
  (tower C X).obj (op n)

/-- The original cofree resolution difference is the stage differential from zero to one. -/
@[simp]
theorem stage_d_zero_one (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (stage C X n).d 0 1 = sequentialCofreeDifferenceStage C X n :=
  congr_app (CochainComplex.of_d (objects C X) (differential C X) 0) (op n)

/-- The stage differential leaving degree one is zero. -/
@[simp]
theorem stage_d_one_two (X : ℕᵒᵖ ⥤ C) (n : ℕ) : (stage C X n).d 1 2 = 0 :=
  congr_app (CochainComplex.of_d (objects C X) (differential C X) 1) (op n)

/-- The original stage unit is a fork for the actual stage differential. -/
def stageUnitFork (X : ℕᵒᵖ ⥤ C) (n : ℕ) : KernelFork ((stage C X n).d 0 1) :=
  KernelFork.ofι (((sequentialCofreeUnit C).app X).app (op n)) (by
    rw [stage_d_zero_one]
    exact sequentialCofreeUnit_stage_difference C X n)

/-- Evaluation of the actual cofree kernel fork proves the stage unit is the kernel, without an
assumed stage resolution or homology comparison. -/
def stageUnitIsKernel (X : ℕᵒᵖ ⥤ C) (n : ℕ) : IsLimit (stageUnitFork C X n) := by
  simpa only [stageUnitFork, stage_d_zero_one] using
    KernelFork.mapIsLimit _ (sequentialCofreeUnitIsKernel C X)
      ((evaluation ℕᵒᵖ C).obj (op n))

/-- The native degree-zero cycles, identified by the actual stage unit, give original X_n as
degree-zero homology. -/
def stageHomologyZeroIso (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (stage C X n).homology 0 ≅ X.obj (op n) :=
  (stage C X n).isoHomologyπ₀.symm ≪≫
    ((stage C X n).cyclesIsKernel 0 1
      ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 0 1 rfl))).conePointUniqueUpToIso
        (stageUnitIsKernel C X n)

/-- The inverse degree-zero homology comparison retains the original unit into the stage complex.
-/
@[reassoc]
theorem stageHomologyZeroIso_inv_unit (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (stageHomologyZeroIso C X n).inv ≫ (stage C X n).isoHomologyπ₀.inv ≫
        (stage C X n).iCycles 0 = ((sequentialCofreeUnit C).app X).app (op n) := by
  dsimp only [stageHomologyZeroIso]
  rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
  exact IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

/-- The forward degree-zero comparison followed by the original stage unit is the native cycle
inclusion after the inverse homology quotient. -/
@[reassoc]
theorem stageHomologyZeroIso_hom_unit (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (stageHomologyZeroIso C X n).hom ≫ ((sequentialCofreeUnit C).app X).app (op n) =
      (stage C X n).isoHomologyπ₀.inv ≫ (stage C X n).iCycles 0 := by
  apply (cancel_epi (stageHomologyZeroIso C X n).inv).1
  rw [Iso.inv_hom_id_assoc]
  exact (stageHomologyZeroIso_inv_unit C X n).symm

/-- The degree-zero stage homology comparisons preserve the original sequence maps. -/
@[reassoc]
theorem stageHomologyZeroIso_naturality (X : ℕᵒᵖ ⥤ C) {n m : ℕ}
    (f : op n ⟶ op m) :
    HomologicalComplex.homologyMap ((tower C X).map f) 0 ≫
        (stageHomologyZeroIso C X m).hom =
      (stageHomologyZeroIso C X n).hom ≫ X.map f := by
  haveI : Mono (((sequentialCofreeUnit C).app X).app (op m)) :=
    mono_of_isLimit_fork (stageUnitIsKernel C X m)
  apply (cancel_mono (((sequentialCofreeUnit C).app X).app (op m))).1
  calc
    _ = (stage C X n).isoHomologyπ₀.inv ≫ (stage C X n).iCycles 0 ≫
        ((sequentialCofreeFunctor C).obj X).map f := by
      rw [Category.assoc, stageHomologyZeroIso_hom_unit,
        CochainComplex.isoHomologyπ₀_inv_naturality_assoc,
        HomologicalComplex.cyclesMap_i]
    _ = (stageHomologyZeroIso C X n).hom ≫
        ((sequentialCofreeUnit C).app X).app (op n) ≫
          ((sequentialCofreeFunctor C).obj X).map f := by
      rw [stageHomologyZeroIso_hom_unit_assoc]
    _ = _ := by rw [Category.assoc, ((sequentialCofreeUnit C).app X).naturality f]

/-- The entire degree-zero homology tower is naturally the original inverse sequence. -/
def stageHomologyZeroNatIso (X : ℕᵒᵖ ⥤ C) :
    tower C X ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) 0 ≅ X :=
  NatIso.ofComponents (fun t => stageHomologyZeroIso C X t.unop)
    (fun f => stageHomologyZeroIso_naturality C X f)

/-- Degree one has zero stage homology because the actual cofree difference is epic. -/
theorem isZero_stageHomology_one (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    IsZero ((stage C X n).homology 1) := by
  haveI : IsSplitEpi (sequentialCofreeDifferenceStage C X n) :=
    IsSplitEpi.mk' (sequentialCofreeDifferenceStageSplitEpi C X n)
  apply HomologicalComplex.ExactAt.isZero_homology
  apply ((stage C X n).exactAt_iff' 0 1 2
    ((ComplexShape.up ℕ).prev_eq' (ComplexShape.up_mk 0 1 rfl))
    ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl))).2
  apply (ShortComplex.exact_iff_epi _ (stage_d_one_two C X n)).2
  change Epi ((stage C X n).d 0 1)
  rw [stage_d_zero_one]
  infer_instance

/-- All stage objects in degrees at least two are zero, hence their homology is zero. -/
theorem isZero_stageHomology_add_two (X : ℕᵒᵖ ⥤ C) (n k : ℕ) :
    IsZero ((stage C X n).homology (k + 2)) :=
  (HomologicalComplex.ExactAt.of_isZero
    ((isZero_zero (ℕᵒᵖ ⥤ C)).obj (op n))).isZero_homology

/-- The native zero-insertion sections of cofree finite prefixes split each successor truncation
map in cochain degrees zero and one. No chain-map section is asserted. -/
def stageTransitionSplitEpi (X : ℕᵒᵖ ⥤ C) (n k : ℕ) :
    SplitEpi (((tower C X).map (homOfLE (Nat.le_succ n)).op).f k) := by
  rcases k with _ | _ | k
  · exact sequentialCofreeTransitionSplitEpi C X n
  · exact sequentialCofreeTransitionSplitEpi C (sequentialCofreeShift C X) n
  · exact ⟨0, ((isZero_zero (ℕᵒᵖ ⥤ C)).obj (op n)).eq_of_src _ _⟩

/-- Every successor truncation is split epic in each native cochain degree. -/
instance stageTransitionIsSplitEpi (X : ℕᵒᵖ ⥤ C) (n k : ℕ) :
    IsSplitEpi (((tower C X).map (homOfLE (Nat.le_succ n)).op).f k) :=
  IsSplitEpi.mk' (stageTransitionSplitEpi C X n k)

end CategoryTheory.Limits.SequentialCofree
