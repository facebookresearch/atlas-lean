/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHorseshoeBicomplex
public import MathlibExt.CategoryTheory.Abelian.Projective.HorseshoeComponents
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Native row cycles and homology of the integer horseshoes

The selected cycle kernel is the actual first-horseshoe middle term. The
incoming lift factors through its boundary coordinate by an epimorphism, so
the chosen homology is the original homology-resolution term. Both charts
commute with the actual resolution differential.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.CartanEilenbergHorseshoesInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (P : CartanEilenbergHorseshoesInt A)

abbrev row (n : ℕ) : ChainComplex C ℤ := (P.bicomplex.flip).X n

@[simp]
theorem row_d (p : ℤ) (n : ℕ) :
    (P.row n).d (p + 1) p = (P.termDifferential p).f n := by
  change (P.bicomplex.d (p + 1) p).f n = _
  rw [P.bicomplex_d p]

/-- The actual outgoing row differential retains the second-horseshoe
projection and the two preceding inclusions. -/
theorem row_d_outgoing (p : ℤ) (n : ℕ) :
    (P.row n).d p (p - 1) =
      (P.termHorseshoe p).p.f n ≫ (P.cyclesHorseshoe (p - 1)).i.f n ≫
        (P.termHorseshoe (p - 1)).i.f n := by
  simpa only [sub_add_cancel, termDifferential, termProjection,
    HomologicalComplex.comp_f, Category.assoc] using P.row_d (p - 1) n

private theorem termProjection_epi (p : ℤ) (n : ℕ) :
    Epi ((P.termProjection p).f n) := by
  have h := ((P.termSpec (p + 1)).componentSplitting n).epi_g
  simpa only [add_sub_cancel_right] using h

@[reassoc]
theorem rowCyclesCondition (p : ℤ) (n : ℕ) :
    (P.termHorseshoe p).i.f n ≫ (P.row n).d p (p - 1) = 0 := by
  rw [P.row_d_outgoing p n, ← Category.assoc]
  rw [((P.termHorseshoe p).componentShortComplex n).zero]
  simp

/-- The first-horseshoe middle term is a kernel of the actual outgoing
row differential. The postcomposed two inclusions are monomorphisms. -/
def rowCyclesKernel (p : ℤ) (n : ℕ) :
    IsLimit (KernelFork.ofι ((P.termHorseshoe p).i.f n)
      (P.rowCyclesCondition p n)) := by
  letI : Mono ((P.cyclesHorseshoe (p - 1)).i.f n) :=
    ((P.cyclesSpec (p - 1)).componentSplitting n).mono_f
  letI : Mono ((P.termHorseshoe (p - 1)).i.f n) :=
    ((P.termSpec (p - 1)).componentSplitting n).mono_f
  exact isKernelCompMono ((P.termSpec p).componentSplitting n).fIsKernel
    ((P.cyclesHorseshoe (p - 1)).i.f n ≫
      (P.termHorseshoe (p - 1)).i.f n) (P.row_d_outgoing p n)

/-- The incoming differential's lift to the selected cycle kernel is its
actual epimorphic projection onto the boundary coordinate. -/
theorem rowIncomingLift (p : ℤ) (n : ℕ) :
    (P.rowCyclesKernel p n).lift
        (KernelFork.ofι ((P.row n).d (p + 1) p)
          ((P.row n).d_comp_d (p + 1) p (p - 1))) =
      (P.termProjection p).f n ≫ (P.cyclesHorseshoe p).i.f n := by
  letI : Mono ((P.termHorseshoe p).i.f n) :=
    ((P.termSpec p).componentSplitting n).mono_f
  apply (cancel_mono ((P.termHorseshoe p).i.f n)).1
  rw [Fork.IsLimit.lift_ι]
  change (P.row n).d (p + 1) p = _
  simp only [row_d, termDifferential, HomologicalComplex.comp_f, Category.assoc]

/-- Left homology data for the actual three-term row short complex. -/
def rowLeftHomologyData (p : ℤ) (n : ℕ) :
    ((P.row n).sc' (p + 1) p (p - 1)).LeftHomologyData where
  K := (P.cyclesResolution p).complex.X n
  H := (P.homologyResolution p).complex.X n
  i := (P.termHorseshoe p).i.f n
  π := (P.cyclesHorseshoe p).p.f n
  wi := P.rowCyclesCondition p n
  hi := P.rowCyclesKernel p n
  wπ := by
    rw [P.rowIncomingLift p n, Category.assoc,
      ((P.cyclesHorseshoe p).componentShortComplex n).zero, comp_zero]
  hπ := by
    letI : Epi ((P.termProjection p).f n) := P.termProjection_epi p n
    exact isCokernelEpiComp ((P.cyclesSpec p).componentSplitting n).gIsCokernel
      ((P.termProjection p).f n) (P.rowIncomingLift p n)

/-- Native row cycles, identified with the actual cycle-resolution term. -/
def rowCyclesIso (p : ℤ) (n : ℕ) :
    (P.row n).cycles p ≅ (P.cyclesResolution p).complex.X n :=
  (P.row n).cyclesIsoSc' (p + 1) p (p - 1) (by simp) (by simp) ≪≫
    (P.rowLeftHomologyData p n).cyclesIso

/-- Native row homology, identified with the actual homology-resolution term. -/
def rowHomologyIso (p : ℤ) (n : ℕ) :
    (P.row n).homology p ≅ (P.homologyResolution p).complex.X n :=
  (P.row n).homologyIsoSc' (p + 1) p (p - 1) (by simp) (by simp) ≪≫
    (P.rowLeftHomologyData p n).homologyIso

@[reassoc]
theorem rowCyclesIso_i (p : ℤ) (n : ℕ) :
    (P.rowCyclesIso p n).hom ≫ (P.termHorseshoe p).i.f n =
      (P.row n).iCycles p := by
  simp only [rowCyclesIso, Iso.trans_hom, Category.assoc,
    ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles]

@[reassoc]
theorem rowHomologyIso_π (p : ℤ) (n : ℕ) :
    (P.row n).homologyπ p ≫ (P.rowHomologyIso p n).hom =
      (P.rowCyclesIso p n).hom ≫ (P.cyclesHorseshoe p).p.f n := by
  simp only [rowHomologyIso, rowCyclesIso, Iso.trans_hom, Category.assoc,
    HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom]

/-- The native cycles chart commutes with the actual resolution map. -/
@[reassoc]
theorem rowCyclesIso_naturality (p : ℤ) (n : ℕ) :
    cyclesMap (P.bicomplex.flip.d (n + 1) n) p ≫
        (P.rowCyclesIso p n).hom =
      (P.rowCyclesIso p (n + 1)).hom ≫
        (P.cyclesResolution p).complex.d (n + 1) n := by
  letI : Mono ((P.termHorseshoe p).i.f n) :=
    ((P.termSpec p).componentSplitting n).mono_f
  apply (cancel_mono ((P.termHorseshoe p).i.f n)).1
  rw [Category.assoc, P.rowCyclesIso_i p n, Category.assoc,
    ← (P.termHorseshoe p).i.comm (n + 1) n, ← Category.assoc,
    P.rowCyclesIso_i p (n + 1)]
  exact cyclesMap_i _ p

/-- The native homology chart commutes with the actual resolution map. -/
@[reassoc]
theorem rowHomologyIso_naturality (p : ℤ) (n : ℕ) :
    homologyMap (P.bicomplex.flip.d (n + 1) n) p ≫
        (P.rowHomologyIso p n).hom =
      (P.rowHomologyIso p (n + 1)).hom ≫
        (P.homologyResolution p).complex.d (n + 1) n := by
  apply (cancel_epi ((P.row (n + 1)).homologyπ p)).1
  calc
    (P.row (n + 1)).homologyπ p ≫
        (homologyMap (P.bicomplex.flip.d (n + 1) n) p ≫
          (P.rowHomologyIso p n).hom) =
      cyclesMap (P.bicomplex.flip.d (n + 1) n) p ≫
        (P.row n).homologyπ p ≫ (P.rowHomologyIso p n).hom := by
          rw [← Category.assoc, homologyπ_naturality, Category.assoc]
    _ = cyclesMap (P.bicomplex.flip.d (n + 1) n) p ≫
        (P.rowCyclesIso p n).hom ≫ (P.cyclesHorseshoe p).p.f n := by
          rw [P.rowHomologyIso_π p n]
    _ = (P.rowCyclesIso p (n + 1)).hom ≫
        (P.cyclesResolution p).complex.d (n + 1) n ≫
          (P.cyclesHorseshoe p).p.f n := by
          rw [← Category.assoc, P.rowCyclesIso_naturality p n, Category.assoc]
    _ = (P.rowCyclesIso p (n + 1)).hom ≫ (P.cyclesHorseshoe p).p.f (n + 1) ≫
        (P.homologyResolution p).complex.d (n + 1) n := by
          rw [← (P.cyclesHorseshoe p).p.comm (n + 1) n]
    _ = (P.row (n + 1)).homologyπ p ≫
        ((P.rowHomologyIso p (n + 1)).hom ≫
          (P.homologyResolution p).complex.d (n + 1) n) := by
          rw [← Category.assoc, ← P.rowHomologyIso_π p (n + 1), Category.assoc]

/-- Native boundaries use the kernel of the native homology projection.
The cycles and homology charts give the kernel square, and the first
horseshoe inclusion supplies its actual endpoint. -/
def rowBoundariesIso (p : ℤ) (n : ℕ) :
    (P.row n).boundaries p ≅ (P.boundaryResolution p).complex.X n :=
  kernel.mapIso ((P.row n).homologyπ p) ((P.cyclesHorseshoe p).p.f n)
      (P.rowCyclesIso p n) (P.rowHomologyIso p n) (P.rowHomologyIso_π p n) ≪≫
    (IsLimit.conePointUniqueUpToIso ((P.cyclesSpec p).componentSplitting n).fIsKernel
      (kernelIsKernel ((P.cyclesHorseshoe p).p.f n))).symm

@[reassoc]
theorem rowBoundariesIso_i (p : ℤ) (n : ℕ) :
    (P.rowBoundariesIso p n).hom ≫ (P.cyclesHorseshoe p).i.f n =
      kernel.ι ((P.row n).homologyπ p) ≫ (P.rowCyclesIso p n).hom := by
  simp only [rowBoundariesIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [IsLimit.conePointUniqueUpToIso_inv_comp]
  exact kernel.lift_ι _ _ _

/-- The native boundary chart commutes with the actual resolution map. -/
@[reassoc]
theorem rowBoundariesIso_naturality (p : ℤ) (n : ℕ) :
    boundariesMap (P.bicomplex.flip.d (n + 1) n) p ≫
        (P.rowBoundariesIso p n).hom =
      (P.rowBoundariesIso p (n + 1)).hom ≫
        (P.boundaryResolution p).complex.d (n + 1) n := by
  letI : Mono ((P.cyclesHorseshoe p).i.f n) :=
    ((P.cyclesSpec p).componentSplitting n).mono_f
  apply (cancel_mono ((P.cyclesHorseshoe p).i.f n)).1
  calc
    (boundariesMap (P.bicomplex.flip.d (n + 1) n) p ≫
        (P.rowBoundariesIso p n).hom) ≫ (P.cyclesHorseshoe p).i.f n =
      boundariesMap (P.bicomplex.flip.d (n + 1) n) p ≫
        kernel.ι ((P.row n).homologyπ p) ≫ (P.rowCyclesIso p n).hom := by
          rw [Category.assoc, P.rowBoundariesIso_i p n]
    _ = kernel.ι ((P.row (n + 1)).homologyπ p) ≫
        cyclesMap (P.bicomplex.flip.d (n + 1) n) p ≫
          (P.rowCyclesIso p n).hom := by
          rw [← Category.assoc, boundariesMap_ι, Category.assoc]
    _ = kernel.ι ((P.row (n + 1)).homologyπ p) ≫
        (P.rowCyclesIso p (n + 1)).hom ≫
          (P.cyclesResolution p).complex.d (n + 1) n := by
          rw [P.rowCyclesIso_naturality p n]
    _ = (P.rowBoundariesIso p (n + 1)).hom ≫
        (P.cyclesHorseshoe p).i.f (n + 1) ≫
          (P.cyclesResolution p).complex.d (n + 1) n := by
          rw [← Category.assoc, ← P.rowBoundariesIso_i p (n + 1), Category.assoc]
    _ = ((P.rowBoundariesIso p (n + 1)).hom ≫
        (P.boundaryResolution p).complex.d (n + 1) n) ≫
          (P.cyclesHorseshoe p).i.f n := by
          rw [(P.cyclesHorseshoe p).i.comm (n + 1) n]
          simp only [Category.assoc]

/-- The native cycles chart keeps the actual original augmentation. -/
@[reassoc]
theorem rowCyclesIso_augmentation (p : ℤ) :
    (P.rowCyclesIso p 0).hom ≫ (P.cyclesResolution p).π.f 0 =
      cyclesMap P.augmentation p := by
  have h := HomologicalComplex.congr_hom (P.termHorseshoe p).i_augmentation 0
  change (P.termHorseshoe p).i.f 0 ≫ (P.termResolution p).π.f 0 =
    (P.cyclesResolution p).π.f 0 ≫
      ((ChainComplex.single₀ C).map (A.iCycles p)).f 0 at h
  rw [ChainComplex.single₀_map_f_zero] at h
  apply (cancel_mono (A.iCycles p)).1
  rw [Category.assoc, ← h, ← Category.assoc, P.rowCyclesIso_i p 0]
  exact (cyclesMap_i P.augmentation p).symm

/-- The native homology chart keeps the actual original augmentation. -/
@[reassoc]
theorem rowHomologyIso_augmentation (p : ℤ) :
    (P.rowHomologyIso p 0).hom ≫ (P.homologyResolution p).π.f 0 =
      homologyMap P.augmentation p := by
  have h := HomologicalComplex.congr_hom (P.cyclesHorseshoe p).p_augmentation 0
  change (P.cyclesHorseshoe p).p.f 0 ≫ (P.homologyResolution p).π.f 0 =
    (P.cyclesResolution p).π.f 0 ≫
      ((ChainComplex.single₀ C).map (A.homologyπ p)).f 0 at h
  rw [ChainComplex.single₀_map_f_zero] at h
  apply (cancel_epi ((P.row 0).homologyπ p)).1
  rw [← Category.assoc, P.rowHomologyIso_π p 0, Category.assoc, h,
    ← Category.assoc, P.rowCyclesIso_augmentation p]
  exact (homologyπ_naturality P.augmentation p).symm

/-- The native boundary chart keeps the actual original augmentation. -/
@[reassoc]
theorem rowBoundariesIso_augmentation (p : ℤ) :
    (P.rowBoundariesIso p 0).hom ≫ (P.boundaryResolution p).π.f 0 =
      boundariesMap P.augmentation p := by
  have h := HomologicalComplex.congr_hom (P.cyclesHorseshoe p).i_augmentation 0
  change (P.cyclesHorseshoe p).i.f 0 ≫ (P.cyclesResolution p).π.f 0 =
    (P.boundaryResolution p).π.f 0 ≫
      ((ChainComplex.single₀ C).map (kernel.ι (A.homologyπ p))).f 0 at h
  rw [ChainComplex.single₀_map_f_zero] at h
  apply (cancel_mono (kernel.ι (A.homologyπ p))).1
  rw [Category.assoc, ← h, ← Category.assoc, P.rowBoundariesIso_i p 0,
    Category.assoc, P.rowCyclesIso_augmentation p]
  exact (boundariesMap_ι P.augmentation p).symm

end CategoryTheory.CartanEilenbergHorseshoesInt
