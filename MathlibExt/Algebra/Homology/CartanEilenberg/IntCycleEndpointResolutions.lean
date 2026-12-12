/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntNativeEndpointProjectivity

/-!
# Projective resolutions of cycles and opcycles

An integer Cartan–Eilenberg resolution gives projective resolutions of the cycles and opcycles
of its input complex. The cycle augmentation comes from the boundary and homology columns. The
opcycle augmentation follows from the short exact sequence of boundary, term and opcycle
columns and its homology sequence.

The terms of both resolutions are projective by the boundary and homology resolution fields.
Each augmentation is induced by the given resolution map in degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℤ)

/-- The boundary inclusion and opcycle quotient at a degree of an integer chain complex. -/
def boundariesTermOpcyclesSequence (p : ℤ) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (K.homologyπ p) ≫ K.iCycles p) (K.pOpcycles p) (by
    rw [assoc, ← K.homology_π_ι, kernel.condition_assoc, zero_comp])

/-- The boundaries are the kernel of the opcycle quotient, giving a short exact sequence with
the degree object. -/
theorem boundariesTermOpcyclesSequence_shortExact (p : ℤ) :
    (K.boundariesTermOpcyclesSequence p).ShortExact := by
  let S := K.boundariesTermOpcyclesSequence p
  have hker : IsLimit (KernelFork.ofι S.f S.zero) := by
    apply KernelFork.IsLimit.ofι'
    intro X k hk
    change k ≫ K.pOpcycles p = 0 at hk
    have hk' : k ≫ K.d p ((ComplexShape.down ℤ).next p) = 0 := by
      rw [← K.p_fromOpcycles, ← assoc, hk, zero_comp]
    let z := K.liftCycles k ((ComplexShape.down ℤ).next p) rfl hk'
    have hz : z ≫ K.homologyπ p = 0 := by
      dsimp only [z]
      rw [← cancel_mono (K.homologyι p)]
      rw [assoc, K.homology_π_ι, ← assoc, liftCycles_i, hk, zero_comp]
    refine ⟨kernel.lift (K.homologyπ p) z hz, ?_⟩
    change kernel.lift (K.homologyπ p) z hz ≫ kernel.ι (K.homologyπ p) ≫
      K.iCycles p = k
    rw [kernel.lift_ι_assoc]
    exact K.liftCycles_i k _ rfl hk'
  exact ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel hker)
    inferInstance inferInstance

end HomologicalComplex


namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Opcycles of the horizontal rows, with the induced differential in nonnegative resolution
degrees. -/
def hOpcycles
    (P : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (p : ℤ) : ChainComplex C ℕ :=
  ChainComplex.of (fun n : ℕ => (P.flip.X (n : ℤ)).opcycles p)
    (fun n : ℕ => opcyclesMap (P.flip.d ((n + 1 : ℕ) : ℤ) (n : ℤ)) p)
    (fun n : ℕ => by
      rw [← opcyclesMap_comp, HomologicalComplex.d_comp_d, opcyclesMap_zero])

/-- The degreewise opcycle quotients define a morphism from the term column to the opcycle
column. -/
def hColumnToOpcycles (P : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (p : ℤ) :
    colCx P p ⟶ hOpcycles P p where
  f n := (P.flip.X (n : ℤ)).pOpcycles p
  comm' i j _ := by
    symm
    exact p_opcyclesMap (P.flip.d (i : ℤ) (j : ℤ)) p

/-- The short complex of boundary, term and opcycle columns. -/
def hBoundariesColumnOpcyclesSequence
    (P : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (p : ℤ) :
    ShortComplex (ChainComplex C ℕ) :=
  ShortComplex.mk (hBoundariesToCycles P p ≫ hCyclesToColumn P p)
    (hColumnToOpcycles P p) (by
      ext n
      exact (boundariesTermOpcyclesSequence (P.flip.X (n : ℤ)) p).zero)

theorem hBoundariesColumnOpcyclesSequence_shortExact
    (P : HomologicalComplex₂ C (.down ℤ) (.down ℤ)) (p : ℤ) :
    (hBoundariesColumnOpcyclesSequence P p).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact boundariesTermOpcyclesSequence_shortExact (P.flip.X (n : ℤ)) p

end HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- The cycle column with its induced augmentation is a projective resolution of the input
cycles. -/
def cyclesResolution (p : ℤ) : ProjectiveResolution (A.cycles p) where
  complex := hCycles Q.bicomplex p
  projective n := Q.nativeRowCycles_projective n p
  π := Q.cyclesAugmentation p
  quasiIso := Q.quasiIso_cyclesAugmentation p

/-- The augmentation of the opcycle column, induced by the resolution map in degree zero. -/
def opcyclesAugmentation (p : ℤ) :
    hOpcycles Q.bicomplex p ⟶ (ChainComplex.single₀ C).obj (A.opcycles p) :=
  (ChainComplex.toSingle₀Equiv (hOpcycles Q.bicomplex p) (A.opcycles p)).symm
    ⟨opcyclesMap Q.aug p, by
      change opcyclesMap (Q.bicomplex.flip.d 1 0) p ≫ opcyclesMap Q.aug p = 0
      rw [← opcyclesMap_comp, Q.verticalMap_aug, opcyclesMap_zero]⟩

@[simp]
theorem opcyclesAugmentation_f_zero (p : ℤ) :
    (Q.opcyclesAugmentation p).f 0 = opcyclesMap Q.aug p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private def singleBoundariesTermOpcyclesSequence (p : ℤ) :
    ShortComplex (ChainComplex C ℕ) :=
  (A.boundariesTermOpcyclesSequence p).map (ChainComplex.single₀ C)

private def boundariesTermOpcyclesAugmentation (p : ℤ) :
    hBoundariesColumnOpcyclesSequence Q.bicomplex p ⟶
      singleBoundariesTermOpcyclesSequence (A := A) p where
  τ₁ := Q.boundariesAug p
  τ₂ := Q.columnAugmentation p
  τ₃ := Q.opcyclesAugmentation p
  comm₁₂ := by
    apply (ChainComplex.toSingle₀Equiv (hBoundaries Q.bicomplex p) (A.X p)).injective
    apply Subtype.ext
    change (Q.boundariesAug p).f 0 ≫
      ((ChainComplex.single₀ C).map (kernel.ι (A.homologyπ p) ≫ A.iCycles p)).f 0 =
        (kernel.ι ((Q.bicomplex.flip.X 0).homologyπ p) ≫
          (Q.bicomplex.flip.X 0).iCycles p) ≫ (Q.columnAugmentation p).f 0
    rw [Q.boundaries_aug_zero, Q.columnAugmentation_f_zero, ChainComplex.single₀_map_f_zero]
    simp only [assoc, boundariesMap_ι_assoc, cyclesMap_i]
  comm₂₃ := by
    apply (ChainComplex.toSingle₀Equiv (colCx Q.bicomplex p) (A.opcycles p)).injective
    apply Subtype.ext
    change (Q.columnAugmentation p).f 0 ≫
      ((ChainComplex.single₀ C).map (A.pOpcycles p)).f 0 =
        (Q.bicomplex.flip.X 0).pOpcycles p ≫ (Q.opcyclesAugmentation p).f 0
    rw [Q.columnAugmentation_f_zero, Q.opcyclesAugmentation_f_zero,
      ChainComplex.single₀_map_f_zero]
    exact (p_opcyclesMap Q.aug p).symm

/-- The opcycle augmentation is a quasi-isomorphism by the homology sequence of the
boundary–term–opcycle short exact sequences. -/
theorem quasiIso_opcyclesAugmentation (p : ℤ) : QuasiIso (Q.opcyclesAugmentation p) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    (Q.boundariesTermOpcyclesAugmentation p)
    (hBoundariesColumnOpcyclesSequence_shortExact Q.bicomplex p)
    ((A.boundariesTermOpcyclesSequence_shortExact p).map_of_exact (ChainComplex.single₀ C))
    (Q.quasiIso_boundariesAug p) (Q.quasiIso_columnAugmentation p)

/-- The opcycle column with its induced augmentation is a projective resolution of the input
opcycles. -/
def opcyclesResolution (p : ℤ) : ProjectiveResolution (A.opcycles p) where
  complex := hOpcycles Q.bicomplex p
  projective n := Q.nativeRowOpcycles_projective n p
  π := Q.opcyclesAugmentation p
  quasiIso := Q.quasiIso_opcyclesAugmentation p

end CategoryTheory.CartanEilenbergResolutionInt
