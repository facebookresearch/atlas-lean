/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The two boundary sequences in every integer degree

The boundary object is the actual kernel of the native homology projection.
These are the two short exact sequences used by the horseshoe construction;
the outgoing quotient retains its factorization of the original differential.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual boundary--cycle--homology sequence. -/
def boundariesCyclesShortComplexInt (A : ChainComplex C ℤ) (p : ℤ) :
    ShortComplex C :=
  ShortComplex.mk (kernel.ι (A.homologyπ p)) (A.homologyπ p)
    (kernel.condition _)

theorem boundariesCyclesShortComplexInt_shortExact
    (A : ChainComplex C ℤ) (p : ℤ) :
    (A.boundariesCyclesShortComplexInt p).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := by dsimp [boundariesCyclesShortComplexInt]; infer_instance
  epi_g := by dsimp [boundariesCyclesShortComplexInt]; infer_instance

/-- The outgoing differential image is the native boundary object in the
preceding chain degree. -/
def outgoingImageBoundariesIsoInt (A : ChainComplex C ℤ) (p : ℤ) :
    Abelian.image (A.d p (p - 1)) ≅ A.boundaries (p - 1) := by
  simpa only [ChainComplex.prev, sub_add_cancel] using
    A.incomingImageKernelIso (p - 1)

/-- The actual differential followed by its image-to-boundary chart. -/
def toBoundariesInt (A : ChainComplex C ℤ) (p : ℤ) :
    A.X p ⟶ A.boundaries (p - 1) :=
  Abelian.factorThruImage (A.d p (p - 1)) ≫
    (A.outgoingImageBoundariesIsoInt p).hom

instance toBoundariesInt_epi (A : ChainComplex C ℤ) (p : ℤ) :
    Epi (A.toBoundariesInt p) := by
  dsimp [toBoundariesInt]
  infer_instance

@[reassoc]
theorem outgoingImageBoundariesIsoInt_hom_ι
    (A : ChainComplex C ℤ) (p : ℤ) :
    (A.outgoingImageBoundariesIsoInt p).hom ≫
        kernel.ι (A.homologyπ (p - 1)) =
      A.boundaryCyclesMap p (p - 1) := by
  simpa only [ChainComplex.prev, sub_add_cancel] using
    A.incomingImageKernelIso_hom_ι (p - 1)

@[reassoc]
theorem toBoundariesInt_iCycles (A : ChainComplex C ℤ) (p : ℤ) :
    A.toBoundariesInt p ≫ kernel.ι (A.homologyπ (p - 1)) ≫
        A.iCycles (p - 1) = A.d p (p - 1) := by
  simp only [toBoundariesInt, Category.assoc,
    outgoingImageBoundariesIsoInt_hom_ι_assoc, boundaryCyclesMap_i,
    Abelian.image.fac]

/-- The actual cycles--term--outgoing-boundaries sequence. -/
def cyclesTermBoundariesShortComplexInt (A : ChainComplex C ℤ) (p : ℤ) :
    ShortComplex C :=
  ShortComplex.mk (A.iCycles p) (A.toBoundariesInt p) (by
    simp only [toBoundariesInt, ← Category.assoc]
    rw [(A.cyclesImageSequence p (p - 1)).zero, zero_comp])

def cyclesTermBoundariesShortComplexIntIso
    (A : ChainComplex C ℤ) (p : ℤ) :
    A.cyclesImageSequence p (p - 1) ≅
      A.cyclesTermBoundariesShortComplexInt p :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (A.outgoingImageBoundariesIsoInt p)
    (by simp [cyclesTermBoundariesShortComplexInt, cyclesImageSequence])
    (by simp [cyclesTermBoundariesShortComplexInt, cyclesImageSequence,
      toBoundariesInt])

theorem cyclesTermBoundariesShortComplexInt_shortExact
    (A : ChainComplex C ℤ) (p : ℤ) :
    (A.cyclesTermBoundariesShortComplexInt p).ShortExact :=
  ShortComplex.shortExact_of_iso (A.cyclesTermBoundariesShortComplexIntIso p)
    (A.cyclesImageSequence_shortExact p (p - 1) (ChainComplex.next ℤ p))

/-- The outgoing projection in successor notation. -/
def toBoundariesSuccInt (A : ChainComplex C ℤ) (p : ℤ) :
    A.X (p + 1) ⟶ A.boundaries p := by
  simpa only [add_sub_cancel_right] using A.toBoundariesInt (p + 1)

@[reassoc]
theorem toBoundariesSuccInt_iCycles (A : ChainComplex C ℤ) (p : ℤ) :
    A.toBoundariesSuccInt p ≫ kernel.ι (A.homologyπ p) ≫
        A.iCycles p = A.d (p + 1) p := by
  simpa only [add_sub_cancel_right] using A.toBoundariesInt_iCycles (p + 1)

end HomologicalComplex
