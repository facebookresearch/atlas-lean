/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.InitialPageFiniteCycles

/-!
# Genuine infinity subobjects as finite connecting kernels and images

The original first-page isomorphism transports the recursive
infinity cycles to the intersection of the finite-left connecting
kernels, and infinity boundaries to the union of the finite incoming
connecting images. Both statements use the genuine initial-page towers.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.SpectralSequence

universe u v

namespace CategoryTheory.Abelian.SpectralObject.InitialPageFiniteCycles

variable {D : Type u} [Category.{v} D] [Abelian D]
  [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D] (X : SpectralObject D EInt)

local notation "S" => X.spectralSequence coreE₁DecreasingCohomological

/-- The genuine recursive infinity cycles retain every finite connecting kernel. -/
theorem initialCyclesInfinity_transport (p q : ℤ) :
    (Subobject.map
      (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
        ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).hom).obj
      (initialPageCyclesInfinity S (p, q)) =
      ⨅ k : ℕ, Subobject.mk (X.iCycles (cycleLeftArrow p k) (middleArrow p) (p + q)) := by
  let e := Subobject.mapIsoToOrderIso
    (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
      ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl)
  change e (⨅ k : ℕ, initialPageCycleSubobject S (p, q) k) = _
  rw [e.map_iInf]
  apply iInf_congr
  intro k
  exact initialPageCycleSubobject_transport X p q k

/-- The genuine recursive infinity boundaries retain every finite incoming image. -/
theorem initialBoundariesInfinity_transport (p q : ℤ) :
    (Subobject.map
      (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
        ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).hom).obj
      (initialPageBoundariesInfinity S (p, q)) =
      ⨆ k : ℕ, Subobject.mk (image.ι (X.δ (middleArrow p) (boundaryRightArrow p k)
        (p + q - 1) (p + q) (by omega))) := by
  let e := Subobject.mapIsoToOrderIso
    (X.spectralSequenceFirstPageXIso coreE₁DecreasingCohomological (p, q)
      ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl)
  change e (⨆ k : ℕ, initialPageBoundarySubobject S (p, q) k) = _
  rw [e.map_iSup]
  apply iSup_congr
  intro k
  exact initialPageBoundarySubobject_transport X p q k

end CategoryTheory.Abelian.SpectralObject.InitialPageFiniteCycles
