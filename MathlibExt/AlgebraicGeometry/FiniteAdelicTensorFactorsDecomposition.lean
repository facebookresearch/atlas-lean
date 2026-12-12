/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Noetherian
public import Mathlib.RingTheory.TensorProduct.Finite
public import MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors

/-!
# Local Artinian factors of a finite field tensor product

After exchanging tensor factors, `F ⊗[K] E` is finite-dimensional over `F`, hence Artinian.
Its prime localizations form a finite product isomorphic to the whole algebra, not merely its
reduction. Each localization is a quotient of the tensor algebra and so is finite-dimensional.

Sources: The Stacks Project, Lemmas 10.53.2 and 10.53.6 (Tags 00J5 and 00JB).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors

open MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors
open scoped TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Split the actual finite tensor algebra into its local Artinian factors. -/
public def completedTensorFactors (K E F : Type) [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [FiniteDimensional K E] : Factorization K E F := by
  let A := F ⊗[K] E
  letI : IsArtinianRing A := isArtinian_of_tower F inferInstance
  letI (p : PrimeSpectrum A) : FiniteDimensional F (Localization.AtPrime p.asIdeal) :=
    Module.Finite.of_surjective (Algebra.algHom F A (Localization.AtPrime p.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective p.asIdeal.primeCompl _)
  exact
    { index := PrimeSpectrum A
      finiteIndex := Fintype.ofFinite _
      factor := fun p ↦ Localization.AtPrime p.asIdeal
      noetherian := fun p ↦ IsNoetherianRing.of_finite F (Localization.AtPrime p.asIdeal)
      decomposition := (Algebra.TensorProduct.commRight K F E).symm.trans
        ((PrimeSpectrum.toPiLocalizationEquiv A).restrictScalars F) }

end WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors
