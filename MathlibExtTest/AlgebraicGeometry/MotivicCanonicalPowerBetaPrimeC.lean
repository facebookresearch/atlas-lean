/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicCanonicalPowerBetaPrimeC
import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesBocksteinEqReducedIntegral

/-!
# Tests for the Bockstein of the based prime class

At $ℓ = 2$, an independently computed mod-$2$ boundary is zero when the supplied integral Euler
class is zero. A separate example exercises the public equality with the mod-$2$ Euler class.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.MotivicCanonicalPowerBetaPrimeC

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels
open MotivicRealizationComparisons MotivicAffineQuotientModels MotivicAffineTateComparisons
open MotivicCycleProducts MotivicTensorOperations MotivicCohomologyProducts MotivicPointedProducts
open GeneralMotivicBundleThom MotivicFinitePermutationModels
open MotivicGeometricClassifyingSpaces MotivicPrimeClassGeometry MotivicPrimeClasses
open MotivicBocksteinModels MotivicTorusClassModels
open WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted (beta_prime_c)
open WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted (bockstein_eq_reduced_integral)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R₀ : RepresentableSystem D₀ G₀} {S₀ : TransferSheafificationModel D₀ G₀}
  (T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀))
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R₀) (S := S₀) T N)
  (I : KInjectiveResolutionSystem k) (Q : PointedSimplicialModuleFunctor k)
  (F : ReducedFreeNisSystem k) (J : ReducedFreeAdjunction F Q)
  (Msec : ModuleSectionSystem Q)
  (V : AffineTateMapSystem (N := N) (B := B) (I := I) (Q := Q))
  (T₀ : AffineThomCycleSections (D₀ := D₀) (G := G₀) (P := P)
    (A := A) (R := R₀) (N := N) (Q := Q) (M := Msec))
  [ConstantGroupGeometry (k := k) (H := Equiv.Perm (Fin 2))]
  {G : GeometricApproximation (k := k) (H := Equiv.Perm (Fin 2))}
  (Eprime : PrimeThomDiagram G) (point : BasedApproximation P G)
  (t : GlobalPrimeThomClass N B I Q F J V T₀ Eprime)
  (delta : CoefficientConeSource B (integralSequence 2) (primeWeight 2))
  (c : BasedIntegralLift N B I Q F J V T₀ Eprime point t delta)
  (betaSource : CoefficientConeSource B (modSequence 2) (primeWeight 2))
  (hdegree : cDegree 2 + 1 = dDegree 2)

-- The zero Euler class gives a zero mod-2 boundary, without using `beta_prime_c`.
example (hEuler : integralD N B I Q F J V T₀ Eprime t = 0) :
    regrade N (B := B) (R₁ := F) (geometricClassifyingSpace G) (ModCoefficients 2) hdegree rfl
      (bockstein B 2 F (geometricClassifyingSpace G) (cDegree 2) (primeWeight 2)
        betaSource c.value) = 0 := by
  rw [bockstein_eq_reduced_integral B 2 F (geometricClassifyingSpace G)
    (cDegree 2) (primeWeight 2) delta betaSource c.value, regrade_coefficientMap,
    c.integralBoundary, hEuler, coefficientMap_zero]

example [PerfectField k] {J₀ : TorusConcatenation A}
    {M₀ : SingularCycleProduct (S := S₀) N T J₀} {EZ : EilenbergZilberModel N}
    {V₀ : NegativeTensorComparison N}
    (K₀ : CoefficientMultiplicationSystem N T B M₀ EZ V₀)
    (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)
    (S : DerivedTensorShifts N F₀ D) (M₁ : ReducedSmashComultiplication N F)
    (hF : IsFreeTensorComparison N F₀ D F)
    (Kt : PointedTateProducts N B I Q F J K₀ F₀ D S M₁ hF)
    (Et : AffineCycleProduct (D := D₀) (G := G₀) (P := P) (A := A) (R := R₀) N Q E Msec)
    (O : MotivicTateThomModels.TorusOpenAffine (P := P) (A := A))
    (Raff : MotivicTateThomModels.RelativeA1CofiberSource O)
    (Caff : MotivicCofiberComparisons.CofiberChainSource F
      (MotivicTateThomModels.relativeTorusMap O))
    (Lt : TorusCycleLinearization (S := S₀) T F)
    (Zi : IntegerCoefficientInclusions (N := N) (T := T) (B := B))
    (source : CanonicalAffineSource N B I Q F J V T₀ K₀ F₀ D S M₁ hF Kt Et O Raff Caff Lt Zi)
    (hchar : (2 : k) ≠ 0) :
    regrade N (B := B) (R₁ := F) (geometricClassifyingSpace G) (ModCoefficients 2) hdegree rfl
      (bockstein B 2 F (geometricClassifyingSpace G) (cDegree 2) (primeWeight 2)
        betaSource c.value) = d N B I Q F J V T₀ Eprime t :=
  beta_prime_c T N B I Q F J Msec V T₀ K₀ F₀ D S M₁ hF Kt Et O Raff Caff Lt Zi
    Eprime point t delta c source hchar betaSource

end MathlibExtTest.AlgebraicGeometry.MotivicCanonicalPowerBetaPrimeC
