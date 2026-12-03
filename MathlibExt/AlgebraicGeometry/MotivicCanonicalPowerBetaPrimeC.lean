/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicCohomologyCoefficientChange
public import MathlibExt.AlgebraicGeometry.MotivicPrimeClasses
import MathlibExt.AlgebraicGeometry.MotivicPowerCycleSourcesBocksteinEqReducedIntegral

/-!
# The mod-ℓ Bockstein of the based prime class

Over a perfect field $k$ and for a prime $ℓ$ invertible in $k$, take the given motivic interface
and independent affine/Tate comparison data, a geometric approximation of $BS_ℓ$ with its base
point and global Thom class of the permutation cokernel bundle, and the integral and mod-$ℓ$
coefficient cone data. If $c$ is a based lift of the integral Euler class, then its mod-$ℓ$
Bockstein is the mod-$ℓ$ Euler class $d$. This is the reduction of the integral boundary equation;
it does not require constructing the lift or choosing a primitive root of unity.

## References

* Vladimir Voevodsky, *Reduced power operations in motivic cohomology*, Publications Mathématiques
  de l'IHÉS **98** (2003), 1–57, https://doi.org/10.1007/s10240-003-0009-z. Theorem 6.14 (pp. 23–24)
  gives the integral boundary equation, §8 (p. 29) specifies the mod-$ℓ$ Bockstein, and the proof of
  Lemma 9.6 (p. 33) uses the identity $β(c) = d$.
-/

set_option autoImplicit false

public section

namespace MathlibExt.AlgebraicGeometry.MotivicPrimeClasses

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes EffectiveMotivicComplexModels PointedMotivicModels
open ReducedMotivicCohomologyModels
open MotivicRealizationComparisons MotivicAffineQuotientModels MotivicAffineTateComparisons
open MotivicCycleProducts MotivicTensorOperations MotivicCohomologyProducts MotivicPointedProducts
open GeneralMotivicBundleThom MotivicFinitePermutationModels
open MotivicGeometricClassifyingSpaces MotivicPrimeClassGeometry
open MotivicBocksteinModels MotivicTorusClassModels
open WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted (bockstein_eq_reduced_integral)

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
  {J₀ : TorusConcatenation A}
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
  {ell : ℕ} [Fact ell.Prime]
  [Gprime : ConstantGroupGeometry (k := k) (H := Equiv.Perm (Fin ell))]
  {G : GeometricApproximation (k := k) (H := Equiv.Perm (Fin ell))}
  (Eprime : PrimeThomDiagram G) (point : BasedApproximation P G)
  (t : GlobalPrimeThomClass N B I Q F J V T₀ Eprime)
  (delta : CoefficientConeSource B (integralSequence ell) (primeWeight ell))
  (c : BasedIntegralLift N B I Q F J V T₀ Eprime point t delta)

/-- $β(c) = d$ (Voevodsky, §6): over a perfect field $k$, for a prime $ℓ$ invertible in $k$, the
given motivic interface data (whose comparison maps
$\mathbb{Z}_{tr}(\mathbb{A}^m)/\mathbb{Z}_{tr}(\mathbb{A}^m - 0) \otimes M \to K(M(m), 2m)$ are
assumed to be motivic weak equivalences, natural in $M$, multiplicative and normalized in rank one)
and the given mod-$ℓ$ Bockstein data `betaSource`, the Bockstein of `c`, the given based lift of
the integral Euler class (for a base point of the geometric approximation of $BS_ℓ$, a universal
Thom class `t` of its permutation bundle diagram and integral Bockstein data `delta`), is the
mod-$ℓ$ Euler class $d$ (the reduction mod $ℓ$ of the pullback of `t` along the zero section) in
$\tilde H^{2ℓ-2, ℓ-1}(BS_ℓ, \mathbb Z/ℓ)$. -/
theorem beta_prime_c [PerfectField k]
    (independentCanonicalAffineSource : CanonicalAffineSource N B I Q F J V T₀ K₀ F₀ D S M₁ hF
      Kt Et O Raff Caff Lt Zi) (hchar : (ell : k) ≠ 0)
    (betaSource : CoefficientConeSource B (modSequence ell) (primeWeight ell)) :
    regrade N (B := B) (R₁ := F) (geometricClassifyingSpace G) (ModCoefficients ell)
      (show cDegree ell + 1 = dDegree ell from by simp [cDegree]) rfl
      (bockstein B ell F (geometricClassifyingSpace G) (cDegree ell) (primeWeight ell)
        betaSource c.value) = d N B I Q F J V T₀ Eprime t := by
  -- The comparison uses only the two coefficient cones and the given based lift.
  have _source := independentCanonicalAffineSource
  have _characteristic := hchar
  rw [bockstein_eq_reduced_integral B ell F (geometricClassifyingSpace G)
    (cDegree ell) (primeWeight ell) delta betaSource c.value, regrade_coefficientMap,
    c.integralBoundary, d]

end MathlibExt.AlgebraicGeometry.MotivicPrimeClasses
