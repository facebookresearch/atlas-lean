/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FixedParameterLambdaModuli

/-!
# The relative Higgs bundle of a framed zero-parameter family

Simpson, *The Hodge filtration on nonabelian cohomology*, §4: at parameter zero the
Leibniz rule makes the connection operator linear, and integrability is the Higgs condition.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open _root_.CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeFramedLambdaFamilies RelativeLambdaPullbackSystems RelativeDeRhamDifferential
open AdmissibleRelativeLambdaFamilies FramedLambdaFamilyFunctor
open ProjectiveLineSystems PolarizedHiggsStability BettiCharacteristicClasses
open RationalChernZeroHiggsBundles
open GeneralLinearFrameSchemes HodgeModuliSchemes FixedParameterLambdaModuli

open AlgebraicLambdaConnections

/-- At λ = 0, an admissible family is a framed Higgs bundle. Let $X$ be an integral, Noetherian,
proper and projective complex variety, smooth of dimension $d$, with a complex point $x$ and an
ample line bundle $H$, and let $n > 0$. Families over a complex scheme $S$ are framed rank-$n$
relative λ-connections on $X \times S$ over $S$; admissibility (`IsAdmissible`) is taken for the
given pullback system with its coherence, unit-fibre comparison and fibre tests, and the given
dualizing complexes, proper pullbacks and characteristic class theory. Then for every complex scheme
$S$ and every admissible family $E$ over $S$ with constant parameter $0$, there are a framed
rank-$n$ vector bundle on $X \times S$ with an integrable relative Higgs field $\theta$ (that is,
$\theta \wedge \theta = 0$) and an isomorphism from the bundle of $E$ to it carrying the operator of
$E$ to $\theta$ and the frame of $E$ to its frame (`ZeroHiggsRealization`). -/
def zeroHiggsRealization
    (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (_projective : ProjectiveSpace.IsProjective X)
    (x : scalarBase ⟶ X) (n : ℕ) (_rank : 0 < n)
    (H : LineBundle X.left) (_ample : IsAmpleLine H)
    (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
    (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q)
    (S : ComplexScheme) (E : FixedFamily X x n P V d H D Q T.toProjectiveBundleTheory F 0 S) :
    ZeroHiggsRealization X x n P V d H D Q T.toProjectiveBundleTheory F E := by
  rcases E with ⟨⟨parameter, N, hRank, frame⟩, hAdm, hParam⟩
  change parameter = scalarParameter S 0 at hParam
  have hz : parameter = 0 := hParam.trans (map_zero _)
  cases hz.symm
  let B : RelativeHiggsFamily X x n S :=
    { object := N.object
      bundle := Eq.mp (congrArg (CurveVectorBundles.IsVectorBundle N.object) hRank) N.bundle
      theta := zeroTheta N
      integrable := zeroTheta_integrable N
      frame := frame }
  refine ⟨B, Iso.refl _, ?_, ?_⟩
  · intro U s
    simp
    rfl
  · simp [B]

end WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted
