/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds

@[expose] public section

/-!
# Restriction exponent for the unit two-sphere

This file formalizes Optimization Problem 46a. It defines all exact upper-bound
rows and Stein's conjectured value. The Fourier extension estimate on the unit
sphere, the infimal finite admissible exponent, and the lower-bound row are
defined in `MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds`.
The historical analytic bounds in this file are recorded as propositions, not
asserted as proved theorems. The theorem `lowerBoundThree_holds` is proved in
`MathlibExt.Analysis.SphereRestrictionExponentLowerBoundThreeHolds`.

Frozen source: Optimization Problems `constants/46a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/--
The source's explicit Stein--Tomas refinement: the exponent-four estimate has
an `L²(S²)` norm on the right-hand side.
-/
def SteinTomasL2Estimate : Prop :=
  ∃ C : ENNReal, C < ⊤ ∧ ∀ f : AmbientSpace → ℂ,
    MemLp f 2 surfaceMeasure →
      (∀ x : AmbientSpace,
        Integrable
          (fun y => (Real.fourierChar (-(inner ℝ y x)) : ℂ) * f y)
          surfaceMeasure) ∧
      eLpNorm (extension f) 4 volume ≤ C * eLpNorm f 2 surfaceMeasure

/-- The trivial endpoint estimate at `p = ∞`. -/
def upperBoundInfinity : Prop := ExtensionEstimate ⊤

/-- Stein's 1967 row: `C₄₆ ≤ 6`. -/
def upperBoundSix : Prop := restrictionExponent ≤ (6 : ENNReal)

/-- The Stein--Tomas row: `C₄₆ ≤ 4`. -/
def upperBoundFour : Prop := restrictionExponent ≤ (4 : ENNReal)

/-- Bourgain's row: `C₄₆ ≤ 4 - 2/15`. -/
def upperBoundFourSubTwoFifteenths : Prop :=
  restrictionExponent ≤ (4 : ENNReal) - 2 / 15

/-- Wolff and Moyua--Vargas--Vega's row: `C₄₆ ≤ 4 - 2/11`. -/
def upperBoundFourSubTwoElevenths : Prop :=
  restrictionExponent ≤ (4 : ENNReal) - 2 / 11

/-- Tao--Vargas--Vega's row: `C₄₆ ≤ 4 - 2/9`. -/
def upperBoundFourSubTwoNinths : Prop :=
  restrictionExponent ≤ (4 : ENNReal) - 2 / 9

/-- Tao--Vargas's row: `C₄₆ ≤ 4 - 2/7`. -/
def upperBoundFourSubTwoSevenths : Prop :=
  restrictionExponent ≤ (4 : ENNReal) - 2 / 7

/-- Tao and Bourgain--Guth's row: `C₄₆ ≤ 10/3`. -/
def upperBoundTenThirds : Prop :=
  restrictionExponent ≤ (10 : ENNReal) / 3

/-- Guth's row: `C₄₆ ≤ 13/4`. -/
def upperBoundThirteenFourths : Prop :=
  restrictionExponent ≤ (13 : ENNReal) / 4

/-- Wang's row: `C₄₆ ≤ 3 + 3/13`. -/
def upperBoundThreeAddThreeThirteenths : Prop :=
  restrictionExponent ≤ (3 : ENNReal) + 3 / 13

/-- Wang--Wu's 2022 row: `C₄₆ ≤ 3 + 3/14`. -/
def upperBoundThreeAddThreeFourteenths : Prop :=
  restrictionExponent ≤ (3 : ENNReal) + 3 / 14

/-- Wang--Wu's 2024 row: `C₄₆ ≤ 22/7`. -/
def upperBoundTwentyTwoSevenths : Prop :=
  restrictionExponent ≤ (22 : ENNReal) / 7

/-- Stein's conjectured sharp value `C₄₆ = 3`. -/
def conjectureRestrictionExponentEqThree : Prop :=
  restrictionExponent = (3 : ENNReal)

/--
The statement that the trivial endpoint row holds: the extension estimate at `p = ∞`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `∞` (trivial).
-/
public theorem_wanted upperBoundInfinity_holds : upperBoundInfinity

/--
The statement that Stein's 1967 row holds: `C₄₆ ≤ 6`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `6`: E. M. Stein (1967), as it appears in C. Fefferman, Inequalities for strongly
singular convolution operators, Acta Math. 124 (1970), 9–36.
-/
public theorem_wanted upperBoundSix_holds : upperBoundSix

/--
The statement that the Stein--Tomas row holds: `C₄₆ ≤ 4`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4`: P. A. Tomas, A restriction theorem for the Fourier transform, Bull. Amer. Math.
Soc. 81 (1975), no. 2, 477–478; E. M. Stein, Harmonic Analysis: Real-Variable Methods,
Orthogonality, and Oscillatory Integrals, Princeton Math. Ser. 43, Princeton University Press, 1993.
-/
public theorem_wanted upperBoundFour_holds : upperBoundFour

/--
The statement that Bourgain's row holds: `C₄₆ ≤ 4 - 2/15`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4 - 2/15`: J. Bourgain, On the restriction and multiplier problems in ℝ³, in
Geometric Aspects of Functional Analysis (Israel Seminar 1989–90), Lecture Notes in Math. 1469,
Springer, 1991, 179–191; Proposition 2.15 of its IHES preprint M/90/74 (1990) proves the extension
bound for every `p > 58/15`.
-/
public theorem_wanted upperBoundFourSubTwoFifteenths_holds : upperBoundFourSubTwoFifteenths

/--
The statement that Wolff and Moyua--Vargas--Vega's row holds: `C₄₆ ≤ 4 - 2/11`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4 - 2/11`: T. Wolff, An improved bound for Kakeya type maximal functions, Rev. Mat.
Iberoam. 11 (1995), no. 3, 651–674; A. Moyua, A. Vargas and L. Vega, Schrödinger maximal function
and restriction properties of the Fourier transform, Int. Math. Res. Not. 1996, no. 16, 793–815.
-/
public theorem_wanted upperBoundFourSubTwoElevenths_holds : upperBoundFourSubTwoElevenths

/--
The statement that Tao--Vargas--Vega's row holds: `C₄₆ ≤ 4 - 2/9`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4 - 2/9`: T. Tao, A. Vargas and L. Vega, A bilinear approach to the restriction and
Kakeya conjectures, J. Amer. Math. Soc. 11 (1998), no. 4, 967–1000.
-/
public theorem_wanted upperBoundFourSubTwoNinths_holds : upperBoundFourSubTwoNinths

/--
The statement that Tao--Vargas's row holds: `C₄₆ ≤ 4 - 2/7`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4 - 2/7`: T. Tao and A. Vargas, A bilinear approach to cone multipliers I.
Restriction estimates, Geom. Funct. Anal. 10 (2000), no. 1, 185–215.
-/
public theorem_wanted upperBoundFourSubTwoSevenths_holds : upperBoundFourSubTwoSevenths

/--
The statement that Tao and Bourgain--Guth's row holds: `C₄₆ ≤ 10/3`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `10/3`: T. Tao, A sharp bilinear restriction estimate for paraboloids, Geom. Funct.
Anal. 13 (2003), no. 6, 1359–1384; J. Bourgain and L. Guth, Bounds on oscillatory integral operators
based on multilinear estimates, Geom. Funct. Anal. 21 (2011), no. 6, 1239–1295.
-/
public theorem_wanted upperBoundTenThirds_holds : upperBoundTenThirds

/--
The statement that Guth's row holds: `C₄₆ ≤ 13/4`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `13/4`: L. Guth, A restriction estimate using polynomial partitioning, J. Amer.
Math. Soc. 29 (2016), no. 2, 371–413.
-/
public theorem_wanted upperBoundThirteenFourths_holds : upperBoundThirteenFourths

/--
The statement that Wang's row holds: `C₄₆ ≤ 3 + 3/13`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `3 + 3/13`: H. Wang, A restriction estimate in ℝ³ using brooms, Duke Math. J. 171
(2022), no. 8, 1749–1822.
-/
public theorem_wanted upperBoundThreeAddThreeThirteenths_holds : upperBoundThreeAddThreeThirteenths

/--
The statement that Wang--Wu's 2022 row holds: `C₄₆ ≤ 3 + 3/14`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `3 + 3/14`: H. Wang and S. Wu, An improved restriction estimate in ℝ³,
arXiv:2210.03878 (2022), an unrefereed preprint.
-/
public theorem_wanted upperBoundThreeAddThreeFourteenths_holds : upperBoundThreeAddThreeFourteenths

/--
The statement that Wang--Wu's 2024 row holds: `C₄₆ ≤ 22/7`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `22/7`: H. Wang and S. Wu, Restriction estimates using decoupling theorems and
two-ends Furstenberg inequalities, arXiv:2411.08871 (2024), an unrefereed preprint.
-/
public theorem_wanted upperBoundTwentyTwoSevenths_holds : upperBoundTwentyTwoSevenths

/--
The statement that `C₄₆ = 3`: Stein's restriction conjecture for the unit two-sphere.

Optimization Problems `constants/46a.md` (at commit `f2042cd6`, 5 November 2026) lists the lower
bound `3` as "Conjectured to be sharp [Ste1979]" and gives `22/7` as its best upper bound, from an
unrefereed preprint of H. Wang and S. Wu.

OpenAI's preprint *Local smoothing for the Euclidean wave equation* (OpenAI Math Release, 25 October
2026), an unrefereed manuscript, claims Fourier extension estimates for the sphere "throughout the
interior of the conjectured range" (its abstract and Section 9).

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
lower-bound row `3`, "Conjectured to be sharp [Ste1979]": E. M. Stein, Some problems in harmonic
analysis, in Harmonic analysis in Euclidean spaces, Proc. Sympos. Pure Math. 35, Part 1, Amer. Math.
Soc., 1979, 3–20.
-/
public theorem_wanted conjectureRestrictionExponentEqThree_holds : conjectureRestrictionExponentEqThree

/--
The statement that the Stein--Tomas `L²` estimate holds: the Fourier extension from the unit
two-sphere is bounded from `L²(S²)` to `L⁴(ℝ³)`.

Source: Optimization Problems `constants/46a.md` at `f2042cd6e5b4b70634ebd41b9e45282ae982ee6c`,
upper-bound row `4` ("From the Stein–Tomas theorem") and its note that in the Tomas–Stein theorem
the right-hand side can be the `L²(S²)` norm: P. A. Tomas, A restriction theorem for the Fourier
transform, Bull. Amer. Math. Soc. 81 (1975), no. 2, 477–478; E. M. Stein, Harmonic Analysis:
Real-Variable Methods, Orthogonality, and Oscillatory Integrals, Princeton Math. Ser. 43, Princeton
University Press, 1993.
-/
public theorem_wanted SteinTomasL2Estimate_holds : SteinTomasL2Estimate

end MathlibExt.Analysis.SphereRestrictionExponentWanted
