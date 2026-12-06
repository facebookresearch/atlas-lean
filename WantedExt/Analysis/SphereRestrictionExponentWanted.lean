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

@[expose] public section

/-!
# Restriction exponent for the unit two-sphere

This file formalizes Optimization Problem 46a. It defines the Fourier
extension estimate on the unit sphere, the infimal finite admissible exponent,
all exact upper-bound rows, the lower-bound row, and Stein's conjectured value.
The historical analytic bounds are recorded as propositions, not asserted as
proved theorems.

Frozen source: Optimization Problems `constants/46a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`.
-/

noncomputable section

open scoped ENNReal
open MeasureTheory

namespace MathlibExt.Analysis.SphereRestrictionExponentWanted

/-- Three-dimensional real Euclidean space. -/
abbrev AmbientSpace := EuclideanSpace ℝ (Fin 3)

/-- The unit two-sphere in three-dimensional Euclidean space. -/
def unitSphere : Set AmbientSpace := Metric.sphere 0 1

/-- Standard two-dimensional Euclidean Hausdorff measure restricted to the unit sphere. -/
def surfaceMeasure : Measure AmbientSpace :=
  (Measure.euclideanHausdorffMeasure 2).restrict unitSphere

/--
The Fourier extension of a complex-valued representative on the sphere, with
Mathlib's `exp (-2π i ⟨x, y⟩)` Fourier convention.
-/
def extension (f : AmbientSpace → ℂ) : AmbientSpace → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar surfaceMeasure
    (innerₗ AmbientSpace) f

/--
The global extension estimate at exponent `p`. The finite constant can depend
on `p`, but it is chosen before and uniformly over every `L∞(S²)`
representative. The integrability conjunct makes explicit that the canonical
Bochner integral is genuine for every source-domain function; it is a
conclusion, not an added restriction on the quantified functions.
-/
def ExtensionEstimate (p : ENNReal) : Prop :=
  ∃ C : ENNReal, C < ⊤ ∧ ∀ f : AmbientSpace → ℂ,
    MemLp f ⊤ surfaceMeasure →
      (∀ x : AmbientSpace,
        Integrable
          (fun y => (Real.fourierChar (-(inner ℝ y x)) : ℂ) * f y)
          surfaceMeasure) ∧
      eLpNorm (extension f) p volume ≤ C * eLpNorm f ⊤ surfaceMeasure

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

/-- A finite exponent in the standard normed `Lᵖ` range satisfying the extension estimate. -/
def FiniteAdmissibleExponent (p : ENNReal) : Prop :=
  p ≠ ⊤ ∧ 1 ≤ p ∧ ExtensionEstimate p

/-- The finite admissible exponents whose infimum is optimized. -/
def admissibleExponents : Set ENNReal :=
  {p | FiniteAdmissibleExponent p}

/--
The source constant `C₄₆`. Using `ENNReal` makes the infimum of an empty
admissible family equal to `∞` rather than an unrelated default real value.
-/
def restrictionExponent : ENNReal := sInf admissibleExponents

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

/-- The stationary-phase / constant-function row: `3 ≤ C₄₆`. -/
def lowerBoundThree : Prop := (3 : ENNReal) ≤ restrictionExponent

/-- Stein's conjectured sharp value `C₄₆ = 3`. -/
def conjectureRestrictionExponentEqThree : Prop :=
  restrictionExponent = (3 : ENNReal)

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundInfinity: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf of finite
admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a = infinity
(conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension of the
constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w) vs
exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundInfinity_holds : upperBoundInfinity

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundSix: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf of finite
admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a = infinity
(conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension of the
constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w) vs
exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundSix_holds : upperBoundSix

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundFour: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf of finite
admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a = infinity
(conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension of the
constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w) vs
exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundFour_holds : upperBoundFour

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundFourSubTwoFifteenths: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 =
inf of finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a =
infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension
of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w)
vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundFourSubTwoFifteenths_holds : upperBoundFourSubTwoFifteenths

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundFourSubTwoElevenths: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf
of finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a =
infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension
of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w)
vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundFourSubTwoElevenths_holds : upperBoundFourSubTwoElevenths

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundFourSubTwoNinths: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf of
finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a =
infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension
of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w)
vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundFourSubTwoNinths_holds : upperBoundFourSubTwoNinths

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundFourSubTwoSevenths: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf
of finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a =
infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension
of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w)
vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundFourSubTwoSevenths_holds : upperBoundFourSubTwoSevenths

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundTenThirds: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf of finite
admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a = infinity
(conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension of the
constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w) vs
exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundTenThirds_holds : upperBoundTenThirds

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundThirteenFourths: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf of
finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a =
infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension
of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w)
vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundThirteenFourths_holds : upperBoundThirteenFourths

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundThreeAddThreeThirteenths: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46
= inf of finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a
= infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical
(extension of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs
(exp(i x.w) vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff
measure; both changes are dilation/constant factors and do not affect admissibility.
SteinTomasL2Estimate (L^2 -> L^4) is the classical Tomas-Stein endpoint, not the strict Lean
range. The exponent conjecture only needs the strict range, which the Lean theorem covers; the
remaining targets are classical published bounds. Normalization equivalence is a routine
rescaling not itself formalized. Replayed Lean strict-range extension estimate (n = 3, a =
infinity, every b > 3) gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results.
Residual: Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not
formalized; the formalization retains its partial-scope classification. Source: OpenAI, Local
smoothing for the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier
restriction for positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundThreeAddThreeThirteenths_holds : upperBoundThreeAddThreeThirteenths

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundThreeAddThreeFourteenths: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46
= inf of finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a
= infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical
(extension of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs
(exp(i x.w) vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff
measure; both changes are dilation/constant factors and do not affect admissibility.
SteinTomasL2Estimate (L^2 -> L^4) is the classical Tomas-Stein endpoint, not the strict Lean
range. The exponent conjecture only needs the strict range, which the Lean theorem covers; the
remaining targets are classical published bounds. Normalization equivalence is a routine
rescaling not itself formalized. Replayed Lean strict-range extension estimate (n = 3, a =
infinity, every b > 3) gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results.
Residual: Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not
formalized; the formalization retains its partial-scope classification. Source: OpenAI, Local
smoothing for the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier
restriction for positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundThreeAddThreeFourteenths_holds : upperBoundThreeAddThreeFourteenths

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
upperBoundTwentyTwoSevenths: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf
of finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a =
infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension
of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w)
vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted upperBoundTwentyTwoSevenths_holds : upperBoundTwentyTwoSevenths

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
lowerBoundThree: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf of finite
admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a = infinity
(conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension of the
constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w) vs
exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted lowerBoundThree_holds : lowerBoundThree

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
conjectureRestrictionExponentEqThree: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension,
C46 = inf of finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n =
3, a = infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical
(extension of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs
(exp(i x.w) vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff
measure; both changes are dilation/constant factors and do not affect admissibility.
SteinTomasL2Estimate (L^2 -> L^4) is the classical Tomas-Stein endpoint, not the strict Lean
range. The exponent conjecture only needs the strict range, which the Lean theorem covers; the
remaining targets are classical published bounds. Normalization equivalence is a routine
rescaling not itself formalized. Replayed Lean strict-range extension estimate (n = 3, a =
infinity, every b > 3) gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results.
Residual: Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not
formalized; the formalization retains its partial-scope classification. Source: OpenAI, Local
smoothing for the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier
restriction for positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted conjectureRestrictionExponentEqThree_holds : conjectureRestrictionExponentEqThree

/--
Claimed to hold (unrefereed): The exponent conjecture only needs the strict range, which the Lean theorem
covers; the remaining targets are classical published bounds. Normalization equivalence is a
routine rescaling not itself formalized. This records external mathematics; no external Lean
proof was replayed or imported by this migration. This target is claimed to hold (unrefereed): Registered target
SteinTomasL2Estimate: Target: S^2 in R^3, L^infty(S^2) -> L^p(R^3) extension, C46 = inf of
finite admissible p >= 1, conjecture C46 = 3. Lean spherical_restriction with n = 3, a =
infinity (conjugate exponent 1) gives every b > 3, so C46 <= 3; C46 >= 3 is classical (extension
of the constant decays like |x|^-1, not in L^3). Fourier sign/2pi convention differs (exp(i x.w)
vs exp(-2 pi i <x,w>)) and sphere measure is volume.toSphere vs 2-dim Hausdorff measure; both
changes are dilation/constant factors and do not affect admissibility. SteinTomasL2Estimate (L^2
-> L^4) is the classical Tomas-Stein endpoint, not the strict Lean range. The exponent
conjecture only needs the strict range, which the Lean theorem covers; the remaining targets are
classical published bounds. Normalization equivalence is a routine rescaling not itself
formalized. Replayed Lean strict-range extension estimate (n = 3, a = infinity, every b > 3)
gives C46 <= 3; C46 >= 3 and Tomas-Stein are classical published results. Residual:
Fourier-sign/2pi and sphere-measure normalization bridge is routine rescaling, not formalized;
the formalization retains its partial-scope classification. Source: OpenAI, Local smoothing for
the Euclidean wave equation (25 Oct 2026), Section 9.1; also family 077 Fourier restriction for
positively curved surfaces (L^p -> L^p, p > 3),
https://mathcommunity.github.io/oai-math-revised/papers/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf;
Published Lean statement and solution interface for SphereRestrictionExponent,
https://raw.githubusercontent.com/openai/math/main/lean/OAI/Analysis/Fourier/LocalSmoothing/Comparator.lean;
Andreas Maier, AI Morning Read (11 Nov 2026),
https://akmaier.substack.com/p/openai-claims-local-smoothing-and; Papex explainer,
https://papex.org/blog/claimed-verified-explained; Neal McBurnett (nealmcb), independent replay
of LocalSmoothing (theorem spherical_restriction),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/update-7ef5c0c/RUNS.md.
Moved from `OpenConjectures/Analysis/SphereRestrictionExponent`.
-/
public theorem_wanted SteinTomasL2Estimate_holds : SteinTomasL2Estimate

end MathlibExt.Analysis.SphereRestrictionExponentWanted
