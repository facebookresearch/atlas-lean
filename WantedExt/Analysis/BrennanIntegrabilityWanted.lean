/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.BrennanIntegrabilityWanted

open MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

/-! This module combines the existing Brennan conjecture entry with
Optimization Problems record 67a at frozen commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`. The numerical history from the
record is retained as source-reported claims; its Hu–Chen reference was
withdrawn in 2026 for an incorrect theorem statement and is not used as
current-status evidence. -/

/-- The boundary of `Omega` in the one-point compactification of the complex
plane, so a boundary point at infinity is retained. -/
def extendedBoundary (Omega : Set ℂ) : Set (OnePoint ℂ) :=
  frontier ((fun z : ℂ => (z : OnePoint ℂ)) '' Omega)

/-- The domain is open and simply connected, with at least two distinct boundary points in the
extended complex plane. -/
def AdmissibleDomain (Omega : Set ℂ) : Prop :=
  IsOpen Omega ∧ IsSimplyConnected Omega ∧
    ∃ a ∈ extendedBoundary Omega, ∃ b ∈ extendedBoundary Omega, a ≠ b

/-- A holomorphic conformal bijection from an open, simply connected `Omega ⊆ ℂ` with at least two
distinct boundary points in the extended complex plane (`AdmissibleDomain`) onto the open unit disk.
The global function is constrained only on `Omega`. -/
def IsConformalEquivToUnitDisk (Omega : Set ℂ) (phi : ℂ → ℂ) : Prop :=
  AdmissibleDomain Omega ∧
    BijOn phi Omega (ball 0 1) ∧
    ∀ z ∈ Omega, DifferentiableAt ℂ phi z ∧ deriv phi z ≠ 0

/-- The area integral `∫_Omega |phi'(z)|^p dA(z)`. -/
def derivativePowerIntegral (Omega : Set ℂ) (phi : ℂ → ℂ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Omega, ENNReal.ofReal (Real.rpow ‖deriv phi z‖ p) ∂volume

/-- Finiteness of the derivative-power area integral. -/
def DerivativeIntegrable (Omega : Set ℂ) (phi : ℂ → ℂ) (p : ℝ) : Prop :=
  derivativePowerIntegral Omega phi p < ∞

/-- Integrability at `p` for every open, simply connected `Omega ⊆ ℂ` with at least two distinct
boundary points in the extended complex plane and every conformal map of `Omega` onto the open unit
disk. -/
def UniversalIntegrability (p : ℝ) : Prop :=
  ∀ (Omega : Set ℂ) (phi : ℂ → ℂ),
    IsConformalEquivToUnitDisk Omega phi → DerivativeIntegrable Omega phi p

/-- Brennan's conjecture: for every `p` with `4 / 3 < p < 4`, the derivative of every conformal map
from an open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary points in the
extended complex plane onto the open unit disk is `p`-integrable over `Omega`
(`UniversalIntegrability p`). -/
def conjecture : Prop :=
  ∀ p : ℝ, 4 / 3 < p → p < 4 → UniversalIntegrability p

/-- Real exponents satisfying universal integrability, embedded in the
extended real line before taking a supremum. -/
def admissibleExponentSet : Set EReal :=
  (fun p : ℝ => (p : EReal)) '' {p | UniversalIntegrability p}

/-- Brennan's exponent `B_Bre`, the supremum of universally admissible real
exponents in the complete lattice `EReal`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def B_Bre : EReal :=
  sSup admissibleExponentSet

/-- Optimization Problems constant `C67 := B_Bre`. -/
def C67 : EReal :=
  B_Bre

/-- The source-reported historical Brennan range: for some `p0 > 3`, every
exponent strictly between `4/3` and `p0` is universally integrable. -/
def brennanHistoricalRange : Prop :=
  ∃ p0 : ℝ, 3 < p0 ∧
    ∀ p : ℝ, 4 / 3 < p → p < p0 → UniversalIntegrability p

/-- The source-reported historical Brennan lower bound `B_Bre > 3`. -/
def brennanHistoricalLowerBound : Prop :=
  B_Bre > (3 : EReal)

/-- A range of universal integrability `4 / 3 < p < p0` for some `p0 > 1711 / 500`.

Optimization Problems record 67a attributes the threshold `3.422` to Bertilsson's thesis, through
the summary of Hu and Chen (arXiv:1509.00270), since withdrawn. The thesis itself states the
range `4 / 3 < q < 3.421` (§7.3, p. 101). -/
def bertilssonHistoricalRange : Prop :=
  ∃ p0 : ℝ, 1711 / 500 < p0 ∧
    ∀ p : ℝ, 4 / 3 < p → p < p0 → UniversalIntegrability p

/-- The lower bound `B_Bre > 1711 / 500`, the decimal `3.422` written exactly.

Optimization Problems record 67a attributes the threshold `3.422` to Bertilsson's thesis, through
the summary of Hu and Chen (arXiv:1509.00270), since withdrawn. The thesis itself states the
range `4 / 3 < q < 3.421` (§7.3, p. 101). -/
def bertilssonHistoricalLowerBound : Prop :=
  B_Bre > ((1711 / 500 : ℝ) : EReal)

/-- The conjectural endpoint equality `B_Bre = 4`. -/
def conjecturalEndpointEquality : Prop :=
  B_Bre = (4 : EReal)

/-- The change-of-variables identity behind the source's trivial `p = 2` row: for every open, simply
connected `Omega ⊆ ℂ` with at least two distinct boundary points in the extended complex plane and
every conformal map `phi` of `Omega` onto the open unit disk (`IsConformalEquivToUnitDisk`), the
derivative-square area integral over `Omega` equals the area `pi` of the disk. -/
def conformalDerivativeSquareIntegral : Prop :=
  ∀ (Omega : Set ℂ) (phi : ℂ → ℂ),
    IsConformalEquivToUnitDisk Omega phi →
      derivativePowerIntegral Omega phi 2 = ENNReal.ofReal Real.pi

/-- The table's trivial lower bound `2 ≤ C67`. -/
def trivialLowerBound : Prop :=
  (2 : EReal) ≤ C67

/-- The source's non-strict upper bound `C67 ≤ 4`. The equality at four is
conjectural, but the upper direction is recorded separately. -/
def upperBoundFour : Prop :=
  C67 ≤ (4 : EReal)

end

/--
`conjecture` in full, as a statement: for every `p` with `4 / 3 < p < 4`, every open, simply
connected `Omega ⊆ ℂ` with at least two distinct boundary points in the extended complex plane
(`AdmissibleDomain`) and every conformal map `phi` of `Omega` onto the unit disk
(`IsConformalEquivToUnitDisk`), the area integral of `‖deriv phi‖ ^ p` over `Omega` is finite
(`UniversalIntegrability`). This is Brennan's conjecture.

Optimization Problems record 67a (at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`, 26 September
2026) calls `B_Bre = 4` "the conjectural endpoint". Brennan posed the conjecture and extended the
known range to `4 / 3 < p < p0` for some `p0 > 3`, as Bertilsson's thesis reports (§1.1, p. 5); the
same page credits the close-to-convex case to Dahlberg and Lewis (integrability for
`4 / 3 < p < 4`), and the thesis gives the range `4 / 3 < p < 3.421` (§7.3, p. 101). OpenAI's
preprint "Brennan's conjecture and sharp inverse-square integral means" (24 September 2026, released
in the openai/math repository, unrefereed) claims the conjecture, and the preprint of Binder, Ivrii,
Prause and Smirnov (16 October 2026, unrefereed) claims a shorter proof of a stronger statement.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261, and §7.3, p. 101; Optimization Problems record
67a (`optimizationproblems/constants/67a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`),
description; OpenAI, Brennan's conjecture and sharp inverse-square integral means (preprint, 24
September 2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
I. Binder, O. Ivrii, I. Prause and S. Smirnov, Brennan's conjecture and the universal integral means
spectrum, arXiv:2610.23853 (16 October 2026), abstract.
-/
public theorem_wanted conjecture_holds : conjecture

/--
The statement that, for some `p0 > 3`, every `p` with `4 / 3 < p < p0` satisfies
`UniversalIntegrability p` (`brennanHistoricalRange`).

Bertilsson's thesis reports the range `4 / 3 < q < 3` as following from a result of Feng and
MacGregor and the distortion estimate, and that Brennan, using a harmonic-measure argument of
Carleson, increased its upper end to `3 + ε`. The thesis (§1.1, p. 5) also credits the
close-to-convex case to Dahlberg and Lewis (integrability for `4 / 3 < q < 4`).

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261; Optimization Problems record 67a
(`optimizationproblems/constants/67a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`),
description.
-/
public theorem_wanted brennanHistoricalRange_holds : brennanHistoricalRange

/--
The statement that `B_Bre > 3`, a lower bound (`brennanHistoricalLowerBound`).

Optimization Problems record 67a gives `B_Bre > 3` from Brennan's range `4 / 3 < p < p0` with
`p0 > 3`.

Source: Optimization Problems record 67a (`optimizationproblems/constants/67a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), description; D. Bertilsson, On Brennan's conjecture
in conformal mapping, doctoral thesis, Royal Institute of Technology (KTH), Stockholm, 1999, §1.1,
p. 5, which cites J. E. Brennan, The integrability of the derivative in conformal mapping, J. London
Math. Soc. (2) 18 (1978), no. 2, 261–272, https://doi.org/10.1112/jlms/s2-18.2.261.
-/
public theorem_wanted brennanHistoricalLowerBound_holds : brennanHistoricalLowerBound

/--
The statement that, for some `p0 > 1711 / 500`, every `p` with `4 / 3 < p < p0` satisfies
`UniversalIntegrability p` (`bertilssonHistoricalRange`).

Optimization Problems record 67a attributes the threshold `3.422` to Bertilsson's thesis, through
the summary of Hu and Chen (arXiv:1509.00270), since withdrawn. The thesis itself states the
range `4 / 3 < q < 3.421`.

Source: Optimization Problems record 67a (`optimizationproblems/constants/67a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), description; D. Bertilsson, On Brennan's
conjecture in conformal mapping, doctoral thesis, Royal Institute of Technology (KTH),
Stockholm, 1999, §7.3, p. 101; J. Hu and S. Chen, A better lower bound estimation of Brennan's
conjecture, arXiv:1509.00270, withdrawn (v2, 13 August 2026).
-/
public theorem_wanted bertilssonHistoricalRange_holds : bertilssonHistoricalRange

/--
The statement that `B_Bre > 1711 / 500`, a lower bound (`bertilssonHistoricalLowerBound`).

Optimization Problems record 67a attributes the threshold `3.422` to Bertilsson's thesis, through
the summary of Hu and Chen (arXiv:1509.00270), since withdrawn. The thesis itself states the
range `4 / 3 < q < 3.421`.

Source: Optimization Problems record 67a (`optimizationproblems/constants/67a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), description; D. Bertilsson, On Brennan's
conjecture in conformal mapping, doctoral thesis, Royal Institute of Technology (KTH),
Stockholm, 1999, §7.3, p. 101; J. Hu and S. Chen, A better lower bound estimation of Brennan's
conjecture, arXiv:1509.00270, withdrawn (v2, 13 August 2026).
-/
public theorem_wanted bertilssonHistoricalLowerBound_holds : bertilssonHistoricalLowerBound

/--
The statement that `B_Bre = 4`, the endpoint equality (`conjecturalEndpointEquality`).

Optimization Problems record 67a (at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`, 26 September
2026) calls `B_Bre = 4` "the conjectural endpoint". OpenAI's preprint "Brennan's conjecture and
sharp inverse-square integral means" (24 September 2026, released in the openai/math repository,
unrefereed) claims Brennan's conjecture. For the Koebe function the integral diverges when `q ≥ 4`,
as Bertilsson's thesis notes.

Source: Optimization Problems record 67a (`optimizationproblems/constants/67a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), description; D. Bertilsson, On Brennan's conjecture in
conformal mapping, doctoral thesis, Royal Institute of Technology (KTH), Stockholm, 1999, §1.1,
p. 5, which cites J. E. Brennan, The integrability of the derivative in conformal mapping, J. London
Math. Soc. (2) 18 (1978), no. 2, 261–272, https://doi.org/10.1112/jlms/s2-18.2.261; OpenAI,
Brennan's conjecture and sharp inverse-square integral means (preprint, 24 September 2026),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf.
-/
public theorem_wanted conjecturalEndpointEquality_holds : conjecturalEndpointEquality

/--
The statement that, for every open, simply connected `Omega ⊆ ℂ` with at least two distinct boundary
points in the extended complex plane and every conformal map `phi` of `Omega` onto the unit disk,
`derivativePowerIntegral Omega phi 2 = ENNReal.ofReal Real.pi`
(`conformalDerivativeSquareIntegral`).

Optimization Problems record 67a gives this change of variables, the area `π` of the unit disk,
as the reason for its trivial lower bound `2`.

Source: Optimization Problems record 67a (`optimizationproblems/constants/67a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), table of lower bounds.
-/
public theorem_wanted conformalDerivativeSquareIntegral_holds : conformalDerivativeSquareIntegral

/--
The statement that `2 ≤ C67`, a lower bound (`trivialLowerBound`).

Optimization Problems record 67a lists `2` as the trivial lower bound, by change of variables.

Source: Optimization Problems record 67a (`optimizationproblems/constants/67a.md` at commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`), table of lower bounds.
-/
public theorem_wanted trivialLowerBound_holds : trivialLowerBound

/--
The statement that `C67 ≤ 4`, an upper bound (`upperBoundFour`).

For the Koebe function the integral diverges when `q ≥ 4`, as Bertilsson's thesis notes;
Optimization Problems record 67a lists `4` as the conjectured endpoint.

Source: D. Bertilsson, On Brennan's conjecture in conformal mapping, doctoral thesis, Royal
Institute of Technology (KTH), Stockholm, 1999, §1.1, p. 5, which cites J. E. Brennan, The
integrability of the derivative in conformal mapping, J. London Math. Soc. (2) 18 (1978), no. 2,
261–272, https://doi.org/10.1112/jlms/s2-18.2.261; Optimization Problems record 67a
(`optimizationproblems/constants/67a.md` at commit `2c1968cd520b60f1cf3cf50749f7285e800e4e15`),
description and table of upper bounds.
-/
public theorem_wanted upperBoundFour_holds : upperBoundFour

end MathlibExt.Analysis.BrennanIntegrabilityWanted
