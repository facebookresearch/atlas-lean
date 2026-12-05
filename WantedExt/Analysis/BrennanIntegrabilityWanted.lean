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

/-- A source-admissible domain: open, simply connected, and with at least two
distinct boundary points in the extended complex plane. -/
def AdmissibleDomain (Omega : Set ℂ) : Prop :=
  IsOpen Omega ∧ IsSimplyConnected Omega ∧
    ∃ a ∈ extendedBoundary Omega, ∃ b ∈ extendedBoundary Omega, a ≠ b

/-- A holomorphic conformal bijection from a source-admissible domain onto the
open unit disk. The global function is constrained only on `Omega`. -/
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

/-- Integrability at `p` for every source-admissible domain and conformal map. -/
def UniversalIntegrability (p : ℝ) : Prop :=
  ∀ (Omega : Set ℂ) (phi : ℂ → ℂ),
    IsConformalEquivToUnitDisk Omega phi → DerivativeIntegrable Omega phi p

/-- Brennan's conjecture: the derivative of a conformal map from a simply connected planar
domain onto the unit disk is `p`-integrable throughout the conjectured sharp range. -/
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

/-- The source-reported historical Bertilsson range, with a threshold strictly
above the exact rational `3.422 = 1711 / 500`. -/
def bertilssonHistoricalRange : Prop :=
  ∃ p0 : ℝ, 1711 / 500 < p0 ∧
    ∀ p : ℝ, 4 / 3 < p → p < p0 → UniversalIntegrability p

/-- The source-reported Bertilsson threshold `B_Bre > 3.422`, with the
terminating decimal represented exactly as `1711 / 500`. -/
def bertilssonHistoricalLowerBound : Prop :=
  B_Bre > ((1711 / 500 : ℝ) : EReal)

/-- The conjectural endpoint equality `B_Bre = 4`. -/
def conjecturalEndpointEquality : Prop :=
  B_Bre = (4 : EReal)

/-- The change-of-variables identity behind the source's trivial `p = 2`
row: the derivative-square area integral equals the area `pi` of the disk. -/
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
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): replayed Brennan challenge (domain-form integrability for
4/3<s<4). Source: OpenAI, "Brennan's conjecture and sharp inverse-square integral means" (Sep 24
2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted conjecture_holds : conjecture

/--
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): take p0=4, from conjecture. Source: OpenAI, "Brennan's conjecture
and sharp inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted brennanHistoricalRange_holds : brennanHistoricalRange

/--
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): p=3.5 is universal, so sSup > 3. Source: OpenAI, "Brennan's
conjecture and sharp inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted brennanHistoricalLowerBound_holds : brennanHistoricalLowerBound

/--
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): take p0=4 > 1711/500. Source: OpenAI, "Brennan's conjecture and
sharp inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted bertilssonHistoricalRange_holds : bertilssonHistoricalRange

/--
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): p=3.5 > 1711/500 is universal. Source: OpenAI, "Brennan's
conjecture and sharp inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted bertilssonHistoricalLowerBound_holds : bertilssonHistoricalLowerBound

/--
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): lower bound from conjecture; B_Bre <= 4 since the Koebe domain
fails for every p>=4 (replayed BrennanSharp endpoint plus classical computation). Source:
OpenAI, "Brennan's conjecture and sharp inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted conjecturalEndpointEquality_holds : conjecturalEndpointEquality

/--
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): classical area formula: int_Omega |phi'|^2 dA = area(disk) = pi
for injective holomorphic phi onto the disk. Source: OpenAI, "Brennan's conjecture and sharp
inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted conformalDerivativeSquareIntegral_holds : conformalDerivativeSquareIntegral

/--
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): p=2 is universal by the area formula. Source: OpenAI, "Brennan's
conjecture and sharp inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted trivialLowerBound_holds : trivialLowerBound

/--
Claimed to hold (unrefereed): Repo: open, IsSimplyConnected (Mathlib: SimplyConnectedSpace, so connected), two
distinct extended-boundary points, phi BijOn onto the disk with deriv nonzero; conclusion
lintegral of |phi'|^p finite for 4/3<p<4. OpenAI Lean assumes open, connected, simply connected,
nontrivial spherical boundary, DifferentiableOn, BijOn, and concludes IntegrableOn, which
implies the finite lintegral. Endpoint equality B_Bre=4 needs failure for p>=4, given by the
Koebe domain (Lean endpoint divergence plus the classical computation for p>4); the remaining
rows are classical. Replayed Lean statement implies conjecture exactly, experts confirm; after
reclassifying the four predicates as data, all nine remaining proposition targets are closed and
hold. This records external mathematics; no external Lean proof was replayed or imported by this
migration. This target is claimed to hold (unrefereed): Koebe domain fails at p>=4. Source: OpenAI, "Brennan's conjecture
and sharp inverse-square integral means" (Sep 24 2026),
https://github.com/openai/math/blob/main/preprints/Brennans-conjecture-and-sharp-inverse-square-integral-means-September-24-2026/paper.pdf;
Neal McBurnett (nealmcb/openai-math-lean-tooling), comparator as shipped, Lean kernel,
independent replay of ComparatorChallenges/Brennan.json (solution module
OAI.Analysis.IntegralMeans.Main),
https://github.com/nealmcb/openai-math-lean-tooling/blob/953c0b6b2cab8776b8add9687fe27adb96429da0/results/cmp-all/configs.csv;
Binder, Ivrii, Prause, Smirnov, "Brennan's Conjecture and the Universal Integral Means
Spectrum", arXiv:2610.23853 (Oct 16 2026), https://arxiv.org/abs/2610.23853. Moved from
`OpenConjectures/Analysis/BrennanIntegrability`.
-/
public theorem_wanted upperBoundFour_holds : upperBoundFour

end MathlibExt.Analysis.BrennanIntegrabilityWanted
