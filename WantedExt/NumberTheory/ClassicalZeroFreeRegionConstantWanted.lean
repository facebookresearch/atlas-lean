/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.PrimeCounting
import Batteries.Util.ProofWanted

/-!
# Optimization Problem 8a: classical zero-free region constant

This module formalizes the statement frozen at repository commit
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`, local record
`constants/8a.md`, SHA-256
`f5f0b19c7a37d3e3eeb06a435b269b77dd9a906f434da85d602b9dedefaf1f8b`.

The optimized object is the infimum of the positive real constants whose
classical region contains no zero of the Riemann zeta function.  The source's
claim that this infimum is genuinely the least admissible constant is recorded
separately, with explicit nonemptiness and lower-boundedness guards.
-/

namespace MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

/-- The classical zero-free boundary `1 - 1 / (R * log t)`. -/
noncomputable def classicalZeroFreeThreshold (R t : ℝ) : ℝ :=
  1 - 1 / (R * Real.log t)

/-- A complex number lies in the open region excluded by a candidate `R` when
its ordinate satisfies `|t| ≥ 2` and its real part satisfies the source's
strict inequality `σ > 1 - 1 / (R * log |t|)`.

Binder map: `R` is the candidate constant; `s.re` is `σ`; `s.im` is `t`.
The first conjunct is also the domain guard making `Real.log |t|` positive.
-/
def InClassicalZeroFreeRegion (R : ℝ) (s : ℂ) : Prop :=
  2 ≤ |s.im| ∧ classicalZeroFreeThreshold R |s.im| < s.re

/-- A candidate constant is admitted exactly when it is positive and the
Riemann zeta function has no zero in its associated open region.

Binder map: `R` is the source's constant and `s` ranges over every complex
number `σ + it`.  Positivity excludes the totalized-division degeneration at
`R = 0`.
-/
def IsAdmissibleConstant (R : ℝ) : Prop :=
  0 < R ∧ ∀ s : ℂ, InClassicalZeroFreeRegion R s → riemannZeta s ≠ 0

/-- The set of all positive constants satisfying the source's zero-free
condition. -/
def admissibleConstants : Set ℝ :=
  {R | IsAdmissibleConstant R}

/-- `C₈ = R`, the optimized object itself: the infimum of all admissible
classical zero-free-region constants. -/
noncomputable def classicalZeroFreeRegionConstant : ℝ :=
  sInf admissibleConstants

/-- The description's assertion that `C₈` is the *least* admissible constant.
Nonemptiness and boundedness are explicit so the totalized `sInf` API cannot
silently supply a value for a degenerate family; `IsLeast` additionally states
that the infimum is itself admissible. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def classicalZeroFreeRegionConstant_isLeast : Prop :=
  admissibleConstants.Nonempty ∧
    BddBelow admissibleConstants ∧
      IsLeast admissibleConstants classicalZeroFreeRegionConstant

/-- The cited unconditional upper-bound row `C₈ ≤ 34.82` [dlVP1899]. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_dlVP1899 : Prop :=
  classicalZeroFreeRegionConstant ≤ 34.82

/-- The cited unconditional upper-bound row `C₈ ≤ 19` [RS1962]. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_RS1962 : Prop :=
  classicalZeroFreeRegionConstant ≤ 19

/-- The cited unconditional upper-bound row `C₈ ≤ 9.64591` [S1970]. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_S1970 : Prop :=
  classicalZeroFreeRegionConstant ≤ 9.64591

/-- The cited unconditional upper-bound row `C₈ ≤ 8.463` [F2002]. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_F2002 : Prop :=
  classicalZeroFreeRegionConstant ≤ 8.463

/-- The cited unconditional upper-bound row `C₈ ≤ 5.69693` [K2005]. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_K2005 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.69693

/-- The cited unconditional upper-bound row `C₈ ≤ 5.68371` [JK2014]. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_JK2014 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.68371

/-- The cited unconditional upper-bound row `C₈ ≤ 5.5666305` [MT2014]. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_MT2014 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.5666305

/-- The cited unconditional upper-bound row `C₈ ≤ 5.558691` [MTY2022]. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_MTY2022 : Prop :=
  classicalZeroFreeRegionConstant ≤ 5.558691

/-- The cited unconditional upper-bound row `C₈ ≤ 4.896` [BTY2026].  The
source says the theorem first treats `t ≥ 3`, then uses verified RH up to
`3 * 10^12` to cover the record's full domain `|t| ≥ 2`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_BTY2026 : Prop :=
  classicalZeroFreeRegionConstant ≤ 4.896

/-- The improved Littlewood boundary reported from Yang's thesis:
`1 - log(log t) / (19.62 * log t)`. -/
noncomputable def improvedLittlewoodThreshold (t : ℝ) : ℝ :=
  1 - Real.log (Real.log t) / (19.62 * Real.log t)

/-- The positive-height improved Littlewood region used as the actual
unpublished input to the conditional BTY `4.8594` row. -/
def InImprovedLittlewoodRegion (s : ℂ) : Prop :=
  3 ≤ s.im ∧ improvedLittlewoodThreshold s.im < s.re

/-- The source-reported improved Littlewood zero-free input, with denominator
constant `19.62` and positive height `t ≥ 3`. -/
def ImprovedLittlewoodZeroFree : Prop :=
  ∀ s : ℂ, InImprovedLittlewoodRegion s → riemannZeta s ≠ 0

/-- Conjugation extends the source's positive-height improved Littlewood input
to the corresponding region expressed using `|t|`. -/
theorem improvedLittlewoodZeroFree_abs (h : ImprovedLittlewoodZeroFree)
    (s : ℂ) (ht : 3 ≤ |s.im|)
    (hs : improvedLittlewoodThreshold |s.im| < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hi : 0 ≤ s.im
  · apply h s
    simpa [InImprovedLittlewoodRegion, abs_of_nonneg hi] using And.intro ht hs
  · have hneg : s.im < 0 := lt_of_not_ge hi
    have habs : |s.im| = -s.im := abs_of_neg hneg
    have hc : InImprovedLittlewoodRegion ((starRingEnd ℂ) s) := by
      constructor
      · simpa [Complex.conj_im, habs] using ht
      · simpa [Complex.conj_re, Complex.conj_im, habs] using hs
    have hz := h ((starRingEnd ℂ) s) hc
    intro hs0
    apply hz
    rw [riemannZeta_conj, hs0]
    exact map_zero (starRingEnd ℂ)

/-- The finite range whose verification is required for the conditional
`4.8594` theorem in arXiv:2603.21490v1, Lemma `classical_main_lem2`.
The paper explicitly says this lemma remains to be established; this definition
records the premise and does not prove it. -/
def InBTYFinite48594Region (s : ℂ) : Prop :=
  3 ≤ s.im ∧
    s.im ≤ Real.exp 56.693 ∧
      classicalZeroFreeThreshold 4.8594 s.im < s.re

/-- The source's finite positive-height `4.8594` zero-free input. -/
def BTYFinite48594ZeroFree : Prop :=
  ∀ s : ℂ, InBTYFinite48594Region s → riemannZeta s ≠ 0

/-- Conjugation extends the finite positive-height `4.8594` input to negative
ordinates with the same absolute height. -/
theorem btyFinite48594ZeroFree_abs (h : BTYFinite48594ZeroFree)
    (s : ℂ) (hlower : 3 ≤ |s.im|) (hupper : |s.im| ≤ Real.exp 56.693)
    (hs : classicalZeroFreeThreshold 4.8594 |s.im| < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases hi : 0 ≤ s.im
  · apply h s
    simpa [InBTYFinite48594Region, abs_of_nonneg hi] using
      And.intro hlower (And.intro hupper hs)
  · have hneg : s.im < 0 := lt_of_not_ge hi
    have habs : |s.im| = -s.im := abs_of_neg hneg
    have hc : InBTYFinite48594Region ((starRingEnd ℂ) s) := by
      constructor
      · simpa [Complex.conj_im, habs] using hlower
      · constructor
        · simpa [Complex.conj_im, habs] using hupper
        · simpa [Complex.conj_re, Complex.conj_im, habs] using hs
    have hz := h ((starRingEnd ℂ) s) hc
    intro hs0
    apply hz
    rw [riemannZeta_conj, hs0]
    exact map_zero (starRingEnd ℂ)

/-- Verified critical-line coverage through height `H`, stated first for the
positive ordinates used by the cited computation. -/
def VerifiedCriticalLineThrough (H : ℝ) : Prop :=
  ∀ s : ℂ,
    riemannZeta s = 0 → 0 < s.im → s.im ≤ H → s.re = 1 / 2

/-- Conjugation extends verified positive-height critical-line coverage to
zeros of either sign with `0 < |t| ≤ H`. -/
theorem verifiedCriticalLineThrough_abs (H : ℝ)
    (h : VerifiedCriticalLineThrough H) (s : ℂ)
    (hz : riemannZeta s = 0) (hpos : 0 < |s.im|) (hle : |s.im| ≤ H) :
    s.re = 1 / 2 := by
  by_cases hi : 0 ≤ s.im
  · apply h s hz
    · simpa [abs_of_nonneg hi] using hpos
    · simpa [abs_of_nonneg hi] using hle
  · have hneg : s.im < 0 := lt_of_not_ge hi
    have habs : |s.im| = -s.im := abs_of_neg hneg
    have hcz : riemannZeta ((starRingEnd ℂ) s) = 0 := by
      rw [riemannZeta_conj, hz]
      exact map_zero (starRingEnd ℂ)
    have hc := h ((starRingEnd ℂ) s) hcz
      (by simpa [Complex.conj_im, habs] using hpos)
      (by simpa [Complex.conj_im, habs] using hle)
    simpa [Complex.conj_re] using hc

/-- The source-reported verified critical-line height `3 * 10^12`. -/
def verifiedCriticalLineThroughThreeTrillion : Prop :=
  VerifiedCriticalLineThrough (3 * 10 ^ 12)

/-- The concrete inputs used by the conditional BTY `4.8594` row: Yang's
improved Littlewood region, the finite-range BTY lemma, and verified critical
line coverage through `3 * 10^12`.  None of these fields assumes the final
admissibility or upper-bound conclusion. -/
def BTY2026ConditionalInputs : Prop :=
  ImprovedLittlewoodZeroFree ∧
    BTYFinite48594ZeroFree ∧
      verifiedCriticalLineThroughThreeTrillion

/-- The companion BTY value `4.8594`, conditional on the actual source inputs
rather than on `IsAdmissibleConstant 4.8594` itself. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def upperBound_BTY2026_unpublishedConditional : Prop :=
  BTY2026ConditionalInputs →
    classicalZeroFreeRegionConstant ≤ 4.8594

/-- `γ` is the ordinate of the lowest zeta zero in the upper half-plane and
that zero has real part `1/2`.

Binder map: the displayed zero is `1/2 + γ i`; the universal clause binds every
zeta zero of positive ordinate and makes `γ` lowest.  The guard `2 ≤ γ` places
the witness in the domain used by the optimized zero-free region and ensures
the logarithm in the lower bound is positive.
-/
def IsLowestPositiveZetaZeroOrdinate (γ : ℝ) : Prop :=
  2 ≤ γ ∧
    riemannZeta (Complex.mk (1 / 2) γ) = 0 ∧
      ∀ s : ℂ, riemannZeta s = 0 → 0 < s.im → γ ≤ s.im

/-- The unconditional symbolic lower-bound row.  The source's
`≈ 0.755106` and `γ₁ = 14.1347…` are not promoted to exact equalities.
-/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def lowerBound_lowestZero_unconditional : Prop :=
  ∃ γ₁ : ℝ,
    IsLowestPositiveZetaZeroOrdinate γ₁ ∧
      2 / Real.log γ₁ ≤ classicalZeroFreeRegionConstant

/-- The source's conditional optimality statement for the symbolic lower
bound.  It neither assumes nor proves the Riemann hypothesis. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def lowerBound_optimal_assumingRH : Prop :=
  _root_.RiemannHypothesis →
    ∃ γ₁ : ℝ,
      IsLowestPositiveZetaZeroOrdinate γ₁ ∧
        classicalZeroFreeRegionConstant = 2 / Real.log γ₁

/-- Prime counting on real inputs, using the canonical `Nat.primeCounting` at
the natural floor.  This agrees with the usual step function for `x ≥ 0`. -/
noncomputable def primeCountingReal (x : ℝ) : ℕ :=
  Nat.primeCounting (Nat.floor x)

/-- A fixed normalization of the logarithmic integral on `x ≥ 2`.  Changing
the lower endpoint changes this by a constant and not the stated `O` term. -/
noncomputable def offsetLogarithmicIntegral (x : ℝ) : ℝ :=
  ∫ t in Set.Ioc 2 x, 1 / Real.log t

/-- The source's prime-number-theorem error-term consequence
`π(x) = Li(x) + O(x * exp(-sqrt(log x / C₈)))`, with the normalized
logarithmic integral above. -/
def primeNumberTheoremErrorTerm : Prop :=
  Asymptotics.IsBigO Filter.atTop
    (fun x : ℝ => (primeCountingReal x : ℝ) - offsetLogarithmicIntegral x)
    (fun x : ℝ =>
      x * Real.exp (-Real.sqrt (Real.log x / classicalZeroFreeRegionConstant)))

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. Set is [2/log γ₁, ∞): nonempty, bounded below, and contains its
infimum. Source: A. Sutherland (MIT), 'RH Lean proof: verification files' (all checks finished,
page updated 2026-11-25); five verified theorem statements quoted verbatim, over Mathlib
definitions, https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as quoted in
arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657, under RH),
https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial zeros at
imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted classicalZeroFreeRegionConstant_isLeast_holds : classicalZeroFreeRegionConstant_isLeast

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. 0.7551 ≤ 34.82. Source: A. Sutherland (MIT), 'RH Lean proof:
verification files' (all checks finished, page updated 2026-11-25); five verified theorem
statements quoted verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/;
Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657,
under RH), https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial
zeros at imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_dlVP1899_holds : upperBound_dlVP1899

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. ≤ 19. Source: A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as
quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657, under RH),
https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial zeros at
imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_RS1962_holds : upperBound_RS1962

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. ≤ 9.64591. Source: A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as
quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657, under RH),
https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial zeros at
imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_S1970_holds : upperBound_S1970

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. ≤ 8.463. Source: A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as
quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657, under RH),
https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial zeros at
imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_F2002_holds : upperBound_F2002

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. ≤ 5.69693. Source: A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as
quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657, under RH),
https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial zeros at
imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_K2005_holds : upperBound_K2005

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. ≤ 5.68371. Source: A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as
quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657, under RH),
https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial zeros at
imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_JK2014_holds : upperBound_JK2014

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. ≤ 5.5666305. Source: A. Sutherland (MIT), 'RH Lean proof:
verification files' (all checks finished, page updated 2026-11-25); five verified theorem
statements quoted verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/;
Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657,
under RH), https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial
zeros at imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_MT2014_holds : upperBound_MT2014

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. ≤ 5.558691. Source: A. Sutherland (MIT), 'RH Lean proof:
verification files' (all checks finished, page updated 2026-11-25); five verified theorem
statements quoted verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/;
Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657,
under RH), https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial
zeros at imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_MTY2022_holds : upperBound_MTY2022

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. ≤ 4.896. Source: A. Sutherland (MIT), 'RH Lean proof: verification
files' (all checks finished, page updated 2026-11-25); five verified theorem statements quoted
verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as
quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657, under RH),
https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial zeros at
imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_BTY2026_holds : upperBound_BTY2026

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. For t ≥ 3, log log t / log t ≤ 1/e, so threshold ≥ 1 − 1/(19.62e) >
0.98 > 1/2; a zero there would have Im ≥ 3 and Re > 1/2, contradicting RH. Source: A. Sutherland
(MIT), 'RH Lean proof: verification files' (all checks finished, page updated 2026-11-25); five
verified theorem statements quoted verbatim, over Mathlib definitions,
https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) −
li(x)| < √x log x/(8π), x ≥ 2657, under RH), https://arxiv.org/abs/2109.02249; Wikipedia,
Riemann hypothesis: first nontrivial zeros at imaginary parts ±14.135; von Koch's RH error
bound, https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted ImprovedLittlewoodZeroFree_holds : ImprovedLittlewoodZeroFree

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. threshold ≥ 1 − 1/(4.8594·log 3) > 0.81 > 1/2; same RH argument.
Source: A. Sutherland (MIT), 'RH Lean proof: verification files' (all checks finished, page
updated 2026-11-25); five verified theorem statements quoted verbatim, over Mathlib definitions,
https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) −
li(x)| < √x log x/(8π), x ≥ 2657, under RH), https://arxiv.org/abs/2109.02249; Wikipedia,
Riemann hypothesis: first nontrivial zeros at imaginary parts ±14.135; von Koch's RH error
bound, https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted BTYFinite48594ZeroFree_holds : BTYFinite48594ZeroFree

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. Implied by RH; also unconditional (Platt-Trudgian 2021, already the
entry's result_reference). Source: A. Sutherland (MIT), 'RH Lean proof: verification files' (all
checks finished, page updated 2026-11-25); five verified theorem statements quoted verbatim,
over Mathlib definitions, https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as quoted in
arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657, under RH),
https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial zeros at
imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted verifiedCriticalLineThroughThreeTrillion_holds : verifiedCriticalLineThroughThreeTrillion

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. Conclusion C8 ≤ 4.8594 is true. Source: A. Sutherland (MIT), 'RH
Lean proof: verification files' (all checks finished, page updated 2026-11-25); five verified
theorem statements quoted verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/;
Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657,
under RH), https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial
zeros at imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted upperBound_BTY2026_unpublishedConditional_holds : upperBound_BTY2026_unpublishedConditional

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. Witness γ₁, with equality. Source: A. Sutherland (MIT), 'RH Lean
proof: verification files' (all checks finished, page updated 2026-11-25); five verified theorem
statements quoted verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/;
Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657,
under RH), https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial
zeros at imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted lowerBound_lowestZero_unconditional_holds : lowerBound_lowestZero_unconditional

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. Consequent proved above. Source: A. Sutherland (MIT), 'RH Lean
proof: verification files' (all checks finished, page updated 2026-11-25); five verified theorem
statements quoted verbatim, over Mathlib definitions, https://math.mit.edu/~drew/grh/;
Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) − li(x)| < √x log x/(8π), x ≥ 2657,
under RH), https://arxiv.org/abs/2109.02249; Wikipedia, Riemann hypothesis: first nontrivial
zeros at imaginary parts ±14.135; von Koch's RH error bound,
https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted lowerBound_optimal_assumingRH_holds : lowerBound_optimal_assumingRH

/--
Resolved true: The registered proposition targets follow from the externally verified RH and
Dirichlet GRH together with the published implications cited in the resolution evidence. All 17
proposition targets, including the 9 historical upper-bound rows and the 3 conditional-input
targets. This records external mathematics; no external Lean proof was replayed or imported by
this migration. This target holds: Under RH every zero with Im ≠ 0 has Re = 1/2 (such s is
neither −2(n+1) nor 1). Let γ₁ = 14.1347… be the lowest positive ordinate (on the line;
rigorously located by the verification up to height 3·10^12). Zeros are conjugate-symmetric, so
every zero with |Im| ≥ 2 has |Im| ≥ γ₁. For R > 0, R is admissible iff R·log|γ| ≥ 2 at every
zero with |γ| ≥ 2, iff R ≥ 2/log γ₁. At R = 2/log γ₁ the threshold at γ₁ equals 1/2, and the
inequality is strict, so the endpoint is admissible. Hence admissibleConstants = [2/log γ₁, ∞)
and C8 = 2/log γ₁ ≈ 0.7551. Under RH, |π(x) − li(x)| < √x·log x/(8π) for x ≥ 2657 (Schoenfeld
1976, Cor. 1; von Koch 1901). The offset Li differs from li by a constant. √x·log x =
O(x·exp(−√(log x/C8))) because (1/2)·log x dominates √(log x/0.7551) + log log x. Source: A.
Sutherland (MIT), 'RH Lean proof: verification files' (all checks finished, page updated
2026-11-25); five verified theorem statements quoted verbatim, over Mathlib definitions,
https://math.mit.edu/~drew/grh/; Schoenfeld 1976 Cor. 1 as quoted in arXiv:2109.02249 (|π(x) −
li(x)| < √x log x/(8π), x ≥ 2657, under RH), https://arxiv.org/abs/2109.02249; Wikipedia,
Riemann hypothesis: first nontrivial zeros at imaginary parts ±14.135; von Koch's RH error
bound, https://en.wikipedia.org/wiki/Riemann_hypothesis. Moved from
`OpenConjectures/NumberTheory/ClassicalZeroFreeRegionConstant`.
-/
theorem_wanted primeNumberTheoremErrorTerm_holds : primeNumberTheoremErrorTerm

end MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted
