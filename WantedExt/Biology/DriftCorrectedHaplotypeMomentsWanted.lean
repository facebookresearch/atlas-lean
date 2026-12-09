/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Drift-corrected haplotype moments in the two-locus Wright–Fisher model -/

@[expose] public section

namespace WantedExt.Biology.DriftCorrectedHaplotypeMomentsWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage

/-- Haplotype frequencies indexed in the order `A₁B₁`, `A₁B₀`, `A₀B₁`, `A₀B₀` by
`(true, true)`, `(true, false)`, `(false, true)`, `(false, false)`. -/
abbrev Frequencies := Bool × Bool → ℝ

/-- Recombination signs `(-1, 1, 1, -1)` in haplotype order. -/
def epsilon (i : Bool × Bool) : ℝ := if i.1 = i.2 then -1 else 1

/-- One generation: recombine, sample `2N` gametes with the existing multinomial law,
then divide the counts by `2N`. Outside normalized nonnegative states or `0 ≤ r ≤ 1`,
the extension is the point mass at the input. The result below assumes `N > 0`. -/
noncomputable def transition (N : ℕ) (r : ℝ) (z : Frequencies) : PMF Frequencies := by
  classical
  exact if h : (∀ i, 0 ≤ z i) ∧ (∑ i, z i = 1) ∧ 0 ≤ r ∧ r ≤ 1 then
    (multinomial (2 * N) (recombine r z)
      (recombine_nonneg h.1 h.2.2.1 h.2.2.2) (sum_recombine h.2.1 r)).map
        (fun counts i => (counts i : ℝ) / (2 * (N : ℝ)))
  else PMF.pure z

/-- Law at generation `t` of the time-homogeneous Markov chain started at `z`. -/
noncomputable def generationLaw (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies) :
    PMF Frequencies :=
  (fun p : PMF Frequencies => p.bind (transition N r))^[t] (PMF.pure z)

/-- Expected frequency of haplotype `i` at generation `t`. -/
noncomputable def mean (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies) (i : Bool × Bool) : ℝ :=
  ∫ x, x i ∂(generationLaw N r t z).toMeasure

/-- Joint law of the states at generations `t` and `t + u`, using the Markov transition. -/
noncomputable def twoGenerationLaw (N : ℕ) (r : ℝ) (t u : ℕ) (z : Frequencies) :
    PMF (Frequencies × Frequencies) :=
  (generationLaw N r t z).bind fun x =>
    (generationLaw N r u x).map fun y => (x, y)

/-- Expected haplotype frequency at `t + u` conditional on the state at `t` being `x`.
The theorem restricts to atoms of positive probability, avoiding conditioning on null events. -/
noncomputable def conditionalMean (N : ℕ) (r : ℝ) (t u : ℕ) (z x : Frequencies)
    (i : Bool × Bool) : ℝ :=
  ∫ p, p.2 i ∂((twoGenerationLaw N r t u z).toMeasure[|{p | p.1 = x}])

/-- First-order recombination expansion retaining the mixed drift correction `r/(2N)`:
`z i + epsilon i * t * r * linkageDiseq z * (1 - (t - 1) / (4 * N))`, with `t` and `N` cast to
`ℝ`. Subtraction of one is in `ℝ`, including at `t = 0`. -/
noncomputable def driftCorrectedMean (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies)
    (i : Bool × Bool) : ℝ :=
  z i + epsilon i * (t : ℝ) * r * linkageDiseq z *
    (1 - ((t : ℝ) - 1) / (4 * (N : ℝ)))

/-- An explicit bound on discarded terms,
`|linkageDiseq z| * (r ^ 2 * t.choose 2 + r / (2 * N) ^ 2 * t.choose 3)`, with `N` and the
binomial coefficients cast to `ℝ`: second order in `r`, or second order in `1/(2N)` multiplied
by `r`. The binomial coefficients express the growth with elapsed time. -/
noncomputable def remainderBound (N : ℕ) (r : ℝ) (t : ℕ) (z : Frequencies) : ℝ :=
  |linkageDiseq z| *
    (r ^ 2 * (t.choose 2 : ℝ) + r / (2 * (N : ℝ)) ^ 2 * (t.choose 3 : ℝ))

/-- Drift-corrected haplotype means for two neutral biallelic loci in a Wright–Fisher
population of `2N` gametes, with `N > 0`, recombination fraction `0 ≤ r ≤ 1/2`, and a
nonnegative normalized initial frequency vector. Recombination uses `recombine`, equivalently
`z + r * linkageDiseq z * epsilon` by `recombine_eq_sub`; drift uses `multinomial`.

Both the initial mean and the conditional mean have the displayed drift-corrected expansion,
with the explicit second-order remainder bound above. Conditioning is stated at every
positive-probability state of the canonical Markov chain; this specifies the conditional
expectation almost surely. The bounds hold at every elapsed time, but grow quadratically
and cubically; the source intends the approximation for `t ≪ 1/r` (and `u ≪ 1/r` for the
conditional formula), with the drift remainder also controlled by the bound.

Source: J. Terhorst, C. Schlötterer and Y. S. Song, "Multi-locus analysis of genomic time
series data from experimental evolution", PLoS Genetics 11 (2015), e1005069,
https://doi.org/10.1371/journal.pgen.1005069, Equations (8)–(9), Lemma 1 and the Remark
following Corollary 2, with proofs in S1 Text. The remainder bound is a quantitative
form of the truncation: for `q = (1-r)(1-1/(2N))`, sum the bounds
`|q^k - (1-k/(2N))| ≤ k*r + choose(k,2)/(2N)^2`. -/
public theorem_wanted driftCorrectedHaplotypeMoments (N : ℕ) (hN : 0 < N) (r : ℝ)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) (z : Frequencies)
    (hz₀ : ∀ i, 0 ≤ z i) (hz₁ : ∑ i, z i = 1) :
    (∀ (t : ℕ) (i : Bool × Bool),
      |mean N r t z i - driftCorrectedMean N r t z i| ≤ remainderBound N r t z) ∧
    (∀ (t u : ℕ) (i : Bool × Bool) (x : Frequencies),
      generationLaw N r t z x ≠ 0 →
      |conditionalMean N r t u z x i - driftCorrectedMean N r u x i| ≤
        remainderBound N r u x)

end WantedExt.Biology.DriftCorrectedHaplotypeMomentsWanted
