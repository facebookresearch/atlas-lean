/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.ParallelWordAssembly

/-!
# Expected rounds to assemble a genomic word under parallel selection

A target word has `L` letters from an alphabet of `K ≥ 2` letters. In every round each position
that is still incorrect is re-guessed independently and uniformly at random, and a position that
is guessed correctly is kept forever (selection retains every beneficial mutation); the model is
`Domains.Biology.PopulationGenetics.ParallelWordAssembly.guessLaw`, with `rounds` the number of
rounds `T_L` until every letter is correct and `expectedRounds` its mean. Blind search, which
re-guesses the whole word in every round, is `blindRounds`.

Wilf and Ewens prove that, as `L → ∞`,

  `E[T_L] = log L / log (K / (K - 1)) + β(L) + O(L⁻¹)`,

where `β` is the periodic function of `log L` of their eq. (7)
(`Domains.Biology.PopulationGenetics.ParallelWordAssembly.beta`), that its oscillating part
deviates from the constant `1/2 + γ / log (K / (K - 1))` by at most `2 × 10⁻⁶` for every `K ≥ 2`,
and that blind search needs `K ^ L` rounds on average.

Source: H. S. Wilf and W. J. Ewens, "There's plenty of time for evolution", Proc. Natl. Acad.
Sci. USA 107 (2010), no. 52, 22454–22456, <https://doi.org/10.1073/pnas.1016207107>, Theorem 1,
eqs. (2), (5)–(7) and the introductory description of the serial model. The locators follow the
numbering of the preprint arXiv:1010.5178. The source derives the expansion from de Bruijn's
asymptotics of Knuth's sum `U_{m,n}` (The Art of Computer Programming, vol. 3, section 5.2.2,
exercise 50); its statement of the size of the oscillation is part of Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.ParallelWordAssemblyWanted

open MeasureTheory Filter Topology Asymptotics
open Domains.Biology.PopulationGenetics.ParallelWordAssembly

/-- **Expected rounds to assemble a genomic word under parallel selection** (Wilf and Ewens 2010,
Theorem 1 and eq. (7)). For an alphabet of `K ≥ 2` letters and target words `w L` of every length
`L`:

* every `T_L = rounds (w L)` has finite mean, that is, it is integrable for the law `guessLaw K L`
  of the independent uniform guesses;
* for every `u`, the series of `oscillationTerm (growthBase K) u` converges, so that the periodic
  function `β(L) = beta (growthBase K) L` is given by the convergent series of eq. (7) rather than
  by the `0` that `tsum` returns for a divergent series;
* the expected number of rounds satisfies
  `E[T_L] = log L / log (K / (K - 1)) + β(L) + O(L⁻¹)` as `L → ∞`, the expectation not depending
  on the target word.

Here `log` is the natural logarithm. The function `β` is a periodic function of `log L` of period
`log (K / (K - 1))` (`oscillation_add_one` and `beta_mul_growthBase`). -/
theorem_wanted expectedRounds_asymptotics {K : ℕ} (hK : 2 ≤ K) (w : (L : ℕ) → Fin L → Fin K) :
    (∀ L : ℕ, Integrable (fun g => (rounds (w L) g : ℝ)) (guessLaw K L)) ∧
    (∀ u : ℝ, Summable (oscillationTerm (growthBase K) u)) ∧
    (fun L : ℕ => expectedRounds K L (w L) -
        (Real.log (L : ℝ) / Real.log (growthBase K) + beta (growthBase K) (L : ℝ))) =O[atTop]
      fun L : ℕ => (1 : ℝ) / (L : ℝ)

/-- **The oscillation of `β` is tiny** (Wilf and Ewens 2010, Theorem 1): for every alphabet of
`K ≥ 2` letters, the oscillating part `oscillation (growthBase K) u` of `β` deviates from the
constant `1/2 + γ / log (K / (K - 1))` by at most `2 × 10⁻⁶`, whatever `u = log_X L` is. -/
theorem_wanted abs_oscillation_le {K : ℕ} (hK : 2 ≤ K) (u : ℝ) :
    |oscillation (growthBase K) u| ≤ 2 * (10 : ℝ) ^ (-6 : ℤ)

/-- **Blind search needs `K ^ L` rounds on average** (Wilf and Ewens 2010, Section 2): if the whole
word is re-guessed in every round, then every round succeeds independently with probability
`K⁻ᴸ`, so the expected number of rounds `blindExpectedRounds K L w` until the first success is
`K ^ L`. -/
theorem_wanted blindExpectedRounds_eq {K : ℕ} (hK : 1 ≤ K) (L : ℕ) (w : Fin L → Fin K) :
    blindExpectedRounds K L w = (K : ℝ) ^ L

end WantedExt.Biology.PopulationGenetics.ParallelWordAssemblyWanted
