/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.IteratedSurvivalGame
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace WantedExt.Biology.OptimalEndGameDefectionsWanted

open Domains.Biology.Ecology.IteratedSurvivalGame Filter
open scoped Topology

/-- The divided difference of real powers, with its diagonal limit. For natural `t`,
this is the finite geometric sum, including when the two positive bases coincide. -/
noncomputable def powerDifference (u v t : ℝ) : ℝ :=
  if u = v then t * v ^ (t - 1) else (u ^ t - v ^ t) / (u - v)

/-- Real-index extension of the gain against cooperation, divided by `a^(2*n)`.
The diagonal limits retain the cases `q = a²` and `q = bc`. -/
noncomputable def defectionGain (a b c q : ℝ) (t : ℝ) : ℝ :=
  let x := b * c / a ^ 2
  let y := q / a ^ 2
  x ^ t - 1 + c * (1 - b) / a ^ 2 * powerDifference y x t -
    a * (1 - a) / a ^ 2 * powerDifference y 1 t

/-- The loner-survival cutoff
`a₀* = (c - a) / (c - a + a² - bc) · a² + (a² - bc) / (c - a + a² - bc) · a`, a weighted average
of `a²` and `a` (Salagnac and Wakeley, Eq. (20)). -/
noncomputable def lonerCutoff (a b c : ℝ) : ℝ :=
  (c - a) / (c - a + a ^ 2 - b * c) * a ^ 2 +
    (a ^ 2 - b * c) / (c - a + a ^ 2 - b * c) * a

/-- The interior switch point of Salagnac and Wakeley, Eq. (15):
`log ((a(1 - a)(q - bc) / ((q - c)(q - a²)) - c(1 - b) / (q - c)) · log (q / a²) / log (bc / a²))`
divided by `log (bc / q)`. Below the cutoff, `optimal_defections_and_loner_cutoff` places the
maximizer of `defectionGain` here (Eq. (15)). -/
noncomputable def optimalSwitchPoint (a b c q : ℝ) : ℝ :=
  Real.log (((a * (1 - a) * (q - b * c) / ((q - c) * (q - a ^ 2)) -
    c * (1 - b) / (q - c)) * Real.log (q / a ^ 2) / Real.log (b * c / a ^ 2))) /
    Real.log (b * c / q)

/-- A feasible switching strategy maximizing the existing survival payoff against `S₀`.
Equality of payoffs is allowed. -/
def BestReply (a b c d q : unitInterval) (n j : ℕ) : Prop :=
  j ≤ n ∧ IsMaxOn (fun k => survivalProb a b c d q n k 0) (Set.Icc 0 n) j

/-- **Optimal end-game defections and the loner cutoff.** In the iterated survival game,
assume `c > a > d > b`, `a > (b+c)/2`, `0 < b`, `c < 1`, and the source's strictly interior
survival probabilities. Then `bc < a²` (Eq. (18)), and the cutoff is strictly between `a²` and
`a`. For every loner survival probability `q ∈ (0, 1)`: defecting in the last `j` of `n` rounds
changes the survival probability by `A(S_j; S₀) - A(S₀; S₀) = a^(2n) · defectionGain a b c q j`;
for `q ≠ a², bc` and `t ≥ 0`, `defectionGain a b c q t = (q - c)/(q - bc) · (bc/a²)^t +
(c(1 - b)/(q - bc) - a(1 - a)/(q - a²)) · (q/a²)^t - (q - a)/(q - a²)` (Eq. (19)); one final
defection in a game of `n ≥ 1` rounds changes it by `a^(2(n-1)) · (c - a) > 0`; and the gain is
differentiable with at most one critical point on `[0, ∞)`.

Below the cutoff, an integer optimum `J q ≥ 1` works for every game length, truncated to
that length. It is nondecreasing in loner survival, tends to one as loner survival
approaches zero from above, and diverges as it approaches the cutoff from below.
A positive real maximizer exists even at `q = a²` and `q = bc`; away also from `q = c`,
it is the logarithmic switch point. The integer optimum is its floor or ceiling, and in a
game longer than this point every best reply is its floor or ceiling; if the game ends before
this point, full defection is optimal. At or above the cutoff,
the payoff strictly increases over feasible indices and full defection is optimal.
Integer ties are allowed; limits refer to the horizon-independent optimum, not a
fixed finite game. `0 < b`, `c < 1`, and the strict payoff ordering put the four paired
survival probabilities in `(0,1)`; each quantified loner probability is also in `(0,1)`.

It is stronger than the planned page "Optimal number of end-game defections and the loner
cutoff": it also asserts that the gain is differentiable and has at most one critical point on
`[0, ∞)`, where the page and the source say only that its slope changes sign at most once,
and it also covers the case `q = bc`, which the source does not treat.

Source: O. Salagnac and J. Wakeley, "The consequences of switching strategies in a
two-player iterated survival game", Journal of Mathematical Biology 82 (2021),
Article 17, Sect. 3, Eqs. (15)–(26) and Appendix 1,
https://doi.org/10.1007/s00285-021-01569-3. The payoff is the one in
`Domains.Biology.Ecology.IteratedSurvivalGame.survivalProb_closed_form`. -/
public theorem_wanted optimal_defections_and_loner_cutoff (a b c d : unitInterval)
    (hb : 0 < (b : ℝ)) (hc : (c : ℝ) < 1)
    (hbd : (b : ℝ) < d) (hda : (d : ℝ) < a) (hac : (a : ℝ) < c)
    (hcooperation : ((b : ℝ) + c) / 2 < a) :
    (b : ℝ) * c < (a : ℝ) ^ 2 ∧
    ((a : ℝ) ^ 2 < lonerCutoff a b c ∧ lonerCutoff a b c < a) ∧
    (∀ q : unitInterval, 0 < (q : ℝ) → (q : ℝ) < 1 →
      (∀ n j : ℕ, j ≤ n →
        survivalProb a b c d q n j 0 - survivalProb a b c d q n 0 0 =
          (a : ℝ) ^ (2 * n) * defectionGain a b c q j) ∧
      ((q : ℝ) ≠ (a : ℝ) ^ 2 → (q : ℝ) ≠ (b : ℝ) * c →
        ∀ t : ℝ, 0 ≤ t →
          defectionGain a b c q t =
            ((q : ℝ) - c) / (q - (b : ℝ) * c) * ((b : ℝ) * c / (a : ℝ) ^ 2) ^ t +
            ((c : ℝ) * (1 - b) / (q - (b : ℝ) * c) -
              (a : ℝ) * (1 - a) / (q - (a : ℝ) ^ 2)) *
                ((q : ℝ) / (a : ℝ) ^ 2) ^ t -
            ((q : ℝ) - a) / (q - (a : ℝ) ^ 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        survivalProb a b c d q n 1 0 - survivalProb a b c d q n 0 0 =
          (a : ℝ) ^ (2 * (n - 1)) * ((c : ℝ) - a) ∧
        0 < survivalProb a b c d q n 1 0 - survivalProb a b c d q n 0 0) ∧
      Differentiable ℝ (defectionGain a b c q) ∧
      (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        deriv (defectionGain a b c q) u = 0 →
        deriv (defectionGain a b c q) v = 0 → u = v)) ∧
    (∃ J : unitInterval → ℕ,
      (∀ q : unitInterval, 0 < (q : ℝ) → (q : ℝ) < lonerCutoff a b c →
        1 ≤ J q ∧
        (∀ n : ℕ, BestReply a b c d q n (min (J q) n)) ∧
        ∃ t : ℝ, 0 < t ∧ IsMaxOn (defectionGain a b c q) (Set.Ici 0) t ∧
          ((q : ℝ) ≠ (a : ℝ) ^ 2 → (q : ℝ) ≠ (b : ℝ) * c → (q : ℝ) ≠ c →
            t = optimalSwitchPoint a b c q) ∧
          (J q = ⌊t⌋₊ ∨ J q = ⌈t⌉₊) ∧
          (∀ n : ℕ, t < n → BestReply a b c d q n (J q)) ∧
          (∀ n : ℕ, (n : ℝ) ≤ t → BestReply a b c d q n n) ∧
          (∀ n k : ℕ, t < n → BestReply a b c d q n k →
            k = ⌊t⌋₊ ∨ k = ⌈t⌉₊)) ∧
      MonotoneOn J {q | 0 < (q : ℝ) ∧ (q : ℝ) < lonerCutoff a b c} ∧
      Tendsto (fun q : unitInterval => (J q : ℝ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto J
        (comap (fun q : unitInterval => (q : ℝ))
          (nhdsWithin (lonerCutoff a b c) (Set.Iio (lonerCutoff a b c)))) atTop) ∧
    (∀ q : unitInterval, lonerCutoff a b c ≤ (q : ℝ) → (q : ℝ) < 1 →
      ∀ n : ℕ,
        StrictMonoOn (fun j => survivalProb a b c d q n j 0) (Set.Icc 0 n) ∧
        BestReply a b c d q n n)

end WantedExt.Biology.OptimalEndGameDefectionsWanted
