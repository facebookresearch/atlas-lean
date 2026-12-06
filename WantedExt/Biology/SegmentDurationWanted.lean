/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace WantedExt.Biology.SegmentDurationWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The ladder step on the states `0, …, N - 1` and the exit `none`, which emits no position:
the exit goes to itself, state `0` goes to the exit, and state `i` goes to state `i - 1` for
`1 ≤ i < N`. -/
def ladderStep (N : ℕ) : Option (Fin N) → Option (Fin N)
  | none => none
  | some i => if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none

/-- The first time the ladder, entered at state `i`, reaches the exit, counting the entry
position. -/
noncomputable def ladderDuration (N : ℕ) (i : Fin N) : ℕ :=
  (hittingAfter (fun n x => (ladderStep N)^[n] x) {none} 0 (some i)).untopD 0

/-- First time a sampled positive counter reaches zero under decrementation.
The entry position is counted; a zero counter contributes no occupied position. -/
noncomputable def counterDuration (d : ℕ) : ℕ :=
  (hittingAfter (fun n x => Nat.pred^[n] x) {0} 0 d).untopD 0

/-- One position update with biological transition kernel `Q` and entry-duration
laws `ν`. After emitting the current position, decrement the counter. If it expires,
sample the next biological state using `Q` and its new counter using `ν`.
Counters and biological labels are distinct; zero is an instantaneous boundary,
not an additional emitted position. -/
noncomputable def counterStep {S : Type*} (Q : S → PMF S) (ν : S → PMF ℕ)
    (x : S × ℕ) : PMF (S × ℕ) :=
  if 1 < x.2 then PMF.pure (x.1, x.2 - 1)
  else (Q x.1).bind fun s => (ν s).map fun d => (s, d)

/-- The total duration `∑ᵢ (gᵢ + 1)` of `r` consecutive self-looping states, where `gᵢ` counts
the failures before exit from state `i`, so that state `i` occupies `gᵢ + 1` positions. -/
def chainDuration (r : ℕ) (g : Fin r → ℕ) : ℕ := ∑ i, (g i + 1)

/-- The law of the total duration `∑ᵢ (gᵢ + 1)` when the `r` failure counts `gᵢ` are independent
and geometric with success (exit) probability `p`. For the intended chain interpretation require
`r ≥ 1` and `0 < p < 1`. -/
noncomputable def chainDurationLaw (r : ℕ) (p : unitInterval) : Measure ℕ :=
  Measure.map (chainDuration r) (Measure.pi fun _ : Fin r => geometricMeasure p)

/-- **Expressiveness of segment-duration models.** Every probability law supported
within `{1, …, N}`, with `N ≥ 1`, is represented exactly by a ladder of `N`
non-self-looping states, whose entry may skip directly to any of them, and by a sampled,
decrementing duration counter. Zero weights are allowed. The entry law is a vector indexed by
`Fin N`: exactly `N` duration weights, with one normalization constraint. Counters can use any
positive-integer entry law, including a fixed duration, a finite window, or a geometric
duration. At segment boundaries the biological-state marginal is exactly the original
transition kernel `Q`; only the counter configuration is augmented, not the biological state
graph.

A chain of `r ≥ 1` self-looping states with common exit probability `0 < p < 1`
has negative-binomial duration mass `choose(d - 1, r - 1) * p^r * (1 - p)^(d - r)`
for `d ≥ r`, mean `r / p`, and a mode at least `r`. Its support is unbounded,
so it cannot equal any finite-window law. The case `r = 1` has geometric mass
`p * (1 - p)^(d - 1)` for `d ≥ 1`, mean `1 / p`, and mode `1`.

Sources: S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble,
"Transmembrane topology and signal peptide prediction using dynamic bayesian networks"
(2008), Background, Duration modeling, https://doi.org/10.1371/journal.pcbi.1000213;
L. R. Rabiner, "A tutorial on hidden Markov models and selected applications in speech
recognition", Proceedings of the IEEE 77 (1989), 257–286,
https://doi.org/10.1109/5.18626. -/
theorem_wanted segment_duration_expressiveness :
    (∀ (N : ℕ), 0 < N → ∀ (μ : PMF ℕ), μ.support ⊆ Set.Icc 1 N →
      ∃ w : PMF (Fin N),
        (∀ i : Fin N, w i = μ (i.val + 1)) ∧
        w.map (fun i => i.val + 1) = μ ∧
        w.map (ladderDuration N) = μ ∧
        (w.map (fun i => i.val + 1)).map counterDuration = μ ∧
        (∀ i : Fin N, ladderStep N (some i) ≠ some i) ∧
        Fintype.card (Fin N) = N) ∧
    (∀ (μ : PMF ℕ), μ 0 = 0 → μ.map counterDuration = μ) ∧
    (∀ (S : Type*) (Q : S → PMF S) (ν : S → PMF ℕ),
      (∀ s : S, ν s 0 = 0) → ∀ s : S,
      (∀ n : ℕ, 1 < n → counterStep Q ν (s, n) = PMF.pure (s, n - 1)) ∧
      (counterStep Q ν (s, 1)).map Prod.fst = Q s) ∧
    (∀ (r : ℕ), 0 < r → ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      (∀ d : ℕ, (chainDurationLaw r p).real {d} =
        if r ≤ d then
          ((d - 1).choose (r - 1) : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (d - r)
        else 0) ∧
      Integrable (fun d : ℕ => (d : ℝ)) (chainDurationLaw r p) ∧
      (∫ d : ℕ, (d : ℝ) ∂chainDurationLaw r p) = (r : ℝ) / (p : ℝ) ∧
      (∃ m : ℕ, r ≤ m ∧ ∀ d : ℕ,
        (chainDurationLaw r p).real {d} ≤ (chainDurationLaw r p).real {m}) ∧
      (∀ B : ℕ, ∃ d : ℕ, B < d ∧ 0 < chainDurationLaw r p {d}) ∧
      (∀ (N : ℕ) (μ : PMF ℕ), μ.support ⊆ Set.Icc 1 N →
        chainDurationLaw r p ≠ μ.toMeasure) ∧
      (r = 1 → ∀ d : ℕ, 1 ≤ d →
        (chainDurationLaw r p).real {d} = (p : ℝ) * (1 - (p : ℝ)) ^ (d - 1)) ∧
      (r = 1 → ∀ d : ℕ,
        (chainDurationLaw r p).real {d} ≤ (chainDurationLaw r p).real {1}) ∧
      Measure.map counterDuration (chainDurationLaw 1 p) = chainDurationLaw 1 p)

end WantedExt.Biology.SegmentDurationWanted
