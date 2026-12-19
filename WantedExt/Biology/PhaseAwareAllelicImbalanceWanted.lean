/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import Mathlib.Basic.NNReal.Basic

/-!
# Phase-aware likelihood for mosaic allelic imbalance

At each ordered heterozygous site, multiply the deviation of the observed B-allele frequency
from `1/2` by the inferred phase sign. The model's three physical states have emission centers
`0`, `Θ`, and `-Θ`. Transitions between the latter two states model phase switch errors;
transitions between either of them and the balanced state model alteration boundaries.

The initial weights, site-dependent transition probabilities and emission density evaluations
are inputs. Adding the site to the hidden state lets the model use the existing finite HMM
likelihood. This file specifies the likelihood and its ratio at a supplied maximizer and a
positive null likelihood. It does not specify parameter fitting, randomized-phase calibration,
false discovery rates, or sampling of boundary locations.

Source: P.-R. Loh, G. Genovese, R. E. Handsaker et al., *Insights into clonal haematopoiesis from
8,342 mosaic chromosomal alterations*, Nature 559 (2018), 350–355, Methods, “Detection of mCAs
using long-range haplotype phase”, https://doi.org/10.1038/s41586-018-0321-x.
-/

@[expose] public section

set_option autoImplicit false

namespace ProbabilityTheory.PhaseAwareAllelicImbalance

open Cslib.MachineLearning.Sequence.HiddenMarkov (HMM)
open scoped NNReal

/-- The phased B-allele frequency deviation is `baf - 1/2` for positive inferred phase (`true`)
and its negative otherwise (Loh et al. 2018, Methods, “Detection of mCAs using long-range
haplotype phase”). -/
noncomputable def phasedDeviation (phase : Bool) (baf : ℝ) : ℝ :=
  if phase then baf - 1 / 2 else -(baf - 1 / 2)

/-- The three expected phased deviations `0`, `θ`, and `-θ`, in that order, for a nonnegative
imbalance magnitude `θ` (Loh et al. 2018, Methods). -/
noncomputable def stateMean (θ : ℝ≥0) (state : Fin 3) : ℝ :=
  if state = 0 then 0 else if state = 1 then θ else -(θ : ℝ)

/-- Parameters of the three-state phase-aware HMM of Loh et al. (2018, Methods) for `n + 1`
ordered observations. The initial distribution and transition rows are normalized. The supplied
emission values are evaluated at a site, a center, and a phased observation; no density
normalization or estimation procedure is asserted by the structure. -/
structure Model (n : ℕ) where
  /-- The probability of each initial state. -/
  init : Fin 3 → ℝ≥0
  /-- `trans j s s'` is the probability of moving from `s` at `j` to `s'` at `j + 1`. -/
  trans : Fin n → Fin 3 → Fin 3 → ℝ≥0
  /-- The supplied emission value at the given site, center, and phased observation. -/
  emit : Fin (n + 1) → ℝ → ℝ → ℝ≥0
  /-- The initial distribution sums to one. -/
  init_sum : ∑ s, init s = 1
  /-- Each row of each transition matrix sums to one. -/
  trans_sum : ∀ j s, ∑ s', trans j s s' = 1

namespace Model

variable {n : ℕ}

/-- Encode the site index in the hidden state to represent the site-dependent model of
Loh et al. (2018, Methods) with the existing HMM. Only site zero has initial weight. A transition
before the last site advances by one site; the final indexed states are absorbing. -/
noncomputable def toHMM (m : Model n) (θ : ℝ≥0) : HMM (Fin (n + 1) × Fin 3) ℝ ℝ≥0 where
  init z := if z.1.val = 0 then m.init z.2 else 0
  trans z z' :=
    if hj : z.1.val < n then
      if z'.1.val = z.1.val + 1 then m.trans ⟨z.1.val, hj⟩ z.2 z'.2 else 0
    else if z = z' then 1 else 0
  emit z y := m.emit z.1 (stateMean θ z.2) y

/-- The likelihood at magnitude `θ` of phased B-allele frequencies at `n + 1` sites, obtained by
summing over hidden paths of `m.toHMM θ` (Loh et al. 2018, Methods). Values beyond the horizon
are padded by zero and are not read by the HMM likelihood. -/
noncomputable def likelihood (m : Model n) (phase : Fin (n + 1) → Bool)
    (baf : Fin (n + 1) → ℝ) (θ : ℝ≥0) : ℝ≥0 :=
  Cslib.MachineLearning.Sequence.HiddenMarkov.likelihood (m.toHMM θ)
    (fun j => if hj : j < n + 1 then phasedDeviation (phase ⟨j, hj⟩) (baf ⟨j, hj⟩) else 0) n

/-- The time-indexed encoding sums exactly the intended three-state path weights: the initial
weight, one transition at each of the `n` boundaries, and one emission at each observed site.
This is the finite path-sum form of the likelihood in Loh et al. (2018, Methods); the claim that
our site-indexed encoding gives this sum is stated here. -/
public theorem_wanted likelihood_eq_sum_paths (m : Model n) (phase : Fin (n + 1) → Bool)
    (baf : Fin (n + 1) → ℝ) (θ : ℝ≥0) :
    m.likelihood phase baf θ =
      ∑ z : Fin (n + 1) → Fin 3, m.init (z 0) *
        (∏ j : Fin n, m.trans j (z j.castSucc) (z j.succ)) *
        ∏ j, m.emit j (stateMean θ (z j)) (phasedDeviation (phase j) (baf j))

/-- The likelihood-ratio statistic at a supplied maximizer `θ` in the candidate set `magnitudes`,
assuming the null likelihood at `θ = 0` is positive. It divides the maximized likelihood by the
null likelihood without asserting existence of the maximizer or a null distribution
(Loh et al. 2018, Methods). -/
noncomputable def likelihoodRatio (m : Model n) (phase : Fin (n + 1) → Bool)
    (baf : Fin (n + 1) → ℝ) (magnitudes : Set ℝ≥0) (θ : ℝ≥0)
    (_hmem : θ ∈ magnitudes)
    (_hmax : ∀ η ∈ magnitudes, m.likelihood phase baf η ≤ m.likelihood phase baf θ)
    (_hnull : 0 < m.likelihood phase baf 0) : ℝ≥0 :=
  m.likelihood phase baf θ / m.likelihood phase baf 0

end Model

end ProbabilityTheory.PhaseAwareAllelicImbalance
