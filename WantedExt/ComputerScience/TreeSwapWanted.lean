/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.Regret
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# TreeSwap: wanted construction

The distributional construction of Dagan, Daskalakis, Fishelson and Golowich,
*From External to Swap Regret 2.0: An Efficient Reduction for Large Action Spaces*
(STOC 2024, arXiv:2310.19786), Algorithm 1. See also Peng and Rubinstein,
*Fast Swap Regret Minimization and Applications to Approximate Correlated Equilibria*
(STOC 2024, arXiv:2310.19647).

An online learner is represented by its recommendation as a function of its random
seed and its observed loss history. Different restarted instances receive different
entries of a seed bank. This file states the construction, rather than a quantitative
regret theorem. The guarantee in Dagan et al., Theorem 3.1, has the narrower horizon
`M ^ (d - 1) ≤ T ≤ M ^ d`. No sampled-action guarantee is asserted.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Regret

open scoped BigOperators
open MeasureTheory

/-- Level `k.val + 1` advances after a block of this many rounds.
It equals `M ^ (d - (k.val + 1))`. -/
def treeSwapBlockSize (M d : ℕ) (k : Fin d) : ℕ :=
  M ^ (d - (k.val + 1))

/-- Level `k.val + 1` restarts after this many rounds. It equals `M ^ (d - k.val)`. -/
def treeSwapRestartSize (M d : ℕ) (k : Fin d) : ℕ :=
  M ^ (d - k.val)

/-- The `k.val + 1` digit of the zero-based round index, padded to depth `d`.
The most significant digit comes first; `Nat.getD_digits` gives the quotient formula. -/
def treeSwapDigit (M d t : ℕ) (k : Fin d) : ℕ :=
  (Nat.digits M t).getD (d - (k.val + 1)) 0

/-- Average losses of the completed blocks since the active level's last restart.
The unfinished block is excluded, so no future loss is read. -/
noncomputable def treeSwapFeedback {K : Type*} (M d : ℕ) (k : Fin d)
    (history : List (K → ℝ)) : List (K → ℝ) :=
  let b := treeSwapBlockSize M d k
  let r := treeSwapRestartSize M d k
  let start := history.length / r * r
  List.ofFn fun j : Fin (history.length / b % M) =>
    fun a => (∑ i : Fin b, (history.getD (start + j.val * b + i.val) 0) a) / (b : ℝ)

/-- A causal interaction: the adversary sees the past distributions and losses and
the current distribution. Learner and adversary seeds are separate arguments. -/
noncomputable def regretInteraction {K Ξ Ω : Type*} [Fintype K]
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ)
    (ξ : Ξ) (ω : Ω) : ℕ → List ((K → ℝ) × (K → ℝ))
  | 0 => []
  | n + 1 =>
    let history := regretInteraction A B ξ ω n
    let p : K → ℝ := (A ξ (history.map Prod.snd)).weights
    history ++ [(p, B ω history p)]

/-- A learner's recommendation is measurable in its seed and every finite loss history. -/
def IsMeasurableRegretLearner {K Ξ : Type*} [Fintype K] [MeasurableSpace Ξ]
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) : Prop :=
  ∀ (n : ℕ) (a : K), Measurable fun x : Ξ × (Fin n → K → ℝ) =>
    (A x.1 (List.ofFn x.2)).weights a

/-- An adaptive adversary supplies a loss in the allowed class, measurably in its
seed, the finite history of play and losses, and the current distribution. -/
def IsRegretAdversary {K Ω : Type*} [MeasurableSpace Ω] (F : Set (K → ℝ))
    (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ) : Prop :=
  (∀ ω history p, B ω history p ∈ F) ∧
    ∀ (n : ℕ) (a : K),
      Measurable fun x : Ω × ((Fin n → (K → ℝ) × (K → ℝ)) × (K → ℝ)) =>
        B x.1 (List.ofFn x.2.1) x.2.2 a

/-- Expected cumulative external regret against every adaptive adversary.
It holds exactly when the learner is measurable and, at every horizon `T`, for every measurable
adaptive adversary with losses in `F` and every seed law of the adversary, the external regret
over the first `T` rounds is integrable with expectation at most `R T`.
The product measure makes the two random seeds independent; measurability is
required so the outer expectation has its probabilistic meaning. -/
def HasExpectedExternalRegret {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [MeasurableSpace Ξ] (F : Set (K → ℝ))
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (R : ℕ → ℝ) : Prop :=
  IsMeasurableRegretLearner A ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ) (T : ℕ),
      IsRegretAdversary F B →
      let regret := fun x : Ξ × Ω =>
        let history := regretInteraction A B x.1 x.2 T
        externalRegret (fun t : Fin T => (history.getD t.val (0, 0)).1)
          (fun t : Fin T => (history.getD t.val (0, 0)).2)
      Integrable regret (μ.prod ν) ∧ ∫ x, regret x ∂(μ.prod ν) ≤ R T

/-- Expected normalized distributional swap regret against every adaptive adversary.
It holds exactly when `1 ≤ T`, the learner is measurable and, for every measurable adaptive
adversary with losses in `F` and every seed law of the adversary, the swap regret over the first
`T` rounds divided by `T` is integrable with expectation at most `ε`.
The existing `swapRegret` is cumulative, hence the explicit division by `T`. -/
def HasExpectedSwapRegret {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [MeasurableSpace Ξ] (F : Set (K → ℝ))
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (T : ℕ) (ε : ℝ) : Prop :=
  1 ≤ T ∧ IsMeasurableRegretLearner A ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ),
      IsRegretAdversary F B →
      let regret := fun x : Ξ × Ω =>
        let history := regretInteraction A B x.1 x.2 T
        swapRegret (fun t : Fin T => (history.getD t.val (0, 0)).1)
          (fun t : Fin T => (history.getD t.val (0, 0)).2) / (T : ℝ)
      Integrable regret (μ.prod ν) ∧ ∫ x, regret x ∂(μ.prod ν) ≤ ε

/-- **TreeSwap, distributional construction.** For a finite nonempty action type,
a convex class of `[0,1]` loss vectors, and an external-regret learner `A`, construct
a causal learner on `1 ≤ T ≤ M ^ d` rounds, with `M ≥ 2` and `d ≥ 1`.

At zero-based round `history.length` (round `t - 1` in one-based notation), level
`k.val + 1` uses the seed indexed by the prefix `history.length / M ^ (d - k.val)`.
Its feedback consists exactly of the completed blocks since that node's restart.
The played distribution is the uniform mixture of the `d` current recommendations.

The digit and feedback clauses record the positional indexing and the legality of
the block averages. The seed bank allows independent random seeds for restarted
instances without identifying distributional play with sampled-action play.

Source: Dagan, Daskalakis, Fishelson and Golowich, *From External to Swap Regret 2.0*
(STOC 2024, arXiv:2310.19786), Algorithm 1. Theorem 3.1's regret guarantee applies
only when `M ^ (d - 1) ≤ T ≤ M ^ d`; its quantitative bound is not part of this
construction statement. -/
public def_wanted treeSwap {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [MeasurableSpace Ξ] (F : Set (K → ℝ)) (hF : Convex ℝ F)
    (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (R : ℕ → ℝ)
    (hA : HasExpectedExternalRegret F A μ R)
    (M d T : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d) (hT : 1 ≤ T) (hTmax : T ≤ M ^ d) :
    { P : (Fin d → ℕ → Ξ) → List (K → ℝ) → Convexity.StdSimplex ℝ K //
      IsMeasurableRegretLearner P ∧
      ∀ seed history, (∀ l ∈ history, l ∈ F) → history.length < T →
        (∀ k : Fin d, treeSwapDigit M d history.length k < M) ∧
        history.length = ∑ k : Fin d,
          treeSwapDigit M d history.length k * treeSwapBlockSize M d k ∧
        (∀ k : Fin d, (treeSwapFeedback M d k history).length =
          treeSwapDigit M d history.length k) ∧
        (∀ k : Fin d, ∀ l ∈ treeSwapFeedback M d k history, l ∈ F) ∧
        ∀ a, (P seed history).weights a =
          (∑ k : Fin d,
            (A (seed k (history.length / treeSwapRestartSize M d k))
              (treeSwapFeedback M d k history)).weights a) / (d : ℝ) }

end MathlibExt.GameTheory.Regret
