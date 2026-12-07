/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Probability.ProbabilityMassFunction.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.ProbabilisticHardnessWanted

open _root_.Turing

/-- Run a uniform binary multi-tape machine with one independent fair coin per step.
The two branches share their finite state space and tapes; `A false` supplies the
initial state. Halted configurations remain fixed, so unused coins are padding. -/
noncomputable def runWithCoins {tapes states : ℕ}
    (A : Bool → MultiTapeTM tapes Bool (Fin states)) (x coins : List Bool) :
    Cfg tapes Bool (Fin states) x :=
  coins.foldl (fun cfg b ↦ (A b).step cfg) ((A false).initCfg x)

/-- Every coin sequence halts within `T` evaluated at the input's length. -/
def RunsInTime {tapes states : ℕ}
    (A : Bool → MultiTapeTM tapes Bool (Fin states)) (T : ℕ → ℕ) : Prop :=
  ∀ (x : List Bool) (r : Fin (T x.length) → Bool),
    (runWithCoins A x (List.ofFn r)).Halted

/-- Count the coin strings yielding a halted computation with the entire correct output. -/
noncomputable def successCount {tapes states : ℕ}
    (A : Bool → MultiTapeTM tapes Bool (Fin states))
    (f : List Bool → List Bool) (T : ℕ → ℕ) (x : List Bool) : ℕ :=
  Set.ncard {r : Fin (T x.length) → Bool |
    (runWithCoins A x (List.ofFn r)).Halted ∧
      (runWithCoins A x (List.ofFn r)).output = f x}

/-- Per-input whole-string success with probability at least `2/3`, using the
finite counting convention of `Cslib.Complexity.Classes.BPP`. -/
def ComputesOn {tapes states : ℕ}
    (A : Bool → MultiTapeTM tapes Bool (Fin states))
    (f : List Bool → List Bool) (T : ℕ → ℕ) (x : List Bool) : Prop :=
  2 * 2 ^ (T x.length) ≤ 3 * successCount A f T x

/-- Infinitely-often hardness uses one infinite set of lengths shared by all
algorithms, with an algorithm-dependent cutoff within that set. -/
def InfinitelyOftenHard (f : List Bool → List Bool) (T : ℕ → ℕ) : Prop :=
  ∃ S : Set ℕ, S.Infinite ∧
    ∀ (tapes states : ℕ) (A : Bool → MultiTapeTM tapes Bool (Fin states)),
      RunsInTime A T → ∃ n₀ : ℕ, ∀ x : List Bool,
        x.length ∈ S → n₀ ≤ x.length →
          3 * successCount A f T x < 2 * 2 ^ (T x.length)

/-- Distributional hardness bounds the probability of inputs on which per-input
success is at least `2/3`. `X n` is a probability mass function on `n`-bit strings. -/
def DistributionallyHard (f : List Bool → List Bool) (T : ℕ → ℕ)
    (X : (n : ℕ) → PMF (Fin n → Bool)) (μ : ENNReal) : Prop :=
  ∀ (tapes states : ℕ) (A : Bool → MultiTapeTM tapes Bool (Fin states)),
    RunsInTime A T → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (X n).toOuterMeasure {x : Fin n → Bool | ComputesOn A f T (List.ofFn x)} ≤ μ

/-- **Hardness of a multi-output function on almost all inputs for probabilistic
time.** For a bitstring-valued function `f` with output length `k` of the input
length, the missing predicate is specified to hold exactly when every uniform
probabilistic algorithm running within `T` steps has an input-length cutoff
beyond which its probability of producing the entire string `f x` is strictly
less than `2/3` on every input.

The machine convention is CSLib's binary multi-tape model with finite control
and at most one independent fair coin per transition. There are `T x.length`
coins; early halting ignores the remaining coins. Runtime is bounded by
`T x.length` itself. The subtype specifies a definition, rather than asserting
that every function is hard. `InfinitelyOftenHard` and `DistributionallyHard`
give the corresponding length-set and input-distribution refinements.

Source: Lijie Chen and Roei Tell, "Hardness vs Randomness, Revised: Uniform,
Non-Black-Box, and Instance-Wise", FOCS (2021), ECCC TR21-080,
<https://eccc.weizmann.ac.il/report/2021/080/>. -/
def_wanted hardness_on_almost_all_inputs
    (f : List Bool → List Bool) (k T : ℕ → ℕ)
    (h_length : ∀ x : List Bool, (f x).length = k x.length) :
    { hard : Prop // hard ↔
      ∀ (tapes states : ℕ) (A : Bool → MultiTapeTM tapes Bool (Fin states)),
        RunsInTime A T → ∃ n₀ : ℕ, ∀ x : List Bool, n₀ ≤ x.length →
          3 * successCount A f T x < 2 * 2 ^ (T x.length) }

end Cslib.ProbabilisticHardnessWanted
