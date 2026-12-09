/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.HedgeGameDynamics
public import MathlibExt.Analysis.Convex.MirrorDescentEntropy
public import MathlibExt.GameTheory.Regret

@[expose] public section

namespace MathlibExt.GameTheory.HedgeRegret

open scoped BigOperators
open Cslib.MachineLearning.Hedge (gameDynamics)
open MathlibExt.GameTheory.Regret (externalRegret)
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost productDist)
open MathlibExt.GameTheory.NoRegretDynamics (IsCoarseCorrelatedEq)

/-- For a positive horizon `T` and a natural number `n` of actions, the rate is
`sqrt (log n / T)` when `1 < n`, and `1` when `n ≤ 1`. -/
noncomputable def tunedRate (n T : ℕ) (hT : 0 < T) : Set.Ioi (0 : ℝ) :=
  if hn : 1 < n then
    ⟨Real.sqrt (Real.log (n : ℝ) / (T : ℝ)),
      Real.sqrt_pos.2 (div_pos (Real.log_pos (by exact_mod_cast hn))
        (Nat.cast_pos.2 hT))⟩
  else
    ⟨1, one_pos⟩

/-- **Each player in Hedge dynamics has vanishing average external regret.**
In a finite cost-minimization game with a nonempty player set, nonempty action sets
`Fin (n i)`, and pure-profile costs in `[0, 1]`, run simultaneous Hedge from unit weights for
`T > 0` rounds. With rate `sqrt (log (n i) / T)` for `1 < n i` and `1` otherwise,
player `i` has cumulative external regret at most `2 * sqrt (T * log (n i))` against the
pure-action expected costs under the opponents' current product mix. The time average of the
roundwise product distributions is an `epsilon`-coarse correlated equilibrium, with
`epsilon = max_i 2 * sqrt (log (n i) / T)`.

Rounds are `0, ..., T - 1`. All players update against the same round's mixed profile.

Sources: Tim Roughgarden, *CS364A: Algorithmic Game Theory, Lecture #17: No-Regret Dynamics*,
Stanford University, Fall 2013, §3, Proposition 3.1 (average external regret implies the
average-product approximate CCE); Sanjeev Arora, Elad Hazan and Satyen Kale,
*The Multiplicative Weights Update Method: a Meta-Algorithm and Applications*,
Theory of Computing 8 (2012), 121–164, §2.1, equation (2.6) (exponential update).
Theorem 2.3 assumes a learning rate at most one; it does not prove the stated estimate for
all of these rates. For the bound for two or more actions at the stated rate, see
`Cslib.MachineLearning.Hedge.regret_le_two_sqrt`. -/
theorem_wanted externalRegret_le_and_isCoarseCorrelatedEq
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n : ι → ℕ) [∀ i, NeZero (n i)]
    (cost : ι → (∀ i, Fin (n i)) → Set.Icc (0 : ℝ) 1)
    (T : ℕ) (hT : 0 < T) :
    let hn : ∀ i, 0 < n i := fun i => Nat.pos_of_ne_zero (NeZero.ne (n i))
    let c : ι → (∀ i, Fin (n i)) → Set.Icc (-1 : ℝ) 1 := fun i s =>
      ⟨(cost i s).val,
        ⟨(neg_nonpos.2 zero_le_one).trans (cost i s).property.1,
          (cost i s).property.2⟩⟩
    let p : ℕ → ∀ i, Fin (n i) → ℝ := fun t i a =>
      (gameDynamics hn c (fun j => tunedRate (n j) T hT) t i).2.weights a
    (∀ i, externalRegret (fun t : Fin T => p t.val i)
        (fun t : Fin T => pureCost (fun j s => (cost j s).val) (p t.val) i) ≤
      2 * Real.sqrt ((T : ℝ) * Real.log (n i : ℝ))) ∧
    IsCoarseCorrelatedEq (fun i s => (cost i s).val)
      (fun s => (∑ t : Fin T, productDist (p t.val) s) / (T : ℝ))
      (Finset.univ.sup' Finset.univ_nonempty
        (fun i => 2 * Real.sqrt (Real.log (n i : ℝ) / (T : ℝ))))

end MathlibExt.GameTheory.HedgeRegret
