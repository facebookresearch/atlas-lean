/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.BlumMansourHedge
public import MathlibExt.GameTheory.RegretBlumMansour
public import MathlibExt.GameTheory.RegretInducedLoss

@[expose] public section

namespace MathlibExt.GameTheory.BlumMansour

open scoped BigOperators
open MathlibExt.GameTheory.Regret
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)
open Cslib.MachineLearning.BlumMansourHedge (copiesPlay)

/-- **Coupled Blum–Mansour dynamics in a repeated normal-form game.** For finitely many
players with nonempty finite action sets, pure-profile costs in `[0, 1]`, and a positive
horizon `T`, construct the copy proposals, the mixed-play trajectory, and the induced loss
feedback of simultaneous Blum–Mansour dynamics. Each player `i` with `mᵢ` actions runs `mᵢ`
copies of Hedge, one per action, each with learning rate `√(mᵢ ln mᵢ / T)`; in each round
the copies' distributions form the rows of a stochastic matrix, the player plays a
stationary distribution of that matrix, and each copy is charged the induced cost vector
scaled by the played probability of its action. All players move simultaneously, coupled
through the product profile: every player's loss vector is the expected cost against the
other players' current mixed play.

Here `q t i` is player `i`'s matrix of copy proposals in round `t`, `p t i` the played
stationary distribution, and `loss t i` the loss vector induced by that round's product
profile; rounds are counted from zero. `NeZero (n i)` supplies nonempty action sets and
`NeZero T` the source's standing positive-horizon assumption.

Sources: A. Blum and Y. Mansour, *From External to Internal Regret*, Journal of Machine Learning
Research 8 (2007), 1307–1324, §3. -/
public def_wanted blumMansour (m : ℕ) (n : Fin m → ℕ) [∀ i, NeZero (n i)]
    (cost : Fin m → (∀ i, Fin (n i)) → ℝ)
    (hcost : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1) (T : ℕ) [NeZero T] :
    {run : (Fin T → ∀ i, Fin (n i) → Fin (n i) → ℝ) ×
        (Fin T → ∀ i, Fin (n i) → ℝ) × (Fin T → ∀ i, Fin (n i) → ℝ) //
      let q := run.1
      let p := run.2.1
      let loss := run.2.2
      (∀ i, IsStationaryPlay (fun t j => q t i j) (fun t => p t i)) ∧
      (∀ i, (fun t j => q t i j) = copiesPlay
        (Real.sqrt (Fintype.card (Fin (n i)) * Real.log (Fintype.card (Fin (n i))) / T))
        (fun t => loss t i) (fun t => p t i)) ∧
      (∀ t i, loss t i = pureCost cost (p t) i) ∧
      (∀ t i a, 0 ≤ loss t i a ∧ loss t i a ≤ 1)}

end MathlibExt.GameTheory.BlumMansour
