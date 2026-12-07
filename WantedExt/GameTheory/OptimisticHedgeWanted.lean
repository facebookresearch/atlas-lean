/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.OptimisticHedgeFixedPoint
public import MathlibExt.GameTheory.RegretInducedLoss

@[expose] public section

namespace MathlibExt.GameTheory.OptimisticHedge

open scoped BigOperators
open MathlibExt.GameTheory.Regret
open MathlibExt.GameTheory.CorrelatedEquilibrium (pureCost)

/-- **Optimistic Hedge in a repeated normal-form game.** For finitely many players with
nonempty finite action sets, pure-profile losses in `[0, 1]`, and step size `η > 0`, construct
the mixed-play trajectory and expected-loss feedback. Play starts uniformly, previous losses
start at zero, and every player simultaneously applies normalized exponential reweighting by
`-η * (2 * currentLoss - previousLoss)`. Equivalently, the next play uses cumulative losses
through the current round plus that round's loss as the prediction for the next round.
External regret is the maximum cumulative excess loss over a fixed pure action.

Here `x t` is the page's play in round `t + 1`, whereas `loss (t + 1)` is that round's
expected loss vector against the opponents' independent mixed strategies. Thus `loss 0 = 0`
and the first update uses twice the first loss. `NeZero (n i)` supplies nonempty action sets.
The requested subtype constrains both sequences; it records a construction to be supplied.

Sources: ATLAS, *Optimistic Hedge in a repeated normal-form game*;
A. Rakhlin and K. Sridharan, *Optimization, Learning, and Games with Predictable Sequences*,
NeurIPS 2013, https://arxiv.org/abs/1311.1869;
V. Syrgkanis, A. Agarwal, H. Luo and R. E. Schapire, *Fast Convergence of Regularized Learning
in Games*, NeurIPS 2015, https://arxiv.org/abs/1507.00407;
C. Daskalakis, M. Fishelson and N. Golowich, *Near-Optimal No-Regret Learning in General Games*,
NeurIPS 2021, https://arxiv.org/abs/2108.06924. -/
public def_wanted optimisticHedge (m : ℕ) (n : Fin m → ℕ) [∀ i, NeZero (n i)]
    (cost : Fin m → (∀ i, Fin (n i)) → ℝ)
    (hcost : ∀ i s, 0 ≤ cost i s ∧ cost i s ≤ 1) (η : ℝ) (hη : 0 < η) :
    {run : (ℕ → ∀ i, Fin (n i) → ℝ) × (ℕ → ∀ i, Fin (n i) → ℝ) //
      let x := run.1
      let loss := run.2
      (∀ t i, IsSimplex (x t i)) ∧
      (∀ i a, x 0 i a = 1 / (n i : ℝ)) ∧
      (∀ i, loss 0 i = 0) ∧
      (∀ t i, loss (t + 1) i = pureCost cost (x t) i) ∧
      (∀ t i a, 0 ≤ loss (t + 1) i a ∧ loss (t + 1) i a ≤ 1) ∧
      (∀ t i, 0 < ∑ a, x t i a * Real.exp (-η *
        (2 * loss (t + 1) i a - loss t i a))) ∧
      (∀ t i, x (t + 1) i = expWeight (x t i)
        (fun a => -η * (2 * loss (t + 1) i a - loss t i a))) ∧
      (∀ t i, x (t + 1) i = expWeight (fun _ => 1 / (n i : ℝ))
        (fun a => -η * (cumulativeLoss
          (fun s : Fin (t + 1) => loss (s.val + 1) i) a + loss (t + 1) i a))) ∧
      (∀ T i, externalRegret (fun t : Fin T => x t.val i)
          (fun t : Fin T => loss (t.val + 1) i) =
        Finset.univ.sup' Finset.univ_nonempty (fun a : Fin (n i) =>
          ∑ t : Fin T, ((∑ b, x t.val i b * loss (t.val + 1) i b) -
            loss (t.val + 1) i a)))}

end MathlibExt.GameTheory.OptimisticHedge
