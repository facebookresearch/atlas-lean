/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.WardropExistence

namespace MathlibExt.GameTheory.SelfishRouting.RoutingInstance

@[expose] public section

/-- In a finite nonatomic routing instance without edge capacities and with
nonnegative demands, continuous nondecreasing latencies on `[0, ∞)` characterize
Wardrop equilibria as global minimizers of the Beckmann potential over feasible
flows. On feasible flows, `beckmannPotential_eq_sum_integral` identifies the
existing potential with `∑ e, ∫ x in 0..N.edgeFlow f e, N.latency e x`.

If every latency is strictly increasing on `[0, ∞)`, any two feasible equilibria
for the same demand have identical edge flows, since their edge latencies agree.
Path flows need not be unique.

Source: N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.),
*Algorithmic Game Theory*, Cambridge University Press, 2007, chapter 18
(T. Roughgarden), Theorem 18.8 and Proposition 18.11. -/
public theorem_wanted isWardrop_iff_isMinOn_beckmannPotential_and_edgeFlow_unique
    {E ι P : Type*} [Fintype E] [Fintype ι] [Fintype P]
    [DecidableEq E] [DecidableEq ι] (N : RoutingInstance E ι P) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i)
    (hcont : ∀ e, ContinuousOn (N.latency e) (Set.Ici 0))
    (hmono : ∀ e, MonotoneOn (N.latency e) (Set.Ici 0)) :
    (∀ (f : P → ℝ) (hf : N.IsFeasible r f),
      N.IsWardrop f ↔ IsMinOn N.beckmannPotential {g | N.IsFeasible r g} f) ∧
    (∀ (hstrict : ∀ e, StrictMonoOn (N.latency e) (Set.Ici 0))
      (f g : P → ℝ) (hf : N.IsFeasible r f) (hg : N.IsFeasible r g)
      (hWf : N.IsWardrop f) (hWg : N.IsWardrop g),
      N.edgeFlow f = N.edgeFlow g)

end

end MathlibExt.GameTheory.SelfishRouting.RoutingInstance
