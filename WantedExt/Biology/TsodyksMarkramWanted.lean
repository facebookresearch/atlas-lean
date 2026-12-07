/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

namespace WantedExt.Biology.TsodyksMarkramWanted

open Filter
open scoped Topology

/-- A Tsodyks–Markram trajectory `(x, u)` with baseline utilization `U`, depression
recovery time `τD` and facilitation decay time `τF`, driven by the spike times
`spike k`, starting at rest: `x 0 = 1` and `u 0 = 0`. Both `x` and `u` are
right-continuous at every time `t ≥ 0`. At every time `t > 0` that is not a spike
time, `x` has derivative `(1 - x t) / τD` and `u` has derivative `-u t / τF`. At
each spike `spike k`, `x` and `u` have left limits `xMinus k` and `uMinus k` and
take the post-spike values `u (spike k) = uMinus k + U * (1 - uMinus k)` and
`x (spike k) = (1 - u (spike k)) * xMinus k`: utilization is updated before
resources are depleted. -/
def IsRestingSynapticState (U τD τF : ℝ) (spike : ℕ → ℝ)
    (x u : ℝ → ℝ) (xMinus uMinus : ℕ → ℝ) : Prop :=
  x 0 = 1 ∧ u 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt x (Set.Ici t) t ∧ ContinuousWithinAt u (Set.Ici t) t) ∧
    (∀ t : ℝ, 0 < t → t ∉ Set.range spike →
      HasDerivAt x ((1 - x t) / τD) t ∧ HasDerivAt u (-u t / τF) t) ∧
    ∀ k : ℕ,
      Tendsto x (𝓝[<] (spike k)) (𝓝 (xMinus k)) ∧
      Tendsto u (𝓝[<] (spike k)) (𝓝 (uMinus k)) ∧
      u (spike k) = uMinus k + U * (1 - uMinus k) ∧
      x (spike k) = xMinus k - u (spike k) * xMinus k ∧
      x (spike k) = (1 - u (spike k)) * xMinus k

/-- Response amplitude: post-spike utilization times pre-spike resources,
scaled by the absolute synaptic efficacy. -/
noncomputable def responseAmplitude (A : ℝ) (spike : ℕ → ℝ)
    (u : ℝ → ℝ) (xMinus : ℕ → ℝ) (k : ℕ) : ℝ :=
  A * u (spike k) * xMinus k

/-- **Tsodyks–Markram synaptic dynamics, invariance and depressing limit.**
For baseline utilization `0 < U ≤ 1`, positive depression recovery time `τD` and
absolute efficacy `A`, and a positive strictly increasing spike train, there is
for every `τF > 0` a resting synaptic trajectory satisfying the relaxation ODEs
and the ordered utilization/resource jumps in `IsRestingSynapticState`.
Both coordinates stay in `[0, 1]` at every nonnegative time. The first spike has
pre-spike state `(1, 0)`, post-spike state `(1 - U, U)`, and amplitude `A * U`.
For each fixed spike, pre-spike utilization tends to `0` and post-spike utilization
tends to `U` as `τF` tends to zero from above.

Indices are zero based: `spike 0` is the first spike. To specify a global
trajectory for all nonnegative times, the spike train is additionally assumed
nonaccumulating: its times tend to positive infinity. Strict ordering alone
allows finite accumulation and does not suffice for this global formulation.
Values at spike times are right limits, and left limits are explicit in the
state predicate. The depressing limit uses positive `τF`, not evaluation at zero.

Sources: M. V. Tsodyks and H. Markram, "The neural code between neocortical pyramidal
neurons depends on neurotransmitter release probability", Proceedings of the
National Academy of Sciences 94(2) (1997), 719–723,
https://doi.org/10.1073/pnas.94.2.719;
M. Tsodyks, K. Pawelzik and H. Markram, "Neural networks with dynamic synapses",
Neural Computation 10(4) (1998), 821–835, Eq. (2.2),
https://doi.org/10.1162/089976698300017502. -/
theorem_wanted tsodyks_markram_synaptic_dynamics
    (U τD A : ℝ) (hU_pos : 0 < U) (hU_le : U ≤ 1)
    (hτD : 0 < τD) (hA : 0 < A)
    (spike : ℕ → ℝ) (hspike_pos : 0 < spike 0)
    (hspike_order : StrictMono spike) (hspike_unbounded : Tendsto spike atTop atTop) :
    ∃ (x u : ℝ → ℝ → ℝ) (xMinus uMinus : ℝ → ℕ → ℝ),
      (∀ τF : ℝ, 0 < τF →
        IsRestingSynapticState U τD τF spike (x τF) (u τF)
          (xMinus τF) (uMinus τF) ∧
        (∀ t : ℝ, 0 ≤ t →
          x τF t ∈ Set.Icc 0 1 ∧ u τF t ∈ Set.Icc 0 1) ∧
        xMinus τF 0 = 1 ∧ uMinus τF 0 = 0 ∧
        u τF (spike 0) = U ∧ x τF (spike 0) = 1 - U ∧
        responseAmplitude A spike (u τF) (xMinus τF) 0 = A * U) ∧
      ∀ k : ℕ,
        Tendsto (fun τF : ℝ => uMinus τF k) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) ∧
        Tendsto (fun τF : ℝ => u τF (spike k)) (𝓝[>] (0 : ℝ)) (𝓝 U)

end WantedExt.Biology.TsodyksMarkramWanted
