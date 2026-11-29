/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.Hydraulics.PipeNetwork
import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian

/-!
# Two-terminal parallel pipe-flow equations

## i. Overview

For a finite family of pipes oriented from `false` to `true`, the incidence
balance at the two terminals is equivalent to the signed branch flows summing
to the terminal flow. The pressure or head at `false` is the signed drop, and
at `true` it is zero. No sign condition on resistances or flows is needed.

## ii. References

- `PhyslibExt.FluidDynamics.Hydraulics.PipeNetwork` for the signed square-law
  pipe equations.
- `MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian` for the transpose
  incidence-matrix action on a node potential.
-/

namespace FluidDynamics.Hydraulics.PipeNetwork

open Matrix MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian

/-- **Pipe-flow equations for parallel pipes.** For a finite family of arcs all
oriented from `false` to `true`, prescribe net inflows `-Q` and `Q` and node
potentials `d` and `0`, respectively. The pipe-flow equations hold exactly when
each signed square-law drop equals `d` and the signed flows sum to `Q`. This
also applies to an empty family (then `Q = 0` and there is no drop constraint).
No sign assumption is made on the resistances or flows. -/
public theorem pipeFlowEquations_parallel_iff {E : Type*} [Fintype E] [DecidableEq E]
    (R q : E → ℝ) (d Q : ℝ) :
    IsPipeFlowEquations (fun _ => false) (fun _ => true) R q
        (fun v => if v then Q else -Q) (fun v => if v then 0 else d) ↔
      (∀ e, d = R e * q e * |q e|) ∧ Q = ∑ e, q e := by
  constructor
  · intro h
    have hsum := congrFun h.1 true
    rw [incidence_mulVec] at hsum
    exact ⟨fun e => by simpa using pipeFlowEquations_head_drop h e, by simpa using hsum.symm⟩
  · rintro ⟨hdrop, hsum⟩
    unfold IsPipeFlowEquations
    constructor
    · funext v
      cases v <;> rw [incidence_mulVec] <;> simp [hsum]
    · funext e
      simpa [Pi.neg_apply, incidenceMatrix_transpose_mulVec_apply] using hdrop e

end FluidDynamics.Hydraulics.PipeNetwork
