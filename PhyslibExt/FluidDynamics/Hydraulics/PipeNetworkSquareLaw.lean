/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkParallel
public import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkSeries

/-!
# Series and parallel square laws for pipe networks

## i. Overview

The signed square-law pipe model gives local reductions for finite branch
families: nonnegative dissipation on nonnegative-resistance branches; a
series path whose continuity equations force a common flow and whose
resistances add; and parallel families admitting same-direction splits.
The positive parallel case requires a nonempty family and strictly positive
resistances. An ideal branch instead forces zero drop, and the number of
ideal branches controls uniqueness at nonzero total flow.

## ii. Key results

- `FluidDynamics.Hydraulics.PipeNetwork.pipe_network_square_law` combines the
  branch dissipation, series path, and positive and ideal parallel results.

## iii. Table of contents

- A. Series and parallel square laws

## iv. References

- *Atkinson resistance*, Wikipedia, the opening equation and its immediately
  following variable definitions.
  <https://en.wikipedia.org/wiki/Atkinson_resistance>
  In the ventilation reading of the real-valued pipe equations, the node
  potentials are pressures and their differences are pressure drops.
  The actual-state resistance has units of pressure per squared volumetric
  flow and absorbs the actual-to-reference density ratio. The signed law and
  local reductions follow from the stipulated pipe model, not from the article.
- `PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkSeries` and
  `PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkParallel` for the component results.
-/

namespace FluidDynamics.Hydraulics.PipeNetwork

/-! ## A. Series and parallel square laws -/

/-- **Series and parallel square laws for pipe networks.** For the finite signed
pipe-flow equations, each nonnegative-resistance branch has nonnegative flow
times drop. On the path from `0` to `Fin.last n` with arcs `i.castSucc → i.succ`,
net inflows `-Q` at the start and `Q` at the end add to zero if the terminals
coincide; interior net inflows are zero. Every branch carries `Q`, and the
endpoint drop is `(∑ i, Rₛ i) * Q * |Q|`, zero for the empty path.

For a nonempty parallel family with all resistances positive there is a
positive equivalent resistance `Rₑ` with `1 / √Rₑ = ∑ e, 1 / √(R e)`. A
same-direction split exists exactly at drop `Rₑ * Q * |Q|`, including at zero
flow. If any branch has zero resistance, a split instead requires zero drop,
zero flow on every nonzero-resistance branch, the signed total `Q`, and all
flows nonnegative or all nonpositive. At zero drop such a split exists for
any prescribed `Q`, is unique with exactly one ideal branch, and is nonunique
with at least two ideal branches and nonzero `Q`. The series and ideal-branch
claims do not require positivity of the nonzero resistances.

For mine ventilation, interpret the node potentials as pressures, not
piezometric heads, and their differences as pressure drops. Thus `R` (or
`Rₛ` in series) has units of pressure per squared volumetric flow. It is the
actual-state coefficient: use `(ρactual / ρref) * Rref` when starting from
reference-density data with `ρref > 0`. Source for that convention: *Atkinson
resistance*, Wikipedia, the opening equation and its immediately following
variable definitions. The signed law and local reductions use the stipulated
finite pipe-flow equations. -/
public theorem pipe_network_square_law {E : Type*} [Fintype E] [DecidableEq E]
    (R : E → ℝ) :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {tail head : E → V} {q : E → ℝ}
      {b h : V → ℝ}, IsPipeFlowEquations tail head R q b h →
        ∀ e, 0 ≤ R e → 0 ≤ q e * (h (tail e) - h (head e))) ∧
    (∀ {n : ℕ} {Rₛ q : Fin n → ℝ} {h : Fin (n + 1) → ℝ} {Q : ℝ},
      IsPipeFlowEquations Fin.castSucc Fin.succ Rₛ q
          (fun v => (if v = Fin.last n then Q else 0) - (if v = 0 then Q else 0)) h →
        (∀ i, q i = Q) ∧ h 0 - h (Fin.last n) = (∑ i, Rₛ i) * Q * |Q|) ∧
    (Nonempty E → (∀ e, 0 < R e) →
      ∃ Rₑ > 0, 1 / Real.sqrt Rₑ = ∑ e, 1 / Real.sqrt (R e) ∧
        ∀ d Q, (∃ q, IsSameDirectionParallelFlow R d Q q) ↔ d = Rₑ * Q * |Q|) ∧
    ((∃ e, R e = 0) → ∀ d Q q,
      IsSameDirectionParallelFlow R d Q q ↔
        d = 0 ∧ (∀ e, R e ≠ 0 → q e = 0) ∧ Q = ∑ e, q e ∧
        ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0))) ∧
    ((∃ e, R e = 0) → ∀ Q, ∃ q, IsSameDirectionParallelFlow R 0 Q q) ∧
    ((∃! e, R e = 0) → ∀ Q, ∃! q, IsSameDirectionParallelFlow R 0 Q q) ∧
    ((∃ e f, R e = 0 ∧ R f = 0 ∧ e ≠ f) →
      ∀ Q ≠ 0, ∃ q q', q ≠ q' ∧
        IsSameDirectionParallelFlow R 0 Q q ∧ IsSameDirectionParallelFlow R 0 Q q') := by
  refine ⟨?_, ?_, ?_, parallel_with_ideal_branch_iff, parallel_ideal_split_exists,
    parallel_ideal_split_unique, fun hz _ hQ => parallel_ideal_split_nonunique hz hQ⟩
  · intro V _ _ tail head q b h hp
    exact pipeFlowEquations_branch_dissipation_nonneg hp
  · intro n Rₛ q h Q hp
    exact pipeFlowEquations_series hp
  · intro hne hpos
    exact @parallel_equivalent_resistance E _ _ hne R hpos

end FluidDynamics.Hydraulics.PipeNetwork
