/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.FluidDynamics.Hydraulics.PoiseuilleSeries
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr

/-! # Least-squares estimates of microvascular network flows -/

@[expose] public section

namespace WantedExt.Biology.LeastSquaresFlowEstimateWanted

open FluidDynamics.Hydraulics.PoiseuilleSeries (Tube)
open scoped BigOperators

noncomputable def flowMatrix {N S : Type*} [DecidableEq N]
    (start finish : S → N) (tube : S → Tube) : Matrix S N ℝ :=
  fun j k => if k = start j then (tube j).resistance⁻¹
    else if k = finish j then -(tube j).resistance⁻¹ else 0

noncomputable def feasiblePressures {N S : Type*} [Fintype N] [Fintype S]
    [DecidableEq N] (start finish : S → N) (tube : S → Tube)
    (interior knownBoundary prescribedPressure : Finset N)
    (externalInflow pressureBoundary : N → ℝ) : Set (N → ℝ) :=
  let M := flowMatrix start finish tube
  let L : Matrix N S ℝ := fun i j =>
    if i = start j then -1 else if i = finish j then 1 else 0
  let K := L * M
  let modifiedK : Matrix N N ℝ := fun i k =>
    if i ∈ prescribedPressure then (if i = k then 1 else 0) else K i k
  let b : N → ℝ := fun i =>
    if i ∈ prescribedPressure then pressureBoundary i else -externalInflow i
  {p | ∀ i ∈ interior ∪ knownBoundary, modifiedK.mulVec p i = b i}

/-- A **least-squares flow estimate** on a finite microvascular network is a pressure
assignment `p` satisfying the prescribed constraints and globally minimizing
`D(p) = (1/2) kPressure ∑ i, w i (p i - pressureTarget i)^2 +
(1/2) kShear ∑ j, (tube j).length (τ j(p) - shearTarget j)^2`.
The returned subtype carries both feasibility and `IsMinOn D feasible p`.

Nodes and independently indexed segments are finite. The underlying undirected graph
is connected in Mathlib's sense, including a nonempty node set; parallel segments are
allowed, and `start j ≠ finish j`. Each segment uses `PoiseuilleSeries.Tube` with positive
radius, length and effective viscosity. Its conductance is the inverse of
`Tube.resistance = 8 μ_j ℓ_j / (π r_j^4)`, so `M` has this conductance at the start,
its negative at the end and zero elsewhere, and `Q(p) = M.mulVec p`.

The incidence matrix `L` has entries -1 at the start and +1 at the end, and `K = L * M`.
Conservation is `Kp = -externalInflow`, with zero external inflow at interior nodes.
Interior and boundary nodes are complementary. `knownBoundary` contains only boundary
nodes, and `prescribedPressure ⊆ knownBoundary`; the other known boundary nodes have
prescribed inflow. At prescribed-pressure nodes, replace the corresponding row of `K`
with the identity row and its right side with `pressureBoundary`. Impose the resulting
rows only on `interior ∪ knownBoundary`, and assume these constraints are feasible.
Boundary nodes outside `knownBoundary` impose no constraint.

Targets are fixed real node pressures and signed segment shear stresses. The weights
satisfy `kPressure > 0` and `kShear ≥ 0`. Node weights are
`w i = (1/2) ∑ j meeting i, (tube j).length`. Shear is
`τ j(p) = (4 μ / (π (tube j).radius^3)) Q j(p)`, with a fixed real, unindexed `μ`
separate from the segment effective viscosities. Flows are derived from the returned
pressure assignment. No uniqueness condition is imposed.

Source: B. C. Fry, J. Lee, N. P. Smith and T. W. Secomb,
"Estimation of blood flow rates in large microvascular networks", Microcirculation
19(6) (2012), 530–538, Methods, "Network hemodynamics", Eqs. (1)–(6) and Fig. 1 caption,
and "Estimation of flows with incomplete boundary conditions", Eqs. (7)–(12);
https://doi.org/10.1111/j.1549-8719.2012.00184.x;
https://pmc.ncbi.nlm.nih.gov/articles/PMC3407827/. -/
public def_wanted leastSquaresFlowEstimate (N S : Type*) [Fintype N] [Fintype S]
    [DecidableEq N] (start finish : S → N) (tube : S → Tube)
    (hNoLoops : ∀ j, start j ≠ finish j)
    (hConnected : (SimpleGraph.fromRel
      (fun i k : N => ∃ j : S, start j = i ∧ finish j = k)).Connected)
    (interior knownBoundary prescribedPressure : Finset N)
    (hKnownBoundary : Disjoint interior knownBoundary)
    (hPrescribedPressure : prescribedPressure ⊆ knownBoundary)
    (externalInflow pressureBoundary pressureTarget : N → ℝ)
    (hInteriorInflow : ∀ i ∈ interior, externalInflow i = 0)
    (shearTarget : S → ℝ) (μ kPressure kShear : ℝ)
    (hPressureWeight : 0 < kPressure) (hShearWeight : 0 ≤ kShear)
    (hFeasible : (feasiblePressures start finish tube interior knownBoundary
      prescribedPressure externalInflow pressureBoundary).Nonempty) :
    let M := flowMatrix start finish tube
    let Q := fun p : N → ℝ => M.mulVec p
    let w := fun i : N => (1 / 2 : ℝ) *
      ∑ j : S, if start j = i ∨ finish j = i then (tube j).length else 0
    let τ := fun (p : N → ℝ) (j : S) =>
      (4 * μ / (Real.pi * (tube j).radius ^ 3)) * Q p j
    let D := fun p : N → ℝ =>
      (1 / 2 : ℝ) * kPressure * (∑ i : N, w i * (p i - pressureTarget i) ^ 2) +
      (1 / 2 : ℝ) * kShear *
        (∑ j : S, (tube j).length * (τ p j - shearTarget j) ^ 2)
    let feasible := feasiblePressures start finish tube interior knownBoundary
      prescribedPressure externalInflow pressureBoundary
    {p : N → ℝ // p ∈ feasible ∧ IsMinOn D feasible p}

end WantedExt.Biology.LeastSquaresFlowEstimateWanted
