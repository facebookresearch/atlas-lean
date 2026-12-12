/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Effective resistance, capacity and modulus on a finite simple graph

Give every edge of a finite simple graph `G` unit resistance. A *potential* is a function
`u : V → ℝ`; by Ohm's law the current from `v` to a neighbour `w` is `u v - u w`, so the net
current out of `v` is `(L u) v`, with `L = G.lapMatrix ℝ` the graph Laplacian. A potential
`u` sends a unit current from `a` to `b` when `L u = δ_a - δ_b`, and the *effective resistance*
`R_eff(a, b)` is the potential difference `u a - u b` of such a potential (it does not depend on
the choice of `u` when `G` is connected, because two potentials differ by a function that is
constant on connected components). The *effective conductance* is `C_eff = 1 / R_eff`.

The *capacity* `cap(a, b)` is the infimum of the energy `∑_{uv ∈ E} (U u - U v)²` over the
functions `U` with `U a = 0` and `U b = 1`. A *density* is a function `ρ` on the edges with
values in `[0, ∞)`; its `ρ`-length along a path is the sum of its values on the edges of the
path, and the *modulus* `Mod(a, b)` of the family of paths from `a` to `b` is the infimum of
the energy `∑_e ρ(e)²` over the densities such that every path from `a` to `b` has `ρ`-length
at least `1`.

`EndpointMapMultigraph.effectiveResistance` is, for a multigraph with edge weights, the reciprocal
of the minimum energy, that is of the capacity; here the effective resistance is defined as the
page defines it, as a potential difference, and `capacity` as the minimum energy.

Values of the infima follow Lean's convention `sInf ∅ = 0`: for `a = b` no function `U` has
`U a = 0` and `U a = 1`, and no density is admissible because the one-vertex path has length `0`,
so `cap(a, a) = Mod(a, a) = 0`.

## Main definitions

* `SimpleGraph.IsUnitCurrentPotential`, `SimpleGraph.effectiveResistance`,
  `SimpleGraph.effectiveConductance`: potentials sending a unit current, effective resistance and
  conductance;
* `SimpleGraph.edgeEnergy`, `SimpleGraph.capacity`: energy of a function and capacity;
* `SimpleGraph.modulus`: the modulus of the family of paths from `a` to `b`.

## Main results

* `SimpleGraph.effectiveResistance_eq_of_potential`: in a connected graph, the effective
  resistance is `u a - u b` for every potential `u` sending a unit current from `a` to `b`.

## References

* J. Ericson, P. Poggi-Corradini and H. Zhang, *Effective resistance on graphs and the
  Epidemic quasimetric*, Involve 7 (2014) 97–124, doi:10.2140/involve.2014.7.97
  (arXiv:1210.1460), Sections 5 and 6.
-/

@[expose] public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **A potential sending a unit current from `a` to `b`**: `L u = δ_a - δ_b`, where `L` is the
graph Laplacian and `(L u) v = ∑_{w ∼ v} (u v - u w)` is the net current out of `v` under Ohm's
law with unit resistances. -/
def IsUnitCurrentPotential (a b : V) (u : V → ℝ) : Prop :=
  G.lapMatrix ℝ *ᵥ u = Pi.single a 1 - Pi.single b 1

/-- **Effective resistance** `R_eff(a, b)`: the potential difference `u a - u b` needed to send a
unit current from `a` to `b`, taken as the supremum of the set of those potential differences. In
a connected graph the set has exactly one element (`effectiveResistance_eq_of_potential`).

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 5 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def effectiveResistance (a b : V) : ℝ :=
  sSup {r | ∃ u : V → ℝ, G.IsUnitCurrentPotential a b u ∧ u a - u b = r}

/-- **Effective conductance** `C_eff(a, b) = 1 / R_eff(a, b)`. -/
noncomputable def effectiveConductance (a b : V) : ℝ :=
  (G.effectiveResistance a b)⁻¹

/-- **The energy** `∑_{uv ∈ E} (U u - U v)²` of a function `U : V → ℝ` on the vertices. -/
noncomputable def edgeEnergy (U : V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => (U u - U v) ^ 2, fun u v => by ring⟩ e

/-- **Capacity** `cap(a, b)`: the infimum of the energy of the functions `U` with `U a = 0` and
`U b = 1`.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 6.1 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def capacity (a b : V) : ℝ :=
  sInf (G.edgeEnergy '' {U : V → ℝ | U a = 0 ∧ U b = 1})

/-- **Modulus** `Mod(a, b)` of the family of paths from `a` to `b`: the infimum of the energy
`∑_e ρ(e)²` of the densities `ρ ≥ 0` on the edges for which every path from `a` to `b` has
`ρ`-length at least `1`. The `ρ`-length of a path is the sum of `ρ` over its edges.

Source: J. Ericson, P. Poggi-Corradini and H. Zhang, "Effective resistance on graphs and the
Epidemic quasimetric", Involve 7 (2014) 97–124, Section 6.2 (doi:10.2140/involve.2014.7.97,
arXiv:1210.1460). -/
noncomputable def modulus (a b : V) : ℝ :=
  sInf ((fun ρ : Sym2 V → ℝ => ∑ e ∈ G.edgeFinset, ρ e ^ 2) ''
    {ρ : Sym2 V → ℝ | (∀ e ∈ G.edgeSet, 0 ≤ ρ e) ∧
      ∀ p : G.Path a b, 1 ≤ (p.1.edges.map ρ).sum})

/-- In a connected graph, the effective resistance is `u a - u b` for every potential `u`
sending a unit current from `a` to `b`: two such potentials differ by a function in the kernel of
the Laplacian, which is constant on the connected graph. -/
theorem effectiveResistance_eq_of_potential (hG : G.Connected) {a b : V} {u : V → ℝ}
    (hu : G.IsUnitCurrentPotential a b u) : G.effectiveResistance a b = u a - u b := by
  have hset : {r | ∃ u' : V → ℝ, G.IsUnitCurrentPotential a b u' ∧ u' a - u' b = r} =
      {u a - u b} := by
    ext r
    constructor
    · rintro ⟨u', hu', rfl⟩
      have h0 : G.lapMatrix ℝ *ᵥ (u - u') = 0 := by
        rw [Matrix.mulVec_sub, hu, hu', sub_self]
      have h := (lapMatrix_mulVec_eq_zero_iff_forall_reachable G).1 h0 a b (hG.preconnected a b)
      simp only [Pi.sub_apply] at h
      simp only [Set.mem_singleton_iff]
      linarith
    · rintro rfl
      exact ⟨u, hu, rfl⟩
  rw [effectiveResistance, hset, csSup_singleton]

end SimpleGraph
