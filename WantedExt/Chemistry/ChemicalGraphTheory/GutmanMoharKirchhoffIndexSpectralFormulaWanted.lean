/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.EffectiveResistance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Gutman–Mohar Kirchhoff index spectral theorem

For a connected graph on `n` vertices, the Kirchhoff index (the sum of effective resistances
over all vertex pairs, with a unit resistor on every edge) equals `n` times the sum of the
reciprocals of the nonzero Laplacian eigenvalues.
-/

@[expose] public section

namespace WantedExt.Chemistry.ChemicalGraphTheory

/-- **Edges as unit resistors.** The edges of a simple graph `G` on `Fin n`, each listed
exactly once as an ordered pair `(u, v)` of adjacent vertices with `u < v`. With end maps
`(u, v) ↦ u` and `(u, v) ↦ v` and unit weights this is the electrical network with a unit
resistor on every edge of `G`, whose weighted Laplacian is the Laplacian `L = D - A` of `G`. -/
abbrev UnitResistorEdge {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  {p : Fin n × Fin n // p.1 < p.2 ∧ G.Adj p.1 p.2}

/-- **Kirchhoff index.** For a simple graph `G` on `Fin n`, with a unit resistor on every edge,
`Kf(G) = ∑_{x < y} r(x, y)` over unordered pairs of distinct vertices, where `r(x, y)` is the
effective resistance `EndpointMapMultigraph.effectiveResistance` of the unit-resistor network
(`UnitResistorEdge G`). That effective resistance is the reciprocal of the effective
conductance, the minimum Laplacian energy `xᵀ L x` of a potential with `x(s) = 0`, `x(t) = 1`;
for a connected graph and distinct vertices it is finite and positive and equals
`(e_x - e_y)ᵀ L⁺ (e_x - e_y)`, with `L⁺` the Moore–Penrose pseudoinverse of `L`.

Sources: Ivan Gutman and Bojan Mohar, *The Quasi-Wiener and the Kirchhoff Indices Coincide*,
Journal of Chemical Information and Computer Sciences 36(5) (1996) 982–985,
https://doi.org/10.1021/ci960007t. -/
noncomputable def resistanceKirchhoffIndex {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℝ :=
  ∑ x : Fin n, ∑ y : Fin n,
    if x < y then
      EndpointMapMultigraph.effectiveResistance (fun e : UnitResistorEdge G ↦ e.1.1)
        (fun e : UnitResistorEdge G ↦ e.1.2) (fun _ ↦ 1) x y
    else 0

/-- **Gutman–Mohar Kirchhoff index spectral theorem.** Let `G` be a finite connected simple
graph on `Fin n` (so `n ≥ 1`), with Laplacian `L = D - A` (`SimpleGraph.lapMatrix ℝ`) and
Laplacian eigenvalues `μ_i` listed with multiplicity (`Matrix.IsHermitian.eigenvalues`, indexed
by `Fin n` in no particular order). Then all `μ_i` are nonnegative and exactly one of them is
`0`, so, writing them in increasing order, `0 = μ_1 < μ_2 ≤ ⋯ ≤ μ_n` (for `n ≥ 2` connectedness
is exactly `μ_2 > 0`). With a unit resistor on every edge and the Kirchhoff index
`Kf(G) = ∑_{x < y} r(x, y)` (`resistanceKirchhoffIndex G`),

`Kf(G) = n ∑_{i = 2}^{n} 1 / μ_i`,

the sum over the nonzero Laplacian eigenvalues. For `n = 1` both sides are `0`. For a tree
`r(x, y) = d(x, y)`, so `Kf` is then the Wiener index. For disconnected graphs the effective
resistance between components is infinite and the formula does not apply.

Sources: Ivan Gutman and Bojan Mohar, *The Quasi-Wiener and the Kirchhoff Indices Coincide*,
Journal of Chemical Information and Computer Sciences 36(5) (1996) 982–985,
https://doi.org/10.1021/ci960007t. -/
public theorem_wanted resistanceKirchhoffIndex_eq_mul_sum_inv_laplacian_eigenvalues (n : ℕ)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.Connected) :
    let μ : Fin n → ℝ := (G.isHermitian_lapMatrix ℝ).eigenvalues
    (∀ i : Fin n, 0 ≤ μ i) ∧
      (Finset.univ.filter fun i : Fin n ↦ μ i = 0).card = 1 ∧
      resistanceKirchhoffIndex G = (n : ℝ) * ∑ i : Fin n, if μ i = 0 then 0 else 1 / μ i

end WantedExt.Chemistry.ChemicalGraphTheory
