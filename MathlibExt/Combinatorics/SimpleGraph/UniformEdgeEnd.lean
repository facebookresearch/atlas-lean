/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Degree bias at a uniform edge end

The experiment has two stages. Sample one unordered edge, then sample one member of its
endpoint set. Each edge of a simple graph has two distinct endpoints, so summing the mass at
one vertex counts its incident edges, including none when the vertex is isolated.
-/

open Finset
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

open Classical in
/-- **Sampling the end of a uniform edge.** In a finite simple graph with at least one edge,
choose an unordered edge uniformly and then select either of its endpoints with probability
$1/2$. The result is a distribution on the vertices.

Source: M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
distributions and their applications*, Phys. Rev. E 64 (2001), 026118,
[§II.A, paragraph before Eq. (8), p. 3](https://arxiv.org/pdf/cond-mat/0007235v2#page=3),
for sampling a vertex at the end of a randomly chosen edge. -/
@[expose] public noncomputable def uniformEdgeEnd [Finite V] (hE : G.edgeSet.Nonempty) : PMF V :=
  let edge := PMF.uniformFinset G.edgeSet.toFinite.toFinset
    (G.edgeSet.toFinite.toFinset_nonempty.mpr hE)
  edge.bind fun e =>
    PMF.uniformFinset e.toFinset (Finset.nonempty_iff_ne_empty.mpr e.toFinset_ne_empty)

/-- **Degree bias at a uniform edge end.** Let $G$ be a finite undirected simple graph with at
least one edge. Choose an unordered edge uniformly and then choose one of its two endpoints
with equal probability. For each vertex $v$, the probability of selecting $v$ is
$\deg_G(v)/\sum_{w\in V(G)}\deg_G(w)$.

Source: M. E. J. Newman, S. H. Strogatz and D. J. Watts, *Random graphs with arbitrary degree
distributions and their applications*, Phys. Rev. E 64 (2001), 026118,
[§II.A, paragraph before Eq. (8), p. 3](https://arxiv.org/pdf/cond-mat/0007235v2#page=3).
The paper states proportionality to vertex degree and normalizes the distribution of the
degree; the displayed per-vertex normalization for a fixed finite graph is proved here. -/
public theorem uniformEdgeEnd_probability [Fintype V] [DecidableRel G.Adj]
    (hE : G.edgeSet.Nonempty) (v : V) :
    (G.uniformEdgeEnd hE v).toReal = (G.degree v : ℝ) / ∑ w, (G.degree w : ℝ) := by
  classical
  let m : ℝ≥0∞ := G.edgeFinset.card
  have hmass : G.uniformEdgeEnd hE v = G.degree v * (m⁻¹ * 2⁻¹) := by
    unfold uniformEdgeEnd
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformFinset_apply, Set.toFinite_toFinset]
    calc
      _ = ∑ e ∈ G.edgeFinset, m⁻¹ * (PMF.uniformFinset e.toFinset
            (Finset.nonempty_iff_ne_empty.mpr e.toFinset_ne_empty) v) := by
        simp only [PMF.uniformFinset_apply, ite_mul, zero_mul, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter, m, edgeFinset]
      _ = ∑ e ∈ G.edgeFinset, (if v ∈ e then m⁻¹ * 2⁻¹ else 0) := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hc := Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet
          (G.mem_edgeFinset.mp he))
        simp [PMF.uniformFinset_apply, hc, mul_ite]
      _ = _ := by
        rw [← Finset.sum_filter, ← G.incidenceFinset_eq_filter, Finset.sum_const,
          G.card_incidenceFinset_eq_degree, nsmul_eq_mul]
  rw [hmass, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [m, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]
  push_cast
  ring

end SimpleGraph
