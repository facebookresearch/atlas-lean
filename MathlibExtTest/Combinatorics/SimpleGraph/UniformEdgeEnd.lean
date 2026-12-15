/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.UniformEdgeEnd
import Mathlib.Combinatorics.SimpleGraph.Star

open Finset SimpleGraph
open scoped ENNReal

-- The center of the four-vertex star is selected half the time, not one quarter;
-- each of its three leaves is selected one sixth of the time.
private lemma star_has_edge : (starGraph (0 : Fin 4)).edgeSet.Nonempty :=
  ⟨s(0, 1), starGraph_center_adj (by decide)⟩

example : ((starGraph (0 : Fin 4)).uniformEdgeEnd star_has_edge 0).toReal = 1 / 2 ∧
    ∀ w : Fin 4, w ≠ 0 → ((starGraph 0).uniformEdgeEnd star_has_edge w).toReal = 1 / 6 := by
  let G := starGraph (0 : Fin 4)
  have hd : (∑ v, (G.degree v : ℝ)) = 6 := by
    simp [G, Fin.sum_univ_four, degree_starGraph_center, degree_starGraph_of_ne_center]
    norm_num
  constructor
  · rw [uniformEdgeEnd_probability, hd, degree_starGraph_center]
    norm_num
  · intro w hw
    rw [uniformEdgeEnd_probability, hd, degree_starGraph_of_ne_center hw]
    norm_num

-- An isolated vertex has zero mass, even though it is in the vertex set being sampled into.
open Classical in
example {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hE : G.edgeSet.Nonempty) (v : V) (hv : G.degree v = 0) :
    (G.uniformEdgeEnd hE v).toReal = 0 := by
  rw [uniformEdgeEnd_probability, hv, Nat.cast_zero, zero_div]

-- Sampling a uniform dart and taking its first vertex gives the same law as the explicitly
-- two-stage sampler. This agreement uses the full dart fiber, not a uniform choice of vertex.
open Classical in
example {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Nonempty G.Dart] (hE : G.edgeSet.Nonempty) :
    (PMF.uniformFintype G.Dart).map (·.fst) = G.uniformEdgeEnd hE := by
  classical
  ext v
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [uniformEdgeEnd_probability, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, eq_comm (a := v), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, G.dart_fst_fiber_card_eq_degree, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, G.dart_card_eq_sum_degrees, div_eq_mul_inv]
  norm_cast
