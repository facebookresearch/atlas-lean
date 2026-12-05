/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Sampling.VertexSamplingEdges
import Mathlib.Tactic.NormNum

/-! # Finite tests for subset totals and the undirected edge variance -/

open Finset ProbabilityTheory MathlibExt.Probability.Sampling.VertexSampling

namespace MathlibExtTest.VertexSampling

private def three : Finset ℕ := {0, 1, 2}

private def weight (D : Finset ℕ) : ℤ :=
  if D = {0, 1} then 2 else if D = {0, 2} then -1 else 5

private theorem count_cast (S : Finset ℕ) :
    count 2 (fun D => (weight D : ℝ)) S = ((∑ D ∈ S.powersetCard 2, weight D : ℤ) : ℝ) :=
  (map_sum (Int.castRingHom ℝ) weight (S.powersetCard 2)).symm

-- The three pair weights are 2, -1, 5. The relative-bias formula must not use
-- a constant-weight assumption: the estimates for the size-two samples even differ in sign.
private theorem total : count 2 (fun D => (weight D : ℝ)) three = 6 := by
  norm_num [count_cast, show (∑ D ∈ three.powersetCard 2, weight D) = 6 by decide]

example : estimate 3 2 (fun D => (weight D : ℝ)) {0, 2} = -3 := by
  have h : count 2 (fun D => (weight D : ℝ)) {0, 2} = -1 := by
    norm_num [count_cast, show (∑ D ∈ ({0, 2} : Finset ℕ).powersetCard 2, weight D) = -1 by decide]
  rw [estimate, h, show ({0, 2} : Finset ℕ).card = 2 by decide]
  norm_num [scale, Nat.choose]

example : estimate 3 2 (fun D => (weight D : ℝ)) {1} = 0 := by
  simp [estimate, scale]

example : expectation three (1 / 2) (estimate three.card 2 (fun D => (weight D : ℝ))) = 3 := by
  rw [expectation_estimate, total, show three.card = 3 by decide, binomTail,
    show Icc 2 3 = ({2, 3} : Finset ℕ) by decide, sum_insert (by decide), sum_singleton]
  norm_num [Nat.choose]

-- Zero requested vertices gives one empty subset even in the empty population.
example : expectation (∅ : Finset ℕ) 0 (estimate 0 0 (fun _ => 7)) = 7 := by
  simpa [count, binomTail_zero] using
    expectation_estimate (∅ : Finset ℕ) 0 0 (fun _ => 7)

private def four : Finset ℕ := {0, 1, 2, 3}
private def path : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {2, 3}}

-- Four ordered wedges and two ordered disjoint pairs; the middle edge shares a vertex
-- with both outer edges. The three second-moment coefficients are 45/16, 5/16 and 1/16.
example : orderedWedges path = 4 := by decide

example :
    let X := estimate four.card 2 (edgeWeight path)
    expectation four (1 / 2) (fun S => X S ^ 2) - (expectation four (1 / 2) X) ^ 2 =
      1423 / 256 := by
  dsimp only
  have h : path ⊆ four.powersetCard 2 := by decide
  rw [edge_variance h, show four.card = 4 by decide, show path.card = 3 by decide,
    show orderedWedges path = 4 by decide, binomTail,
    show Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide,
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [edgeKernel, scale, extensions, sum_range_succ, Nat.choose]

-- There is no relative edge count on the null graph, but its absolute variance is zero,
-- even on fewer than two vertices.
example (U : Finset ℕ) (p : ℝ) :
    let X := estimate U.card 2 (edgeWeight (∅ : Finset (Finset ℕ)))
    expectation U p (fun S => X S ^ 2) - (expectation U p X) ^ 2 = 0 := by
  simpa [orderedWedges] using edge_variance (U := U) (E := ∅) (empty_subset _) p

end MathlibExtTest.VertexSampling
