/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CoralCalcification
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Tests for local well-posedness of the discretized coral-calcification model

The local well-posedness theorem is instantiated on two balls (`p = 2`, `m = 1`)
with unit rates (`α = d = η = σ = 1`, `β = -1`), initial time `t₀ = 0` and nonzero
non-constant initial data. The tests check off-diagonal positivity of the diffusion
matrix both for arbitrary distinct balls and for a concrete pair, the zero row sums,
the existence of a local solution with the prescribed initial data, and two
corollaries of the uniqueness clause: agreement of the calcium-carbonate component
over the whole existence interval, and pointwise agreement of the carbonate component
at every time in the interval.

Sources: Angela Fuquen-Tibatá, Yuriria Cortés-Poza, J. Rogelio Pérez-Buendía,
"A p-adic reaction-diffusion model of branching coral growth and calcification
dynamics", Journal of Mathematical Biology 92 (2026), 27,
https://doi.org/10.1007/s00285-025-02340-8; arXiv:2512.00755, Section 2
(Vladimirov operator), Section 3 (biochemical `p`-adic model and
nondimensionalization), Section 4 (discretization), appendix proposition on local
well-posedness, https://doi.org/10.48550/arXiv.2512.00755.
-/

@[expose] public section

namespace DomainsTest.Biology.CoralCalcification

open Matrix WantedExt.Biology.CoralCalcificationWanted

private theorem coral : (∀ i j : Fin (2 ^ 1), i ≠ j → 0 < diffMatrix 2 1 1 i j) ∧
    (∀ i : Fin (2 ^ 1), ∑ j, diffMatrix 2 1 1 i j = 0) ∧
    ∃ δ > 0, ∃ z : Traj 2 1,
      (IsSolution 2 1 1 1 1 (-1) 1 z.1 z.2.1 z.2.2 (Set.Ioo (0 - δ) (0 + δ)) ∧
        z.1 0 = ![1, 2] ∧ z.2.1 0 = ![1, 3] ∧ z.2.2 0 = ![2, 1]) ∧
      ∀ z' : Traj 2 1,
        IsSolution 2 1 1 1 1 (-1) 1 z'.1 z'.2.1 z'.2.2 (Set.Ioo (0 - δ) (0 + δ)) →
        z'.1 0 = ![1, 2] → z'.2.1 0 = ![1, 3] → z'.2.2 0 = ![2, 1] →
        Set.EqOn z'.1 z.1 (Set.Ioo (0 - δ) (0 + δ)) ∧
        Set.EqOn z'.2.1 z.2.1 (Set.Ioo (0 - δ) (0 + δ)) ∧
        Set.EqOn z'.2.2 z.2.2 (Set.Ioo (0 - δ) (0 + δ)) :=
  existsUnique_solution 2 1 1 1 1 (-1) 1 Nat.prime_two
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
    ![1, 2] ![1, 3] ![2, 1]

example (i j : Fin (2 ^ 1)) (hij : i ≠ j) : 0 < diffMatrix 2 1 1 i j :=
  coral.1 i j hij

example : 0 < diffMatrix 2 1 (1 : ℝ) ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ :=
  coral.1 _ _ (by decide)

example (i : Fin (2 ^ 1)) : ∑ j, diffMatrix 2 1 1 i j = 0 :=
  coral.2.1 i

example : ∃ δ > 0, ∃ z : Traj 2 1,
    IsSolution 2 1 1 1 1 (-1) 1 z.1 z.2.1 z.2.2 (Set.Ioo (0 - δ) (0 + δ)) ∧
    z.1 0 = ![1, 2] ∧ z.2.1 0 = ![1, 3] ∧ z.2.2 0 = ![2, 1] := by
  obtain ⟨δ, hδ, z, hsol, -⟩ := coral.2.2
  exact ⟨δ, hδ, z, hsol⟩

example : ∃ δ > 0, ∃ z : Traj 2 1, ∀ z' : Traj 2 1,
    IsSolution 2 1 1 1 1 (-1) 1 z'.1 z'.2.1 z'.2.2 (Set.Ioo (0 - δ) (0 + δ)) →
    z'.1 0 = ![1, 2] → z'.2.1 0 = ![1, 3] → z'.2.2 0 = ![2, 1] →
    Set.EqOn z'.2.2 z.2.2 (Set.Ioo (0 - δ) (0 + δ)) := by
  obtain ⟨δ, hδ, z, -, huniq⟩ := coral.2.2
  exact ⟨δ, hδ, z, fun z' h' e1 e2 e3 => (huniq z' h' e1 e2 e3).2.2⟩

example : ∃ δ > 0, ∃ z : Traj 2 1, ∀ z' : Traj 2 1,
    IsSolution 2 1 1 1 1 (-1) 1 z'.1 z'.2.1 z'.2.2 (Set.Ioo (0 - δ) (0 + δ)) →
    z'.1 0 = ![1, 2] → z'.2.1 0 = ![1, 3] → z'.2.2 0 = ![2, 1] →
    ∀ t ∈ Set.Ioo (0 - δ) (0 + δ), ∀ i, z'.1 t i = z.1 t i := by
  obtain ⟨δ, hδ, z, -, huniq⟩ := coral.2.2
  exact ⟨δ, hδ, z, fun z' h' e1 e2 e3 t ht i =>
    congrFun ((huniq z' h' e1 e2 e3).1 ht) i⟩

end DomainsTest.Biology.CoralCalcification
