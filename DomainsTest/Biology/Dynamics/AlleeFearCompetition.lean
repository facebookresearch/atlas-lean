/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.AlleeFearCompetition

/-! Tests for `Domains.Biology.Dynamics.AlleeFearCompetition`, through
`dynamics_equilibria_bifurcations`.

* The source's parameters `a = 1/10`, `b = 3/10`, `p = 1/5`, `q = 3/5`, `c = 3/10` (its Fig. 3(a)):
  `Δ > 0` and `2 A₁ + A₂ > 0`, so there are exactly two interior equilibria.
* For the same `a`, `c`, `p`, the critical fear coefficient is `q⋆ = 3129/2632` (the source's
  `q = 1.188829787` of Fig. 3(f)); at `q = 2 > q⋆` there is no interior equilibrium.
* `c = 1`, `a = 9/10`, `p = 1/5` (so `a + p ≥ 1`): no interior equilibrium, for every `b, q > 0`.
* `c = 13/10 > 1`: the equilibrium `(1, 0)` is a stable node; `c = 3/10 < 1`: a saddle.
* Positivity and the bound `x ≤ max (x 0) 1` for a forward solution with positive data, and the
  collapse to `(0, 1)` below the Allee threshold.
* The hypothesis `(x 0, y 0) ≠ (p, 0)` of the collapse is needed: the constant solution at the
  equilibrium `(p, 0)` is a forward solution whose first coordinate does not tend to `0`.
* For `a + p < 1` and `c` slightly above `1`, the branch through `(1, 0)` lies below the `x`-axis.
-/

open Set Filter Topology
open Domains.Biology.Dynamics.AlleeFearCompetition MathlibExt.Biology.Dynamics.PlanarStability

namespace DomainsTest.Biology.Dynamics.AlleeFearCompetition

/-- Two interior equilibria at the source's parameters of Fig. 3(a). -/
example : (interiorEquilibria (1 / 10) (3 / 10) (3 / 10) (1 / 5) (3 / 5)).ncard = 2 := by
  obtain ⟨-, -, h3, -⟩ := dynamics_equilibria_bifurcations (a := 1 / 10) (b := 3 / 10)
    (p := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hlt, hset⟩ := (h3 (3 / 10) (3 / 5) (by norm_num) (by norm_num)).1
    (by norm_num [disc, discrim, quadA, quadB, quadC]) (by norm_num [quadA, quadB]) (by norm_num)
  rw [hset, ncard_pair]
  intro h
  exact hlt.ne (Prod.mk.inj h).1

/-- The critical fear coefficient for `a = 1/10`, `c = 3/10`, `p = 1/5`. -/
example : qStar (1 / 10) (3 / 10) (1 / 5) = 3129 / 2632 := by norm_num [qStar]

/-- Past `q⋆` there is no interior equilibrium. -/
example : interiorEquilibria (1 / 10) (3 / 10) (3 / 10) (1 / 5) 2 = ∅ := by
  obtain ⟨-, -, -, -, -, -, h6⟩ := dynamics_equilibria_bifurcations (a := 1 / 10) (b := 3 / 10)
    (p := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (h6 (3 / 10) (by norm_num) (by norm_num)).2.2.2.2.1 2 (by norm_num) (by norm_num [qStar])

/-- At `c = 1` with `a + p ≥ 1` there is no interior equilibrium. -/
example (b q : ℝ) (hb : 0 < b) (hq : 0 < q) : interiorEquilibria (9 / 10) b 1 (1 / 5) q = ∅ := by
  obtain ⟨-, -, -, h3c, -⟩ := dynamics_equilibria_bifurcations (a := 9 / 10) (b := b)
    (p := 1 / 5) (by norm_num) hb (by norm_num) (by norm_num)
  exact (h3c q hq).2.2.2 (by norm_num)

/-- `(1, 0)` is a stable node for `c = 13/10 > 1`. -/
example (b q : ℝ) (hb : 0 < b) (hq : 0 < q) :
    linearType (jacobian (1 / 10) b (13 / 10) (1 / 5) q 1 0).trace
      (jacobian (1 / 10) b (13 / 10) (1 / 5) q 1 0).det = .stableNode := by
  obtain ⟨-, -, -, -, h4, -⟩ := dynamics_equilibria_bifurcations (a := 1 / 10) (b := b)
    (p := 1 / 5) (by norm_num) hb (by norm_num) (by norm_num)
  exact (h4 (13 / 10) q (by norm_num) hq).2.2.1 (by norm_num)

/-- `(1, 0)` is a saddle for `c = 3/10 < 1`. -/
example (b q : ℝ) (hb : 0 < b) (hq : 0 < q) :
    linearType (jacobian (1 / 10) b (3 / 10) (1 / 5) q 1 0).trace
      (jacobian (1 / 10) b (3 / 10) (1 / 5) q 1 0).det = .saddle := by
  obtain ⟨-, -, -, -, h4, -⟩ := dynamics_equilibria_bifurcations (a := 1 / 10) (b := b)
    (p := 1 / 5) (by norm_num) hb (by norm_num) (by norm_num)
  exact (h4 (3 / 10) q (by norm_num) hq).2.2.2.1 (by norm_num)

/-- Positivity and the bound on `x` for a forward solution with positive initial data. -/
example (x y : ℝ → ℝ) (h : IsForwardSolution 1 1 1 (1 / 2) 1 x y) (hx : 0 < x 0) (hy : 0 < y 0)
    (t : ℝ) (ht : 0 ≤ t) : 0 < x t ∧ 0 < y t ∧ x t ≤ max (x 0) 1 := by
  obtain ⟨h1, -⟩ := dynamics_equilibria_bifurcations (a := 1) (b := 1) (p := 1 / 2) one_pos
    one_pos (by norm_num) (by norm_num)
  obtain ⟨hx', hy', hxle, -⟩ := ((h1 1 1 one_pos one_pos x y h).1 hx hy).1 t ht
  exact ⟨hx', hy', hxle⟩

/-- Below the Allee threshold, with `y 0 > 0`, the solution tends to `(0, 1)`. -/
example (x y : ℝ → ℝ) (h : IsForwardSolution 1 1 1 (1 / 2) 1 x y) (hx : 0 < x 0)
    (hxp : x 0 ≤ 1 / 2) (hy : 0 < y 0) : Tendsto (fun t => (x t, y t)) atTop (𝓝 (0, 1)) := by
  obtain ⟨h1, -⟩ := dynamics_equilibria_bifurcations (a := 1) (b := 1) (p := 1 / 2) one_pos
    one_pos (by norm_num) (by norm_num)
  exact ((h1 1 1 one_pos one_pos x y h).2 hx hxp hy.le
    (fun h' => hy.ne' (Prod.mk.inj h').2)).2.1 hy

/-- The collapse needs `(x 0, y 0) ≠ (p, 0)`: the constant solution at `(p, 0)`, here
`p = 1/5`, is a forward solution and its first coordinate does not tend to `0`. -/
example (a b c q : ℝ) : IsForwardSolution a b c (1 / 5) q (fun _ => 1 / 5) (fun _ => 0) ∧
    ¬ Tendsto (fun _ : ℝ => (1 / 5 : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun t _ => ⟨?_, ?_⟩, fun h => ?_⟩
  · have h0 : xDot a (1 / 5) q (1 / 5) 0 = 0 := by unfold xDot; ring
    change HasDerivWithinAt (fun _ => (1 / 5 : ℝ)) (xDot a (1 / 5) q (1 / 5) 0) (Ici 0) t
    rw [h0]
    exact hasDerivWithinAt_const t _ _
  · have h0 : yDot b c (1 / 5) 0 = 0 := by unfold yDot; ring
    change HasDerivWithinAt (fun _ => (0 : ℝ)) (yDot b c (1 / 5) 0) (Ici 0) t
    rw [h0]
    exact hasDerivWithinAt_const t _ _
  · have := tendsto_nhds_unique h tendsto_const_nhds
    norm_num at this

/-- For `a + p < 1` and `c` slightly above `1`, the equilibrium branch through `(1, 0)` has a
negative second coordinate. -/
example (b : ℝ) (hb : 0 < b) : ∃ δ > (0 : ℝ), ∃ E : ℝ → ℝ × ℝ, E 1 = (1, 0) ∧
    ∀ c, 1 < c → c < 1 + δ → (E c).2 < 0 := by
  obtain ⟨-, -, -, -, -, h5, -⟩ := dynamics_equilibria_bifurcations (a := 1 / 10) (b := b)
    (p := 1 / 5) (by norm_num) hb (by norm_num) (by norm_num)
  obtain ⟨δ, hδ, r, -, E, hE1, -, hE⟩ := h5 (3 / 5) (by norm_num) (by norm_num)
  refine ⟨δ, hδ, E, hE1, fun c hc1 hc2 => ?_⟩
  have hc : |c - 1| < δ := by rw [abs_lt]; constructor <;> linarith
  exact (hE c hc).2.2.2.1.2 (mul_neg_of_neg_of_pos (by linarith) (by norm_num))

end DomainsTest.Biology.Dynamics.AlleeFearCompetition
