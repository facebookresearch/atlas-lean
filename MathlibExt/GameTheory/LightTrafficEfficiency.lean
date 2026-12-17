/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

/-! # Efficiency at low demand for common-power road delays -/

public section

namespace MathlibExt.GameTheory.SelfishRouting.RoutingInstance

open Finset Filter Topology Set

variable {E I P : Type*}

private theorem power_tangent {x y d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d) :
    (d + 1) * x ^ d * (y - x) ≤ y ^ d * y - x ^ d * x := by
  have cv := convexOn_rpow (show 1 ≤ d + 1 by linarith)
  have der : HasDerivAt (fun z : ℝ => z ^ (d + 1)) ((d + 1) * x ^ d) x := by
    simpa using Real.hasDerivAt_rpow_const (x := x) (p := d + 1) (Or.inr (by linarith))
  have rwP (v : ℝ) (hv : 0 ≤ v) : v ^ (d + 1) = v ^ d * v := by
    rw [Real.rpow_add_of_nonneg hv hd.le zero_le_one, Real.rpow_one]
  rcases lt_trichotomy x y with h | rfl | h
  · have t := cv.le_slope_of_hasDerivAt hx hy h der
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h), rwP y hy, rwP x hx] at t
    exact t
  · simp
  · have t := cv.slope_le_of_hasDerivAt hy hx h der
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h), rwP x hx, rwP y hy] at t
    linarith

private theorem radius [Finite P] (A B : P → ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ ε > (0 : ℝ), ∀ M, 0 ≤ M → M < ε → ∀ p q, A p < A q →
      A p + (d + 1) * B p * M ^ d < A q := by
  have all : ∀ᶠ M in 𝓝 (0 : ℝ), ∀ p q, A p < A q → A p + (d + 1) * B p * M ^ d < A q := by
    apply eventually_all.mpr; intro p; apply eventually_all.mpr; intro q
    by_cases pq : A p < A q
    · have c : Continuous fun M : ℝ => A p + (d + 1) * B p * M ^ d :=
        continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hd.le))
      have e := c.continuousAt.eventually_lt (continuousAt_const (y := A q))
        (x₀ := (0 : ℝ)) (by simpa [Real.zero_rpow hd.ne'] using pq)
      exact e.mono fun M h _ => h
    · exact .of_forall fun _ h => (pq h).elim
  obtain ⟨ε, pos, near⟩ := Metric.eventually_nhds_iff.mp all
  exact ⟨ε, pos, fun M h le => near (by simpa [Real.dist_eq, abs_of_nonneg h] using le)⟩

/-- **Light traffic makes every equilibrium efficient for delays of a common degree.**
Consider a nonatomic routing network with finite sets of edges, commodities and available paths.
Each path serves one commodity and uses a finite set of edges. At nonnegative real load $x$, edge
$e$ has delay $a_e+b_ex^d$, with nonnegative real coefficients and the same real exponent $d>0$
for all edges. There is a positive demand threshold independent of the division of demand among
commodities. Below it, a feasible Wardrop flow (nonnegative path amounts meeting each demand,
with every used path minimizing delay for its commodity) minimizes total travel time among all
feasible flows. Total demand is the sum over commodities; total time is the sum of edge load
times edge delay. This cost comparison includes zero costs without taking a ratio.

Source: R. Colini-Baldeschi, R. Cominetti, P. Mertikopoulos and M. Scarsini,
[*When is selfish routing bad?*](https://arxiv.org/pdf/1703.00927v2), arXiv:1703.00927v2,
10 April 2018, §3, (3.1) and Proposition 3.1, pp. 7–8, with proof in Appendix A: for positive
coefficients and a common exponent, the low-demand price of anarchy is one. The
uniform-in-demand-vector threshold and comparison without dividing by cost, allowing nonnegative
coefficients and zero costs, are proved here. -/
theorem exists_light_traffic_efficiency [Fintype E] [Fintype I] [Fintype P]
    [DecidableEq E] [DecidableEq I] (N : RoutingInstance E I P) (a b : E → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e) {d : ℝ} (hd : 0 < d)
    (hl : ∀ e x, 0 ≤ x → N.latency e x = a e + b e * x ^ d) :
    ∃ ε > (0 : ℝ), ∀ (r : I → ℝ) (f : P → ℝ), (∑ i, r i) < ε → N.IsFeasible r f →
      N.IsWardrop f → ∀ g, N.IsFeasible r g → N.cost f ∈ Set.Icc 0 (N.cost g) := by
  classical
  let A (p : P) := ∑ e ∈ N.edges p, a e
  let B (p : P) := ∑ e ∈ N.edges p, b e
  obtain ⟨ε, pos, gap⟩ := radius A B hd
  refine ⟨ε, pos, ?_⟩
  intro r f small hf wf g hg
  let M := ∑ i, r i
  have tot : ∑ p, f p = M := by
    rw [← sum_fiberwise univ N.commodity f]; simp_rw [hf.2]; rfl
  have mpos : 0 ≤ M := tot ▸ sum_nonneg (fun i _ => hf.1 i)
  have load (e : E) : N.edgeFlow f e ≤ M := by
    rw [← tot]; exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun i _ _ => hf.1 i
  let L : RoutingInstance E I P := {N with latency := fun e x => a e + (d + 1) * b e * x ^ d}
  let D (p : P) := ∑ e ∈ N.edges p, b e * (N.edgeFlow f e) ^ d
  have dn (p) : 0 ≤ D p := sum_nonneg fun e _ =>
    mul_nonneg (hb e) (Real.rpow_nonneg (N.edgeFlow_nonneg hf.1 e) _)
  have du (p) : D p ≤ B p * M ^ d := by
    dsimp only [D, B]; rw [sum_mul]; apply sum_le_sum; intro e _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (N.edgeFlow_nonneg hf.1 e) (load e) hd.le)
      (hb e)
  have original (p) : N.pathLatency f p = A p + D p := by
    unfold pathLatency; dsimp only [A, D]; rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => hl e _ (N.edgeFlow_nonneg hf.1 e)
  have marginal (p) : L.pathLatency f p = A p + (d + 1) * D p := by
    change (∑ e ∈ N.edges p, (a e + (d + 1) * b e * (N.edgeFlow f e) ^ d)) = _
    dsimp only [A, D]; rw [sum_add_distrib, mul_sum]; simp only [mul_assoc]
  have sep p q (h : A p < A q) : A p + (d + 1) * D p < A q := by
    have bnd := gap M mpos small p q h
    have hmul := mul_le_mul_of_nonneg_left (du p) (show 0 ≤ d + 1 by linarith)
    linarith only [bnd, hmul, mul_assoc (d + 1) (B p) (M ^ d)]
  have wm : L.IsWardrop f := by
    intro p q eq hp; rw [marginal, marginal]
    have h := wf p q eq hp; rw [original, original] at h
    rcases lt_trichotomy (A p) (A q) with lt | eq | lt
    · linarith [sep p q lt, mul_nonneg (show 0 ≤ d + 1 by linarith) (dn q)]
    · rw [eq] at h ⊢; exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith : D p ≤ D q)
        (show 0 ≤ d + 1 by linarith)) _
    · have t := sep q p lt; nlinarith [dn p, mul_nonneg hd.le (dn q)]
  have margVI := wm.cost_le_sum_latency_mul_edgeFlow (show L.IsFeasible r f from hf)
    (show L.IsFeasible r g from hg)
  change (∑ e, (a e + (d + 1) * b e * (N.edgeFlow f e) ^ d) * N.edgeFlow f e) ≤
    ∑ e, (a e + (d + 1) * b e * (N.edgeFlow f e) ^ d) * N.edgeFlow g e at margVI
  rw [← sub_nonneg, ← sum_sub_distrib] at margVI
  refine ⟨sum_nonneg (fun e _ => ?_), ?_⟩
  · have x := N.edgeFlow_nonneg hf.1 e
    apply mul_nonneg _ x; rw [hl e _ x]
    exact add_nonneg (ha e) (mul_nonneg (hb e) (Real.rpow_nonneg x d))
  rw [← sub_nonneg, cost, cost, ← sum_sub_distrib]; apply margVI.trans
  apply sum_le_sum; intro e _
  have x := N.edgeFlow_nonneg hf.1 e; have y := N.edgeFlow_nonneg hg.1 e
  rw [hl e _ x, hl e _ y]
  have tan := mul_le_mul_of_nonneg_left (power_tangent x y hd) (hb e)
  linarith only [tan]

end MathlibExt.GameTheory.SelfishRouting.RoutingInstance
