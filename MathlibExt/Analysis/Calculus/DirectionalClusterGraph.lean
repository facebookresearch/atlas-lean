/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Directional derivatives and the closure of a rational graph

Line restrictions through the origin are quadratic, but cubic arcs approaching the same point
realize every finite limiting height. Elsewhere on the vertical axis the graph itself is closed
in each finite-height fiber despite discontinuity of the function.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace DirectionalClusterGraph

/-- **A planar rational function extended by zero on the vertical axis.**
Set $F(x,y)=y(x^2+y^2)/x$ for $x\ne0$ and set $F(0,y)=0$ for every real $y$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.16, p. 45, specifies this function. -/
@[expose]
noncomputable def quotient (p : ℝ × ℝ) : ℝ := p.2 * (p.1 ^ 2 + p.2 ^ 2) / p.1

/-- **Exact quadratic line restrictions and zero directional derivatives.**
For the axis-extended function $F(x,y)=y(x^2+y^2)/x$, every vector $v$ satisfies
$F(tv)=t^2 F(v)$ for all real $t$. The directional derivative at zero exists and is zero
in every direction, including the zero vector.

Source: directional differentiability along each unit vector is posed as an exercise in
Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise 8.3.16,
p. 45. The explicit quadratic restriction for arbitrary vectors is derived here. -/
theorem line_restriction (v : ℝ × ℝ) : (∀ t : ℝ, quotient (t • v) = t ^ 2 * quotient v) ∧
    HasLineDerivAt ℝ quotient 0 0 v := by
  have he (t : ℝ) : quotient (t • v) = t ^ 2 * quotient v := by
    change (t * v.2) * ((t * v.1) ^ 2 + (t * v.2) ^ 2) / (t * v.1) = _
    by_cases ht : t = 0
    · simp [ht]
    by_cases hx : v.1 = 0
    · simp [quotient, hx]
    unfold quotient; field_simp
  refine ⟨he, ?_⟩
  change HasDerivAt (fun t : ℝ => quotient (0 + t • v)) 0 0
  simp only [zero_add, he]
  simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (quotient v)

private theorem cubic_arc (z : ℝ) :
    Tendsto (fun t : ℝ => (t ^ 3 / z, t)) (𝓝[>] 0) (𝓝 (0, 0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [zero_pow (by decide : 3 ≠ 0), zero_div] using ((ht.pow 3).div_const z).prodMk_nhds ht

private theorem cubic_limit {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun t : ℝ => quotient (t ^ 3 / z, t)) (𝓝[>] 0) (𝓝 z) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ => t ^ 4 / z + z) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((ht.pow 4).div_const z).add_const z
  apply h.congr'; filter_upwards [self_mem_nhdsWithin] with t ht'
  change t ^ 4 / z + z = t * ((t ^ 3 / z) ^ 2 + t ^ 2) / (t ^ 3 / z)
  have htn : t ≠ 0 := (show 0 < t from ht').ne'
  field_simp

/-- **The graph closure adds exactly the vertical fiber above the origin.**
For the function $F(x,y)=y(x^2+y^2)/x$ off $x=0$, extended by zero on that axis, the closure
of its graph in $\mathbb R^2\times\mathbb R$ is the union of its graph and
$\{((0,0),z):z\in\mathbb R\}$. Thus other points on the axis acquire no additional finite
heights in the closure.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.16, p. 45, poses the directional derivative and discontinuity questions. The graph closure
and realization of nonzero finite limits along cubic arcs are derived here. -/
theorem closure_graph : closure (univ.graphOn quotient) =
    univ.graphOn quotient ∪ {p : (ℝ × ℝ) × ℝ | p.1 = 0} := by
  let A := {p : (ℝ × ℝ) × ℝ | p.1.1 * p.2 = p.1.2 * (p.1.1 ^ 2 + p.1.2 ^ 2)}
  let B := {p : (ℝ × ℝ) × ℝ | p.1.1 = 0 ∧ p.2 = 0}
  have hA : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
  have hB : IsClosed B := (isClosed_eq (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ =>
    p.1.1)) continuous_const).inter (isClosed_eq continuous_snd continuous_const)
  have hs : univ.graphOn quotient ⊆ A ∪ B := by
    rintro _ ⟨⟨x, y⟩, -, rfl⟩; by_cases hx : x = 0
    · exact Or.inr ⟨hx, by simp [quotient, hx]⟩
    · left; change x * (y * (x ^ 2 + y ^ 2) / x) = y * (x ^ 2 + y ^ 2); field_simp
  refine Subset.antisymm ((closure_minimal hs (hA.union hB)).trans ?_)
    (union_subset subset_closure ?_)
  · rintro ⟨⟨x, y⟩, z⟩ (h | h)
    · change x * z = y * (x ^ 2 + y ^ 2) at h
      by_cases hx : x = 0
      · subst x; right; have hy : y = 0 := by simpa [pow_two] using h.symm
        exact Prod.ext rfl hy
      · left; apply mem_graphOn.mpr; refine ⟨mem_univ _, Eq.symm ?_⟩
        change z = y * (x ^ 2 + y ^ 2) / x
        exact (eq_div_iff hx).mpr (by linarith only [h])
    · obtain ⟨(hx : x = 0), (hz : z = 0)⟩ := h; left
      exact mem_graphOn.mpr ⟨mem_univ _, by simp [quotient, hx, hz]⟩
  · rintro ⟨p, z⟩ (rfl : p = 0)
    by_cases hz : z = 0
    · exact subset_closure (mem_graphOn.mpr ⟨mem_univ _, by simp [quotient, hz]⟩)
    exact mem_closure_of_tendsto ((cubic_arc z).prodMk_nhds (cubic_limit hz))
      (Eventually.of_forall fun t => mem_graphOn.mpr ⟨mem_univ _, rfl⟩)

/-- **Continuity and smoothness hold precisely off the vertical axis.**
The function $F(x,y)=y(x^2+y^2)/x$, extended by zero when $x=0$, is continuous at $(x,y)$
exactly when $x\ne0$. This also exactly characterizes smoothness at that point.

Source: discontinuity at the origin and everywhere else on the vertical axis is posed as an
exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3,
Exercise 8.3.16, p. 45. The smoothness characterization is derived here. -/
theorem regularity (p : ℝ × ℝ) : (ContinuousAt quotient p ↔ p.1 ≠ 0) ∧
    (ContDiffAt ℝ ∞ quotient p ↔ p.1 ≠ 0) := by
  have hs {q : ℝ × ℝ} (hq : q.1 ≠ 0) : ContDiffAt ℝ ∞ quotient q := by
    unfold quotient; fun_prop (disch := exact hq)
  suffices H : ContinuousAt quotient p → p.1 ≠ 0 from
    ⟨⟨H, fun h => (hs h).continuousAt⟩, ⟨fun h => H h.continuousAt, fun h => hs h⟩⟩
  obtain ⟨x, y⟩ := p; intro hc (hx : x = 0); subst x
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  by_cases hy : y = 0
  · subst y
    have H := tendsto_nhds_unique (hc.tendsto.comp (cubic_arc 1)) (cubic_limit one_ne_zero)
    norm_num [quotient] at H
  · have hlim := hc.tendsto.comp (ht.prodMk_nhds (tendsto_const_nhds (x := y)))
    have hzero := ht.mul hlim
    have hpoly := (tendsto_const_nhds (x := y)).mul
      ((ht.pow 2).add (tendsto_const_nhds (x := y ^ 2)))
    have he : (fun t : ℝ => t * quotient (t, y)) =ᶠ[𝓝[>] 0] fun t => y * (t ^ 2 + y ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with t hh
      change t * (y * (t ^ 2 + y ^ 2) / t) = _; field_simp [(show 0 < t from hh).ne']
    have H := tendsto_nhds_unique (hzero.congr' he) hpoly
    simp [hy] at H

end DirectionalClusterGraph
