/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPoint

/-!
# Weissinger's fixed-point theorem

A summable sequence of Lipschitz bounds for the positive iterates tends to zero. This gives a
fixed point by the null-bound fixed-point theorem. To estimate the error after the $n$-th iterate,
sum the distances between successive points of the orbit starting at that iterate.
-/

public section

open Function Filter Topology
open scoped NNReal

namespace Weissinger

open MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPointWanted in
private theorem metric_tail_bound {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (K : X → X) (θ : ℕ → ℝ≥0) (hs : Summable fun i : ℕ ↦ (θ (i + 1) : ℝ))
    (hl : ∀ n ≥ 1, ∀ x y : X, dist (K^[n] x) (K^[n] y) ≤ θ n * dist x y) :
    ∃ p : X, K p = p ∧ (∀ y, K y = y → y = p) ∧ ∀ x : X, ∀ n ≥ 1,
      dist (K^[n] x) p ≤ (∑' j : ℕ, (θ (n + j) : ℝ)) * dist (K x) x := by
  have hs' : Summable (fun i : ℕ ↦ (θ i : ℝ)) := (summable_nat_add_iff 1).mp hs
  obtain ⟨p, hp⟩ := exists_fixedPoint_of_iterate_lipschitz_tendsto_zero X K (fun i ↦ (θ i : ℝ))
    (fun i ↦ (θ i).property) (fun i ↦ hl i i.2) hs'.tendsto_atTop_zero
  have hfix (i : ℕ) : K^[i] p = p := (show IsFixedPt K p from hp).iterate i
  have hlim (x : X) : Tendsto (fun i : ℕ ↦ K^[i] x) atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) _
      (by simpa using hs'.tendsto_atTop_zero.mul_const (dist x p))
    filter_upwards [eventually_ge_atTop 1] with i hi
    simpa only [hfix] using hl i hi x p
  refine ⟨p, hp, ?_, ?_⟩
  · intro y hy
    exact tendsto_nhds_unique (f := fun i : ℕ ↦ K^[i] y)
      (tendsto_const_nhds.congr fun i ↦ ((show IsFixedPt K y from hy).iterate i).symm) (hlim y)
  · intro x n hn
    let v (j : ℕ) := K^[n + j] x
    have hd (j : ℕ) : dist (v j) (v j.succ) ≤ θ (n + j) * dist (K x) x := by
      simpa only [v, Nat.add_succ, iterate_succ_apply, dist_comm (K x) x] using
        hl (n + j) (by omega) x (K x)
    have hsN : Summable (fun j : ℕ ↦ (θ (n + j) : ℝ)) := hs'.comp_injective (add_right_injective n)
    have hv : Tendsto v atTop (𝓝 p) := by
      simpa only [v, Nat.add_comm n, comp_def] using (hlim x).comp (tendsto_add_atTop_nat n)
    have h := dist_le_tsum_of_dist_le_of_tendsto₀ _ hd (hsN.mul_right _) hv
    simpa only [v, Nat.add_zero, tsum_mul_right] using h

/-- **Weissinger's fixed-point theorem.**
Let $C$ be a nonempty closed subset of a real or complex Banach space and $K:C\to C$.
Suppose $\theta_n\ge 0$ for $n\ge 1$, the series $\sum_{n=1}^\infty\theta_n$ converges, and
$\|K^n(x)-K^n(y)\|\le\theta_n\|x-y\|$ for every $n\ge 1$ and all $x,y\in C$, where $K^n$
is the $n$-fold iterate. There is exactly one $p\in C$ with $K(p)=p$. For every $x\in C$
and $n\ge 1$ the error satisfies $\|K^n(x)-p\|\le(\sum_{j=n}^\infty\theta_j)\|K(x)-x\|$.

Source: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, §2.3, Theorem 2.4,
p. 39, https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf, states the closed-subset theorem
and its series-tail estimate. The Banach-space setting matches
that statement; the proof only needs a complete metric space. Jiří Lebl, *Basic Analysis I*, v6.3,
§7.6, Exercise 7.6.11, p. 300, https://www.jirka.org/ra/, poses existence and uniqueness for
strictly positive summable iterate bounds in a complete metric space. -/
theorem exists_unique_fixedPoint_with_tail_bound {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [_space : NormedSpace 𝕜 E] [CompleteSpace E] {C : Set E} (hC : IsClosed C) (hne : C.Nonempty)
    (K : C → C) (θ : ℕ → ℝ≥0) (hs : Summable fun i : ℕ ↦ (θ (i + 1) : ℝ))
    (hl : ∀ n ≥ 1, ∀ x y : C, ‖(K^[n] x : E) - (K^[n] y : E)‖ ≤ θ n * ‖(x : E) - (y : E)‖) :
    ∃ p : C, K p = p ∧ (∀ y, K y = y → y = p) ∧ ∀ x : C, ∀ n ≥ 1,
      ‖(K^[n] x : E) - (p : E)‖ ≤ (∑' j : ℕ, (θ (n + j) : ℝ)) * ‖(K x : E) - (x : E)‖ := by
  let : Nonempty C := hne.to_subtype
  let : CompleteSpace C := hC.isComplete.completeSpace_coe
  simpa only [Subtype.dist_eq, dist_eq_norm] using metric_tail_bound K θ hs
    (fun n hn x y ↦ by simpa only [Subtype.dist_eq, dist_eq_norm] using hl n hn x y)

end Weissinger
