/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Basic

/-!
# Uniform polynomial approximation on unbounded real sets

A nonconstant real polynomial takes unbounded values on an unbounded subset of the line.
Two polynomial approximants at bounded uniform distance on such a set must therefore differ
by a constant. This constrains uniform limits even when the approximants have no assumed
degree bound.
-/

public section

open Set Filter Topology Metric Bornology

namespace Polynomial

private theorem eq_C_of_bounded_on_unbounded {s : Set ℝ} (hs : ¬ IsBounded s) (q : ℝ[X])
    {M : ℝ} (h : ∀ x ∈ s, |q.eval x| ≤ M) : q = C (q.coeff 0) := by
  apply eq_C_of_degree_le_zero
  by_contra! hd
  have hc := (q.isProperMap_eval hd).isCompact_preimage (isCompact_Icc (a := -M) (b := M))
  exact hs (hc.isBounded.subset fun x hx => abs_le.mp (h x hx))

/-- **Uniformly convergent polynomials on an unbounded set eventually differ only by constants.**
Let $p_n$ be real polynomials converging uniformly to $f$ on an unbounded set $S\subseteq\mathbb R$.
There are an index $N$, real constants $c_n$ and a real number $L$ such that $p_n=p_N+c_n$ as
polynomials for every $n\ge N$, $c_n\to L$, and $f(x)=p_N(x)+L$ at every $x\in S$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.2 (posed as an exercise), p. 189, asks about approximation of the exponential on the
real line; the stabilization statement for arbitrary unbounded sets is derived here. -/
theorem eventually_eq_add_C_of_uniform_polynomial_limit {s : Set ℝ} (hs : ¬ IsBounded s)
    {p : ℕ → ℝ[X]} {f : ℝ → ℝ} (hu : TendstoUniformlyOn (fun n => (p n).eval) f atTop s) :
    ∃ (N : ℕ) (c : ℕ → ℝ) (L : ℝ), (∀ n ≥ N, p n = p N + C (c n)) ∧
      Tendsto c atTop (𝓝 L) ∧ ∀ x ∈ s, f x = (p N).eval x + L := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one)
  let c (n : ℕ) := (p n - p N).coeff 0
  have he (n : ℕ) (hn : N ≤ n) : p n = p N + C (c n) := by
    have hb (x : ℝ) (hx : x ∈ s) : |(p n - p N).eval x| ≤ 2 := by
      rw [eval_sub, ← Real.dist_eq]
      apply (dist_triangle _ (f x) _).trans
      have h1 := hN n hn x hx
      have h2 := hN N le_rfl x hx
      rw [dist_comm] at h1
      linarith
    have hq := eq_C_of_bounded_on_unbounded hs (p n - p N) hb
    exact (sub_eq_iff_eq_add.mp hq).trans (add_comm _ _)
  have hlim (x : ℝ) (hx : x ∈ s) : Tendsto c atTop (𝓝 (f x - (p N).eval x)) := by
    apply ((hu.tendsto_at hx).sub_const ((p N).eval x)).congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [he n hn, eval_add, eval_C]
    ring
  have hne : s ≠ ∅ := fun h => hs (h.symm ▸ isBounded_empty)
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hne
  refine ⟨N, c, f x₀ - (p N).eval x₀, he, hlim x₀ hx₀, ?_⟩
  intro x hx
  linarith [tendsto_nhds_unique (hlim x hx) (hlim x₀ hx₀)]

/-- **Uniform polynomial limits on an unbounded set are exactly polynomial restrictions.**
On an unbounded subset $S$ of the real line, a real function $f$ can be approximated uniformly
by a sequence of real polynomials if and only if a single real polynomial agrees with $f$
throughout $S$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.2, p. 189, poses the approximation problem for the exponential on the real line.
The characterization for arbitrary unbounded sets is derived here. -/
theorem uniform_polynomial_limit_iff_eqOn_unbounded {s : Set ℝ} (hs : ¬ IsBounded s) (f : ℝ → ℝ) :
    (∃ p : ℕ → ℝ[X], TendstoUniformlyOn (fun n => (p n).eval) f atTop s) ↔
      ∃ q : ℝ[X], EqOn f q.eval s := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨N, _, L, _, _, h⟩ := eventually_eq_add_C_of_uniform_polynomial_limit hs hp
    exact ⟨p N + C L, fun x hx => by simpa only [eval_add, eval_C] using h x hx⟩
  · rintro ⟨q, hq⟩
    refine ⟨fun _ => q, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    exact Eventually.of_forall fun _ x hx => by simpa only [hq hx, dist_self] using hε

/-- **Real-coefficient polynomials cannot approximate the exponential uniformly on the line.**
No sequence of real polynomials converges uniformly to $x\mapsto e^x$ on $\mathbb R$.

Source: The exponential approximation problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.2, p. 189.
This theorem treats polynomials with real coefficients. -/
theorem not_exists_tendstoUniformly_polynomial_exp :
    ¬ ∃ p : ℕ → ℝ[X], TendstoUniformly (fun n => (p n).eval) Real.exp atTop := by
  rintro ⟨p, hp⟩
  have huniv : ¬ IsBounded (univ : Set ℝ) := fun h => not_bddAbove_univ h.bddAbove
  obtain ⟨q, he⟩ := (uniform_polynomial_limit_iff_eqOn_unbounded huniv Real.exp).mp
    ⟨p, hp.tendstoUniformlyOn⟩
  have hneg : ¬ IsBounded (Iic (0 : ℝ)) := fun h => not_bddBelow_Iic (0 : ℝ) h.bddBelow
  have hC := eq_C_of_bounded_on_unbounded hneg q (M := 1) (fun x hx => by
    have hex : Real.exp x = q.eval x := he (mem_univ x)
    rw [← hex, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_one_iff.mpr hx)
  have h0 : Real.exp 0 = q.eval 0 := he (mem_univ (0 : ℝ))
  have h1 : Real.exp 1 = q.eval 1 := he (mem_univ (1 : ℝ))
  rw [hC, eval_C] at h0 h1
  exact zero_ne_one (Real.exp_injective (h0.trans h1.symm))

private theorem real_part_poly (p : ℂ[X]) :
    ∃ q : ℝ[X], ∀ x : ℝ, q.eval x = (p.eval (x : ℂ)).re := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    exact ⟨r + s, fun x => by simp [hr, hs]⟩
  | monomial n z =>
    exact ⟨monomial n z.re, fun x => by simp [eval_monomial, ← Complex.ofReal_pow, Complex.mul_re]⟩

/-- **Complex polynomials cannot approximate the exponential uniformly on the real line.**
No sequence of polynomials with complex coefficients, evaluated at real $x$, converges uniformly
on all of $\mathbb R$ to $x\mapsto e^x$, viewed as a complex-valued function.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3
(May 15, 2026), §11.7, Exercise 11.7.2, p. 189, poses the problem without specifying a
coefficient field. For the complex polynomial algebra on a real interval, see p. 184. -/
theorem not_exists_tendstoUniformly_complex_polynomial_exp :
    ¬ ∃ p : ℕ → ℂ[X], TendstoUniformly (fun n (x : ℝ) => (p n).eval (x : ℂ))
      (fun x : ℝ => (Real.exp x : ℂ)) atTop := by
  rintro ⟨p, hp⟩
  choose q hq using fun n => real_part_poly (p n)
  apply not_exists_tendstoUniformly_polynomial_exp
  refine ⟨q, ?_⟩
  have h := Complex.reCLM.uniformContinuous.comp_tendstoUniformly hp
  change TendstoUniformly (fun n (x : ℝ) => ((p n).eval (x : ℂ)).re) Real.exp atTop at h
  simpa only [← hq] using h

end Polynomial
