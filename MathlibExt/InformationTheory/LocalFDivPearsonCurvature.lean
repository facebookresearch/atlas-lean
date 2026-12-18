/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
public import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Filter Finset
open scoped Topology
open MathlibExt.InformationTheory.FDivergence (fDiv)

/-- **Quadratic curvature of a mixture f-divergence.**
Let $p,q$ be laws on a finite alphabet, with $q$ positive everywhere. Mix them as
$r_t=q+t(p-q)$. A generator $f$ with $f(1)=0$ is differentiable near one with derivative $g$,
and $g$ has derivative $c$ at one. Then for every $t\in[0,1]$, $r_t$ is a law: its entries
are nonnegative and sum to one. The limit of $D_f(r_t\Vert q)/t^2$ as $t$ decreases to
zero is $(c/2)\sum_x(p_x-q_x)^2/q_x$. Here $D_f(r\Vert q)=\sum_x q_x f(r_x/q_x)$.
For convex $f$ this is the local divergence law; the formula itself requires no convexity or
restriction on $g(1)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.10, Theorem 7.20, (7.60), p. 139, for the mixture limit with finite
chi-square divergence under the book’s smoothness and growth assumptions. The finite-alphabet
formula under local derivative assumptions alone, without convexity, and the fact that $r_t$
is a law for $t\in[0,1]$ are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem local_fdiv_pearson_curvature {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1)
    (f g : ℝ → ℝ) (f1 : f 1 = 0) (dg : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt f (g x) x)
    {c : ℝ} (gc : HasDerivAt g c 1) :
    let r := fun t x => q x+t*(p x-q x)
    (∀ t ∈ Set.Icc (0:ℝ) 1, (∀ x, 0 ≤ r t x) ∧ ∑ x, r t x = 1) ∧
    Tendsto (fun t => fDiv f (r t) q / t^2) (𝓝[>] 0)
      (𝓝 (c/2 * ∑ x, (p x-q x)^2/q x)) := by
  intro r
  let v := fun x => (p x-q x)/q x
  have qv x : q x*v x = p x-q x := mul_div_cancel₀ _ (hq x).ne'
  have total : ∑ x, q x*v x = 0 := by simp only [qv,sum_sub_distrib,pn,qn,sub_self]
  have join x t : r t x/q x = 1+t*v x := by dsimp [r,v]; field_simp [(hq x).ne']
  have atom (x) : Tendsto (fun t : ℝ => (f (1+t*v x)-t*v x*g 1)/t^2) (𝓝[>] 0)
      (𝓝 (c*(v x)^2/2)) := by
    let F := fun t : ℝ => f (1+t*v x)-t*v x*g 1
    let H := fun t : ℝ => (g (1+t*v x)-g 1)*v x
    have lin t : HasDerivAt (fun z : ℝ => 1+z*v x) (v x) t := by
      simpa using ((hasDerivAt_id t).mul_const (v x)).const_add 1
    have der t (h : HasDerivAt f (g (1+t*v x)) (1+t*v x)) : HasDerivAt F (H t) t := by
      have hd := (h.comp t (lin t)).sub (((hasDerivAt_id t).mul_const (v x)).mul_const (g 1))
      change HasDerivAt F _ t at hd; convert hd using 1; dsimp [H]; ring
    have z0 : 1+(0:ℝ)*v x=1 := by simp
    have hgc : HasDerivAt g c (1+(0:ℝ)*v x) := by rwa [z0]
    have gh := hgc.comp 0 (lin 0)
    have gh' : HasDerivAt H (c*(v x)^2) 0 := by
      have hh := ((gh.sub_const (g 1)).mul_const (v x)); change HasDerivAt H _ 0 at hh
      convert hh using 1; ring
    have near : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt f (g (1+t*v x)) (1+t*v x) :=
      (z0 ▸ (lin 0).continuousAt.tendsto).eventually dg
    apply HasDerivAt.lhopital_zero_nhdsGT (f' := H) (g' := fun t => 2*t)
    · exact (near.mono fun t h => der t h).filter_mono nhdsWithin_le_nhds
    · exact Eventually.of_forall fun t => by simpa using (hasDerivAt_pow 2 t)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t); positivity
    · have c0 := (der 0 near.self_of_nhds).continuousAt.tendsto
      simpa [F,f1] using c0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · simpa using ((continuous_pow 2).continuousAt (x := (0:ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · simpa [H,smul_eq_mul,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
        gh'.tendsto_slope_zero_right.div_const 2
  refine ⟨?_,?_⟩
  · intro t ht; refine ⟨fun x => ?_,?_⟩
    · dsimp [r]; nlinarith [mul_nonneg ht.1 (hp x),mul_nonneg (sub_nonneg.mpr ht.2) (hq x).le]
    · dsimp [r]; rw [sum_add_distrib,← mul_sum,sum_sub_distrib,pn,qn]; ring
  · have summed := tendsto_finsetSum univ fun x _ => (atom x).const_mul (q x)
    have lim x : q x*(c*(v x)^2/2) = c/2*((p x-q x)^2/q x) := by dsimp [v]; field_simp [(hq x).ne']
    simp_rw [lim,← mul_sum] at summed; apply summed.congr'; filter_upwards with t
    dsimp only [fDiv]; simp_rw [join,mul_div_assoc',mul_sub,← sum_div,sum_sub_distrib]
    have cancel : (∑ x, q x*(t*v x*g 1)) = 0 := by
      simp_rw [show ∀ x, q x*(t*v x*g 1) = t*g 1*(q x*v x) by intro x; ring,
        ← mul_sum,total,mul_zero]
    rw [cancel,sub_zero]

end InformationTheory
