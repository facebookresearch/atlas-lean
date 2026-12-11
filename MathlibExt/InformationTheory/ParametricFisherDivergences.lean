/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Filter Finset Set
open scoped Topology

private noncomputable def remKL (u : ℝ) := if u = 0 then 1/2 else klFun (1+u)/u^2

private lemma cont_rem : ContinuousAt remKL 0 := by
  have der : HasDerivAt (fun u : ℝ => log (1+u)) 1 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_add 1).log (by norm_num))
  have lim : Tendsto (fun u : ℝ => klFun (1+u)/u^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun u => log (1+u)) (g' := fun u => 2*u)
    · have e : ∀ᶠ u : ℝ in 𝓝 0, 1+u ≠ 0 :=
        (by fun_prop : ContinuousAt (fun u : ℝ => 1+u) 0).eventually_ne (by norm_num)
      filter_upwards [e.filter_mono nhdsWithin_le_nhds] with u hu
      have H := (hasDerivAt_klFun hu).comp u ((hasDerivAt_id u).const_add 1)
      change HasDerivAt (fun u : ℝ => klFun (1+u)) _ u at H; simpa using H
    · exact Eventually.of_forall fun t => by simpa using (hasDerivAt_pow 2 t)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0); exact mul_ne_zero (by norm_num) ht
    · have h : ContinuousAt (fun u : ℝ => klFun (1+u)) 0 := by fun_prop
      simpa [klFun_one] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · simpa using ((continuous_pow 2).continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · simpa [smul_eq_mul,div_eq_inv_mul,mul_comm,mul_assoc,mul_left_comm] using
        der.tendsto_slope_zero.div_const 2
  rw [continuousAt_iff_punctured_nhds,show remKL 0 = 1/2 by simp [remKL]]
  apply lim.congr'; filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); simp [remKL,hu]

/-- **Fisher information from local divergences.** Let $p_t$ be probability laws on a finite
alphabet, differentiable in a real parameter at zero in every coordinate. Suppose the baseline
masses $p_0(x)$ are positive. If $v_x$ is the derivative of the mass at $x$, the Fisher
information at zero is $J=\sum_x v_x^2/p_0(x)$. As $t$ tends to zero through nonzero values,
$\chi^2(p_t\Vert p_0)/t^2$ tends to $J$ and $D(p_t\Vert p_0)/t^2$ tends to $J/2$ in nats.
The family need not be a linear mixture.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.11, Theorem 7.22, (7.68)–(7.69), p. 141, for the local coefficients.
Here the alphabet is finite and the family is defined on both sides of zero.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem parametric_fisher_divergences {X : Type*} [Fintype X] (p : ℝ → X → ℝ) (v : X → ℝ)
    (hp : ∀ t x, 0 ≤ p t x) (hn : ∀ t, ∑ x, p t x = 1) (h0 : ∀ x, 0 < p 0 x)
    (dv : ∀ x, HasDerivAt (fun t => p t x) (v x) 0) :
    let J := ∑ x, (v x)^2/p 0 x
    let C := fun t => ∑ x, (p t x-p 0 x)^2/p 0 x
    let D := fun t => ∑ x, p t x*log (p t x/p 0 x)
    (∀ t, 0 ≤ C t) ∧ (∀ t, 0 ≤ D t) ∧ Tendsto (fun t => C t/t^2) (𝓝[≠] 0) (𝓝 J) ∧
      Tendsto (fun t => D t/t^2) (𝓝[≠] 0) (𝓝 (J/2)) := by
  intro J C D
  let u := fun t x => (p t x-p 0 x)/p 0 x
  have ident (t) : D t = ∑ x, p 0 x*klFun (1+u t x) := by
    have e x : p 0 x*klFun (1+u t x) = p t x*log (p t x/p 0 x)+p 0 x-p t x := by
      have eq : 1+u t x = p t x/p 0 x := by dsimp [u]; field_simp [(h0 x).ne']; ring
      rw [eq]; dsimp [klFun]; field_simp [(h0 x).ne']
    simp_rw [e,sum_sub_distrib,sum_add_distrib,hn]; dsimp only [D]; ring
  have delta (x) : Tendsto (fun t => (p t x-p 0 x)/t) (𝓝[≠] 0) (𝓝 (v x)) := by
    simpa [div_eq_inv_mul,smul_eq_mul] using (dv x).tendsto_slope_zero
  have chi (x) := ((delta x).pow 2).div_const (p 0 x)
  have kl (x) : Tendsto (fun t => p 0 x*klFun (1+u t x)/t^2) (𝓝[≠] 0) (𝓝 ((v x)^2/p 0 x/2)) := by
    have z : Tendsto (fun t => u t x) (𝓝[≠] 0) (𝓝 0) := by
      simpa [u] using
        (((dv x).continuousAt.tendsto.sub_const (p 0 x)).div_const (p 0 x)).mono_left
          nhdsWithin_le_nhds
    have h := (chi x).mul (cont_rem.tendsto.comp z)
    rw [show remKL 0 = 1/2 by simp [remKL], mul_one_div] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    change _ * remKL (u t x) = _; by_cases eq : u t x = 0
    · have pp : p t x = p 0 x := sub_eq_zero.mp ((div_eq_zero_iff.mp eq).resolve_right (h0 x).ne')
      simp [eq,pp,klFun_one]
    · have nz : p t x-p 0 x ≠ 0 := fun z => eq (by simp [u,z])
      simp only [remKL,ite_eq_right eq]; dsimp only [u]; field_simp [nz,(h0 x).ne']
  refine ⟨fun t => sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (h0 _).le,?_,?_,?_⟩
  · intro t; rw [ident]; apply sum_nonneg; intro x _; apply mul_nonneg (h0 _).le; apply klFun_nonneg
    dsimp [u]; rw [← div_self (h0 x).ne',← add_div]; simp [hp,div_nonneg]
  · have h := tendsto_finsetSum univ fun x _ => chi x
    apply h.congr'; filter_upwards with t
    dsimp only [C]; rw [sum_div]; apply sum_congr rfl; intro x _; rw [div_pow,div_right_comm]
  · have h := tendsto_finsetSum univ fun x _ => kl x
    simpa only [← sum_div,← ident,J] using h

end InformationTheory
