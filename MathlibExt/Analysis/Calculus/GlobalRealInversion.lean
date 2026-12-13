/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global inversion from a positive lower derivative bound

A strictly positive uniform lower bound on the derivative bounds all secants from below.
In particular the function
reaches every real value, which is not guaranteed by strict positivity of the derivative alone.
Source: Jiří Lebl, *Basic Analysis I*, v6.3, §4.4, Exercise 4.4.7, p. 179.
-/

public section

open Set Filter Topology Function

namespace RealAnalysis

/-- **Bijectivity from a uniform positive lower derivative bound.** Suppose
$f:\mathbb R\to\mathbb R$ and $k>0$ satisfy `k ≤ deriv f x` for every $x\in\mathbb R$.
Then $f$ is both injective and surjective. The bound forces $f$ to be differentiable everywhere,
since `deriv` is zero at points of nondifferentiability.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 4.4.7(a), §4.4, p. 179,
<https://www.jirka.org/ra/>; Lebl assumes $f$ is $C^1$, while the conclusion without continuity of
the derivative is derived here. -/
theorem bijective_of_deriv_lower_bound {f : ℝ → ℝ} {k : ℝ}
    (hk : 0 < k) (hb : ∀ x, k ≤ deriv f x) : Bijective f := by
  have hpos (x : ℝ) : 0 < deriv f x := hk.trans_le (hb x)
  have hd : Differentiable ℝ f := fun x => differentiableAt_of_deriv_ne_zero (hpos x).ne'
  have hsec := mul_sub_le_image_sub_of_le_deriv hd hb
  refine ⟨(strictMono_of_deriv_pos hpos).injective, hd.continuous.surjective
    (tendsto_atTop.mpr fun y => ?_) (tendsto_atBot.mpr fun y => ?_)⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop ((y - f 0) / k)] with x hx hy
    linarith [(div_le_iff₀ hk).mp hy, hsec hx]
  · filter_upwards [eventually_le_atBot (0 : ℝ), eventually_le_atBot ((y - f 0) / k)] with x hx hy
    linarith [(le_div_iff₀ hk).mp hy, hsec hx]

/-- **A global continuously differentiable inverse.** Let $f:\mathbb R\to\mathbb R$ be $C^1$.
If $f'(x)\ge k$ for every $x\in\mathbb R$ with a fixed $k>0$, there is a $C^1$ function
$g:\mathbb R\to\mathbb R$ such that $g(f(x))=x$ and $f(g(y))=y$ for all real $x,y$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 4.4.7(a), §4.4, p. 179,
<https://www.jirka.org/ra/>. -/
theorem exists_contDiff_inverse_of_deriv_lower_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {k : ℝ}
    (hk : 0 < k) (hb : ∀ x, k ≤ deriv f x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ LeftInverse g f ∧ RightInverse g f := by
  have hd := hf.differentiable one_ne_zero
  have hm := strictMono_of_deriv_pos fun x => hk.trans_le (hb x)
  let e := (hm.orderIsoOfSurjective f (bijective_of_deriv_lower_bound hk hb).2).toHomeomorph
  refine ⟨e.symm, e.contDiff_symm_deriv (f' := deriv f) (fun x => (hk.trans_le (hb x)).ne')
    (fun x => (hd x).hasDerivAt) hf, e.symm_apply_apply, e.apply_symm_apply⟩

/-- **Positive derivative without surjectivity.** There is a $C^1$ function from $\mathbb R$ to
$\mathbb R$ whose derivative is positive at every point and whose range omits a real value.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, Exercise 4.4.7(b), §4.4, p. 179,
<https://www.jirka.org/ra/>; the witness here is $C^1$. -/
theorem exists_contDiff_deriv_pos_not_surjective :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ x, 0 < deriv f x) ∧ ¬ Surjective f := by
  refine ⟨Real.exp, Real.contDiff_exp, fun x => by simpa using Real.exp_pos x, ?_⟩
  intro hs
  obtain ⟨x, hx⟩ := hs 0
  exact (Real.exp_pos x).ne' hx

end RealAnalysis
