/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Set MathlibExt.InformationTheory.FDivergence

/-- **Fenchel score for an f-divergence.** Let $p,q$ be laws on a finite alphabet with $q_x>0$.
Let $f$ be convex on $[0,\infty)$ with $f(1)=0$, and differentiable at the finitely many ratios
$p_x/q_x$. Write $f^*(s)=\sup_{t\ge0}(st-f(t))$, using only scores $g$ for which this supremum
is finite at every $g_x$. Then $\sum_x q_x f(p_x/q_x)$ is the greatest value of
the mean of $g$ under $p$ minus the mean of $f^*(g)$ under $q$. The optimizer is
$g_x=f'(p_x/q_x)$. For these optimal scores the
conjugate supremum itself is attained at $t=p_x/q_x$. Nonnegative unnormalized masses obey the
same identity; neither mass normalization nor the convention $f(1)=0$ is needed in the proof.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.13, Theorem 7.26, (7.87), pp. 147–148, for the variational supremum
for probability laws, taking the conjugate over nonnegative arguments. Here the derivative at
each ratio gives an explicit maximizing score and the ratio attains its conjugate supremum;
these conclusions are proved for unnormalized masses without assuming $f(1)=0$.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fenchel_fdiv_witness {X : Type*} [Fintype X] (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ x, 0 < q x) (f : ℝ → ℝ) (hf : ConvexOn ℝ (Ici 0) f) (g : X → ℝ)
    (dg : ∀ x, HasDerivAt f (g x) (p x / q x)) :
    let S := fun s : ℝ => (fun t => s*t-f t) '' Ici (0:ℝ)
    let ok := fun h : X → ℝ => ∀ x, BddAbove (S (h x))
    let score := fun h : X → ℝ => ∑ x, (p x*h x-q x*sSup (S (h x)))
    (∀ x, IsGreatest (S (g x)) (g x * (p x/q x)-f (p x/q x))) ∧
      ok g ∧ score g = fDiv f p q ∧ IsGreatest (score '' {h | ok h}) (fDiv f p q) := by
  intro S ok score
  let r := fun x => p x/q x
  have rr x : r x ∈ Ici (0:ℝ) := div_nonneg (hp _) (hq _).le
  have mx x : IsGreatest (S (g x)) (g x*r x-f (r x)) := by
    refine ⟨⟨r x,rr x,rfl⟩,?_⟩; rintro _ ⟨v,hv,rfl⟩
    rcases lt_trichotomy (r x) v with h | h | h
    · have e := hf.le_slope_of_hasDerivAt (rr x) hv h (dg x)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at e; linarith
    · rw [h]
    · have e := hf.slope_le_of_hasDerivAt hv (rr x) h (dg x)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at e; linarith
  have good : ok g := fun x => (mx x).bddAbove
  have product x : q x*r x = p x := mul_div_cancel₀ _ (hq x).ne'
  have eq : score g = fDiv f p q := by
    apply sum_congr rfl; intro x _; rw [(mx x).csSup_eq]; linear_combination -(g x)*(product x)
  refine ⟨mx,good,eq,⟨⟨g,good,eq⟩,?_⟩⟩; rintro _ ⟨h,hh,rfl⟩; apply sum_le_sum; intro x _
  have ub := le_csSup (hh x) (show h x*r x-f (r x) ∈ S (h x) from ⟨r x,rr x,rfl⟩)
  have bound := mul_le_mul_of_nonneg_left ub (hq x).le
  nlinarith [congrArg (fun a => a*h x) (product x)]

end InformationTheory
