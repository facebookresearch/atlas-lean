/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real

private lemma expand {d : ℕ} (x : Fin d → ℝ) :
    (∑ m ∈ piAntidiag (univ : Finset (Fin d)) 3,(∏ i, |x i|^(m i))/(∏ i,((m i).factorial:ℝ)))=
      (∑ i, |x i|)^3/6 := by
  rw [sum_pow_eq_sum_piAntidiag univ (fun i => |x i|) 3, sum_div]; apply sum_congr rfl; intro m hm
  have h := Nat.multinomial_spec (s := univ) (f := m)
  rw [(mem_piAntidiag.mp hm).1] at h; norm_num [Nat.factorial] at h
  have eq : (∏ i,((m i).factorial:ℝ))*(Nat.multinomial univ m:ℝ)=6 := by exact_mod_cast h
  field_simp; linear_combination -(∏ i,|x i|^(m i))*eq

/-- **The dimension cost of bounding mixed cubic errors by marginal third moments is sharp.**
For a finite nonnegative weighted family of real $d$-vectors, sum the absolute mixed
moments of total degree three with reciprocal multi-index factorial weights. This sum is
one sixth of the weighted sum of cubed $\ell_1$ norms. Its upper bound in terms of the
sum of the individual absolute third moments has multiplier $d^2/6$. For $d>0$, no smaller
multiplier works uniformly, already on a single vector of ones.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.46(b), p. 382, on the third-moment budget of the vector
replacement theorem from pp. 381–382. The exact reduction to a cubed sum of magnitudes, the
dimension factor in the inequality, and sharpness of that factor are proved here in a finite
weighted model. -/
theorem third_moment_replacement_budget {d : ℕ} {I : Type*} [Fintype I] (p : I → ℝ)
    (nn : ∀ i, 0 ≤ p i) (X : I → Fin d → ℝ) :
    let mixed := ∑ m ∈ piAntidiag (univ : Finset (Fin d)) 3,
      (∑ t, p t * ∏ i, |X t i| ^ (m i)) / ∏ i, ((m i).factorial : ℝ)
    mixed = (∑ t, p t * (∑ i, |X t i|)^3)/6 ∧
      mixed ≤ (d:ℝ)^2/6 * ∑ t, p t * ∑ i, |X t i|^3 ∧
      (0 < d → ∀ C : ℝ, (∀ v : Fin d → ℝ,
        (∑ i, |v i|)^3/6 ≤ C * ∑ i, |v i|^3) → (d:ℝ)^2/6 ≤ C) := by
  intro mixed
  have eq : mixed=(∑ t,p t*(∑ i,|X t i|)^3)/6 := by
    dsimp only [mixed]; simp_rw [sum_div,mul_div_assoc]; rw [sum_comm]
    apply sum_congr rfl; intro t _; rw [← mul_sum,expand]
  refine ⟨eq,?_,?_⟩
  · rw [eq]; have h (t : I) : (∑ i,|X t i|)^3≤(d:ℝ)^2*∑ i,|X t i|^3 := by
      have bound := rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := univ) (p := (3:ℝ))
        (by norm_num) (fun i _ => abs_nonneg (X t i))
      have e3 (x : ℝ) : x^(3:ℝ)=x^3 := rpow_natCast x 3
      simpa [e3,show (3:ℝ)-1=2 by norm_num] using bound
    have le := sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left (h t) (nn t)
    simp_rw [mul_left_comm (p _) ((d:ℝ)^2), ← mul_sum] at le
    nlinarith only [le]
  · intro hd C hc; have t := hc (fun _ => (1:ℝ)); simp at t
    have pos : 0<(d:ℝ) := Nat.cast_pos.mpr hd
    apply (mul_le_mul_iff_left₀ pos).mp; nlinarith only [t]

end MathlibExt.Complexity
