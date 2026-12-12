/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Integer and half-step capped variances recover a discrete survival table.**
For a score on $0,\ldots,n+2$ write $s_i=\Pr(X>i)$. At a cap $k+z$ with $0\le z\le1$,
the first two capped moments are given by the usual tail sums through $k-1$, with final
increments $zs_k$ and $(2kz+z^2)s_k$. If the first two survival levels are interior
and strictly decreasing, and every recorded survival level is interior, variance readings
at the endpoints and midpoint of each unit cell identify the entire survival table.
No capped means are among the readings.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks for finite sign-score identities involving
means and squared deviations. A sharp inverse from variances of capped integer-valued scores is
proved here. -/
theorem capped_variance_grid_inverse (n : ℕ) (s t : ℕ → ℝ)
    (ps : ∀ i < n + 2, s i ∈ Ioo (0 : ℝ) 1) (pt : ∀ i < n + 2, t i ∈ Ioo (0 : ℝ) 1)
    (drop : s 1 < s 0) :
    let A := fun (u : ℕ → ℝ) k => ∑ i∈range k,u i
    let B := fun (u : ℕ → ℝ) k => ∑ i∈range k,(2*(i:ℝ)+1)*u i
    let V := fun u (k : ℕ) (z : ℝ) => B u k+(2*k*z+z^2)*u k-(A u k+z*u k)^2
    (∀ k<n+2,∀ z∈({0,1/2,1}:Finset ℝ),V s k z=V t k z) ↔ ∀ i<n+2,s i=t i := by
  classical
  intro A B V
  have coef u k z : V u k z=V u k 0+2*z*((k:ℝ)-A u k)*u k+z^2*u k*(1-u k) := by
    dsimp only [V]; ring
  constructor
  · intro obs
    have moments k (hk : k<n+2) : s k*(1-s k)=t k*(1-t k) ∧
        ((k:ℝ)-A s k)*s k=((k:ℝ)-A t k)*t k := by
      have l := obs k hk 0 (by simp); have m := obs k hk (1/2) (by simp)
      have h := obs k hk 1 (by simp)
      rw [coef s,coef t,l] at m h; constructor
      · linear_combination 2*h-4*m
      · linear_combination 2*m-h/2
    have branches k (hk : k<n+2) : s k=t k ∨ s k+t k=1 := by
      have e := (moments k hk).1
      have fact : (s k-t k)*(s k+t k-1)=0 := by linear_combination -e
      simpa only [mul_eq_zero,sub_eq_zero] using fact
    have cross := (moments 1 (by omega)).2; simp only [A,sum_range_one,Nat.cast_one] at cross
    have start : s 0=t 0 ∧ s 1=t 1 := by
      rcases branches 0 (by omega) with a|a <;> rcases branches 1 (by omega) with b|b
      · exact ⟨a,b⟩
      · rw [←a] at cross; exact ⟨a,mul_left_cancel₀ (sub_pos.mpr (ps 0 (by omega)).2).ne' cross⟩
      · rw [←b] at cross; have q := mul_right_cancel₀ (ps 1 (by omega)).1.ne' cross
        exact ⟨by linarith only [q],b⟩
      · have v : t 0=1-s 0 := by linarith only [a]
        have w : t 1=1-s 1 := by linarith only [b]
        rw [v,w] at cross; exfalso; linarith only [cross,drop]
    intro i; induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi; by_cases iz : i=0; · simpa only [iz] using start.1
      have same : A s i=A t i :=
        sum_congr rfl (fun k hk => ih k (mem_range.mp hk) ((mem_range.mp hk).trans hi))
      have c : A t i < (i:ℝ) := by
        have nr : (range i).Nonempty := ⟨0,mem_range.mpr (Nat.pos_of_ne_zero iz)⟩
        have q := sum_lt_sum_of_nonempty (s := range i) nr
          (fun k hk => (pt k (by have := mem_range.mp hk; omega)).2)
        simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using q
      have e := (moments i hi).2; rw [same] at e; exact mul_left_cancel₀ (sub_pos.mpr c).ne' e
  · intro v k hk z _
    have m : A s k=A t k := sum_congr rfl (fun i hi => v i ((mem_range.mp hi).trans hk))
    have b : B s k=B t k := sum_congr rfl (fun i hi => by rw [v i ((mem_range.mp hi).trans hk)])
    dsimp only [V]; rw [m,b,v k hk]

end MathlibExt.Probability
