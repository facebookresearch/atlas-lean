/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset

private def arcCost (g : ℕ) := ∑ i ∈ range g, min i (g-i)

private lemma arc_two (g : ℕ) : arcCost (g+2) = arcCost g + g + 1 := by
  unfold arcCost; rw [sum_range_succ' (n:=g+1)]; simp only [zero_min,add_zero]
  have eq i (hi : i ∈ range (g+1)) : min (i+1) (g+2-(i+1)) = min i (g-i)+1 := by
    have := mem_range.mp hi; omega
  rw [sum_congr rfl eq,sum_add_distrib,sum_range_succ]; simp [add_assoc]

private lemma arc_forms (k : ℕ) : arcCost (2*k)=k^2 ∧ arcCost (2*k+1)=k*(k+1) := by
  induction k with
  | zero => norm_num [arcCost]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,arc_two,show 2*k+2+1=2*k+1+2 by omega,arc_two,ih.1,ih.2]
    constructor <;> ring

/-- **Closed forms, a lower bound and its equality window for $\sum_{i<n}\min(i,n-i)$.**
Let $D(n)=\sum_{i<n}\min(i,n-i)$. Then $D(2k)=k^2$ and $D(2k+1)=k(k+1)$. For a finite family of
natural numbers $g_i$ with sum $N$, indexed by a type with $K$ elements, and any natural number
$c$, we have $cN-Kc^2\le\sum_i D(g_i)$, with equality exactly when $2c\le g_i+1$ and
$g_i\le 2c+1$ for every $i$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §§24.1.2–24.1.3, pp. 479–481, treats quantization by reconstruction regions,
which motivates these sums. The closed forms, the bound and the equality window are derived here; no
cycle or codebook is formalized.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem sum_min_range_sub_ge_and_eq_iff {I : Type*} [Fintype I] (g : I → ℕ) (c : ℕ) :
    let D := fun n : ℕ => ∑ i ∈ range n, min i (n-i)
    let N := ∑ i, (g i : ℤ)
    let B := (c:ℤ)*N - (Fintype.card I : ℤ)*(c:ℤ)^2
    let V := ∑ i, (D (g i) : ℤ)
    (∀ k, D (2*k)=k^2 ∧ D (2*k+1)=k*(k+1)) ∧ B ≤ V ∧
      (B = V ↔ ∀ i, 2*c ≤ g i+1 ∧ g i ≤ 2*c+1) := by
  intro D N B V
  let slack := fun n : ℕ => (D n:ℤ) - (c:ℤ)*n + (c:ℤ)^2
  have cert (n : ℕ) : 0 ≤ slack n ∧ (slack n = 0 ↔ 2*c ≤ n+1 ∧ n ≤ 2*c+1) := by
    let k := n/2
    have parity : n=2*k ∨ n=2*k+1 := by dsimp [k]; omega
    rcases parity with e|e
    · have h : slack n = ((k:ℤ)-c)^2 := by
        change (arcCost n:ℤ)-_+_ = _; rw [e,(arc_forms k).1]; push_cast; ring
      rw [h]; refine ⟨sq_nonneg _,?_⟩; rw [sq_eq_zero_iff,sub_eq_zero]; omega
    · have h : slack n = ((k:ℤ)-c)*((k:ℤ)-c+1) := by
        change (arcCost n:ℤ)-_+_ = _; rw [e,(arc_forms k).2]; push_cast; ring
      rw [h]; constructor
      · by_cases h : (k:ℤ) < c
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      · rw [mul_eq_zero]; omega
  have total : (∑ i, slack (g i)) = V-B := by
    dsimp only [V,B,N,slack]; rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      ←mul_sum]; ring
  refine ⟨arc_forms,by linarith only [total,sum_nonneg (s:=univ) (fun i _ => (cert (g i)).1)],?_⟩
  constructor
  · intro eq i; have z : ∑ i, slack (g i) = 0 := by linarith only [total,eq]
    exact (cert _).2.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => (cert (g i)).1)).mp z i (mem_univ _))
  · intro h
    have z := sum_eq_zero (s:=univ) (fun i _ => (cert _).2.mpr (h i))
    linarith only [total,z]

end InformationTheory
