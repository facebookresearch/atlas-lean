/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Probability
open Finset

/-- **The atom bound from orthogonal sign columns has an exact remainder.**
Let a finite array of real signs have $L>0$ columns, orthonormal for nonnegative row masses.
For a chosen row $a$ write $K(a,x)$ for its unweighted inner product with row $x$. The
mass shortfall $1/L-p_a$ is the sum over $x\ne a$ of $p_x(K(a,x)/L)^2$. Hence equality
in the atom bound means every other row of positive mass is orthogonal to $a$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 6.28(a), p. 167, which asks for orthogonality of restricted
parity tests and a cardinality bound under k-wise independence on a multiset. The pointwise atom
bound and the exact off-atom remainder for general orthogonal sign columns under finite
nonnegative weights are proved here, not just a support-size count. -/
theorem orthogonal_sign_atom_defect {X I : Type*} [Fintype X] [Fintype I] [Nonempty I]
    [DecidableEq X] [DecidableEq I] (p : X → ℝ) (v : X → I → ℝ) (hp : ∀ x, 0 ≤ p x)
    (sign : ∀ x i, v x i ^ 2 = 1)
    (orth : ∀ i j, (∑ x, p x * (v x i * v x j)) = if i = j then 1 else 0) (a : X) :
    let L := (Fintype.card I : ℝ)
    let K := fun x => ∑ i, v a i * v x i
    1 / L - p a = ∑ x ∈ univ.erase a, p x * (K x / L) ^ 2 ∧ p a ≤ 1 / L ∧
      (p a = 1 / L ↔ ∀ x, x ≠ a → 0 < p x → K x = 0) := by
  classical
  intro L K
  have lp : 0 < L := Nat.cast_pos.mpr Fintype.card_pos
  have self : K a = L := by dsimp [K,L]; simp_rw [← sq, sign]; simp
  have second : (∑ x, p x * (K x)^2) = L := by
    have ex x : p x * (K x)^2 = ∑ i, ∑ j, (v a i*v a j)*(p x*(v x i*v x j)) := by
      dsimp only [K]; rw [sq,sum_mul_sum,mul_sum]; apply sum_congr rfl; intro i _
      rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    simp_rw [ex]; rw [sum_comm]; apply Eq.trans (sum_congr rfl fun i _ => sum_comm ..)
    simp_rw [← mul_sum,orth,mul_ite,mul_one,mul_zero]; simp [← sq,sign,L]
  have exactSum : (∑ x, p x * (K x/L)^2) = 1/L := by
    simp_rw [div_pow, ← mul_div_assoc, ← sum_div, second]; field_simp
  have eq : 1/L - p a = ∑ x ∈ univ.erase a, p x * (K x/L)^2 := by
    have t := sum_erase_add (s := univ) (fun x => p x * (K x/L)^2) (mem_univ a)
    rw [exactSum,self,div_self lp.ne',one_pow,mul_one] at t; linarith
  have nn x : 0 ≤ p x * (K x/L)^2 := mul_nonneg (hp _) (sq_nonneg _)
  refine ⟨eq, sub_nonneg.mp (eq ▸ sum_nonneg fun x _ => nn x), ?_⟩
  rw [eq_comm, ← sub_eq_zero, eq, sum_eq_zero_iff_of_nonneg fun x _ => nn x]
  simp only [mem_erase,mem_univ,and_true,mul_eq_zero,sq_eq_zero_iff,div_eq_zero_iff,lp.ne',or_false]
  constructor
  · intro h x hx pos; exact (h x hx).resolve_left pos.ne'
  · intro h x hx; rcases (hp x).eq_or_lt with e|pos
    · exact Or.inl e.symm
    · exact Or.inr (h x hx pos)

end MathlibExt.Probability
