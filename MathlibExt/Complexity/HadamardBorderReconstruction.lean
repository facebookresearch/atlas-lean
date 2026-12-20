/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.LinearAlgebra
open Finset

/-- **One known zero input repairs a single missing Hadamard output.**
Let $H$ be a square table indexed by a finite type of size $N$, with every entry equal to $1$
or $-1$ and orthogonal columns ($\sum_t H_{tk}H_{tj}$ is $N$ when $k=j$ and $0$ otherwise). Fix
indices $i$ and $j$ and a real input $x$ with $x_j=0$, and let the output be $y=Hx$, that is
$y_t=\sum_l H_{tl}x_l$, with no scaling. Then the erased output is
$y_i=-H_{ij}\sum_{t\ne i}H_{tj}y_t$. With $C_{kt}=(H_{tk}-H_{ik}H_{ij}H_{tj})/N$, every input
satisfies $x_k=\sum_{t\ne i}C_{kt}y_t$, and for all $k$ and $t$ (even though only the rows
$t\ne i$ enter the sums) $|C_{kt}|$ is $0$ or $2/N$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.12, p. 36, introduces sign Hadamard matrices and asks for the
transform on the intact Walsh table. The explicit decoder after one row and one column are
removed, and the two-valued inverse magnitudes, are proved here using column orthogonality. -/
theorem hadamard_border_reconstruction {I : Type*} [Fintype I] [DecidableEq I]
    (H : I → I → ℝ) (sign : ∀ i j, H i j = 1 ∨ H i j = -1)
    (ortho : ∀ k j, (∑ t, H t k * H t j) = if k = j then (Fintype.card I : ℝ) else 0)
    (i j : I) (x : I → ℝ) (hx : x j = 0) :
    let N := (Fintype.card I : ℝ)
    let y := fun t => ∑ l, H t l*x l
    let C := fun k t => (H t k-H i k*H i j*H t j)/N
    y i = -H i j*(∑ t ∈ univ.erase i,H t j*y t) ∧
      (∀ k, x k = ∑ t ∈ univ.erase i, C k t*y t) ∧
      (∀ k t, |C k t| = 0 ∨ |C k t| = 2/N) := by
  classical
  intro N y C
  let _ : Nonempty I := ⟨i⟩
  have pos : 0 < N := by dsimp only [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card I)
  have inv k : (∑ t,H t k*y t)=N*x k := by
    dsimp only [y]; simp_rw [mul_sum,←mul_assoc]; rw [sum_comm]; simp_rw [←sum_mul,ortho]
    simp [ite_mul,N]
  have split k := sum_erase_add (s := univ) (fun t => H t k*y t) (mem_univ i)
  have eqj := split j; rw [inv,hx,mul_zero] at eqj
  have miss : y i = -H i j*(∑ t ∈ univ.erase i,H t j*y t) := by
    rcases sign i j with h|h <;> rw [h] at eqj ⊢ <;> linarith
  refine ⟨miss,?_,?_⟩
  · intro k
    have each t : C k t*y t=(H t k*y t-(H i k*H i j)*(H t j*y t))/N := by dsimp [C]; ring
    simp_rw [each,←sum_div,sum_sub_distrib,←mul_sum]
    apply (eq_div_iff pos.ne').mpr
    have h := split k; rw [inv,miss] at h; linarith only [h]
  · intro k t
    dsimp only [C]; rcases sign t k with a|a <;> rcases sign i k with b|b <;>
      rcases sign i j with c|c <;> rcases sign t j with d|d <;> rw [a,b,c,d] <;>
      norm_num [abs_div,abs_of_pos pos]

end MathlibExt.LinearAlgebra
