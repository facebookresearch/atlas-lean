/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Matrix
open scoped BigOperators

/-- **Power inverse of an odd XOR stencil at every dyadic precision.**
Signed XOR shifts commute and square to the identity. Write an integer kernel of odd
total as an odd number of such signed shifts, counting multiplicities. In the resulting
commutative algebra, if their sum is $f$, then $f^{2^k}-1$ is divisible by $2^k$ for
all $k\ge1$. Hence $f^{2^k-1}$ is an inverse modulo $2^k$. The exponent cannot simply
be halved: on the four-point cube take the three nonidentity translations, whose sum
is the off-diagonal ones matrix $K$. Each off-diagonal entry of $K^{2^j}$ for $j\ge1$
is an odd multiple of $2^j$, and its diagonals are one larger.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.3, p. 35, asks for nonvanishing Fourier coefficients of a
cube indicator with odd support. The power inverse at every dyadic precision for integer XOR
kernels with odd coefficient sum is proved here. -/
theorem dyadic_cube_kernel_inverse {R : Type*} [CommRing R] (n : ℕ) (s : ℕ → R)
    (invol : ∀ i < 2 * n + 1, (s i) ^ 2 = 1) :
    let f := ∑ i∈range (2*n+1),s i
    let K : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => if i=j then 0 else 1
    (∀ k : ℕ, ∃ b : R,f^(2^(k+1))=1+(2:R)^(k+1)*b) ∧
      ∀ k : ℕ,∃ c : ℤ,Odd c ∧ ∀ i j,(K^(2^(k+1))) i j=
        (if i=j then 1 else 0)+(2:ℤ)^(k+1)*c := by
  intro f K
  have lemmaSum m (hm : m≤2*n+1) : ∃ a : R,(∑ i∈range m,s i)^2=(m:R)+2*a := by
    induction m with
    | zero => exact ⟨0,by simp⟩
    | succ m ih =>
      obtain ⟨b,h⟩ := ih (by omega); refine ⟨b+(∑ i∈range m,s i)*s m,?_⟩
      rw [sum_range_succ]; push_cast; linear_combination h+invol m (by omega)
  constructor
  · intro k; induction k with
    | zero => obtain ⟨b,e⟩ := lemmaSum (2*n+1) le_rfl; refine ⟨(n:R)+b,?_⟩
              change (∑ i∈range (2*n+1),s i)^2=_; push_cast at e; linear_combination e
    | succ k ih =>
      obtain ⟨b,e⟩ := ih; refine ⟨b+(2:R)^k*b^2,?_⟩
      rw [show 2^(k+1+1)=2^(k+1)*2 from pow_succ _ _,pow_mul,e]; ring
  · have sqr (M : Matrix (Fin 4) (Fin 4) ℤ) (v : ℤ)
        (eq : ∀ i j,M i j=(if i=j then 1 else 0)+v) (i j : Fin 4) :
        (M^2) i j=(if i=j then 1 else 0)+2*v*(1+2*v) := by
      rw [sq,Matrix.mul_apply]; simp_rw [eq]; fin_cases i <;> fin_cases j <;>
        norm_num [Fin.sum_univ_succ] <;> ring
    intro k; induction k with
    | zero =>
      refine ⟨1,by decide,fun i j => ?_⟩; change (K^2) i j=_; rw [sq,Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> norm_num [K,Fin.sum_univ_succ]
    | succ k ih =>
      obtain ⟨c,oc,eq⟩ := ih; let v := (2:ℤ)^(k+1)*c
      refine ⟨c*(1+2*v),oc.mul ⟨v,by ring⟩,fun i j => ?_⟩
      rw [show 2^(k+1+1)=2^(k+1)*2 from pow_succ _ _,pow_mul,sqr _ v eq]; dsimp only [v]; ring

end MathlibExt.Probability
