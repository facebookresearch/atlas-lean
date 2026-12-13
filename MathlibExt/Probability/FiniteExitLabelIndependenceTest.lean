/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite verification of time-independent exit labels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan represents walks by
transition matrices. The labeled stopping experiment and its finite verification bound are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.FiniteExitLabelIndependenceTest
open Finset Matrix Polynomial
variable {I B : Type*} [Fintype I]

/-- **Exit-label observation after a given transient propagation.** Multiply the
initial masses by the matrix of movement among live states and then by the label-emission
weights at the final live state. One step of emission is not counted as a transient step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan propagates walks by
transition matrices. The linear exit observation is defined here. -/
noncomputable def report (u : I → ℝ) (E : I → B → ℝ) : Matrix I I ℝ →ₗ[ℝ] (B → ℝ) where
  toFun M b := ∑ i,∑ j,u i*M i j*E j b
  map_add' M N := by ext b; simp [mul_add,add_mul,sum_add_distrib]
  map_smul' c M := by
    ext b; simp only [Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

private theorem expansion [DecidableEq I] [Nonempty I] (T : Matrix I I ℝ) (n : ℕ) :
    ∃ k ≤ Fintype.card I,∃ a : ℕ → ℝ,T^n=∑ j ∈ range k,a j • T^j := by
  let p : ℝ[X] := X^n %ₘ T.charpoly
  have ne : T.charpoly≠1 := by
    intro e; have h := T.charpoly_natDegree_eq_dim; rw [e,natDegree_one] at h
    exact (Fintype.card_pos (α := I)).ne' h.symm
  have lt := natDegree_modByMonic_lt (X^n : ℝ[X]) T.charpoly_monic ne
  rw [T.charpoly_natDegree_eq_dim] at lt; refine ⟨p.natDegree+1,lt,p.coeff,?_⟩
  have eval : (aeval T) p=T^n := by
    dsimp [p]; rw [aeval_modByMonic_eq_self_of_root T.aeval_self_charpoly,map_pow,aeval_X]
  rw [← eval]; conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum,map_mul,map_pow,aeval_X,aeval_C,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]

/-- **A finite clock test for labeled exits.** For a nonempty finite set of live
states and a finite label alphabet, let $J_n$ be the exit mass vector after $n$ transient
steps, and $m_n$ its total. A given label profile satisfies $J_n=m_nq$ at every time exactly
when it does so for the first as many bins as there are live states. If any bin has a nonzero
label mass, at least one such bin occurs in this prefix. Any prefix bin of nonzero total
identifies the only possible time-independent profile by normalization. The identities also
apply to signed weights; for probabilities a zero-total bin makes no conditional assertion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite directed walks and transition matrices, pp. 35–37. Vadhan describes the powers of
walk matrices. The labeled stopping experiment and dimension-bounded test are proved here. -/
theorem prefixTest [DecidableEq I] [Nonempty I] [Fintype B] (T : Matrix I I ℝ)
    (u : I → ℝ) (E : I → B → ℝ) :
    let J := fun n : ℕ ↦ report u E (T^n); let m := fun n ↦ ∑ b,J n b
    (∀ q : B → ℝ,(∀ n b,J n b=m n*q b) ↔ ∀ n < Fintype.card I,∀ b,J n b=m n*q b) ∧
      ((∃ n b,J n b≠0) ↔ ∃ n < Fintype.card I,∃ b,J n b≠0) ∧
      ∀ t < Fintype.card I,m t≠0 → ∀ q : B → ℝ,(∀ n b,J n b=m n*q b) ↔
        q=(fun b ↦ J t b/m t) ∧ ∀ n < Fintype.card I,∀ b,J n b*m t=m n*J t b := by
  classical
  intro J m
  have ex n : ∃ k ≤ Fintype.card I,∃ a : ℕ → ℝ,∀ b,J n b=∑ j ∈ range k,a j*J j b := by
    obtain ⟨k,le,a,eq⟩ := expansion T n; refine ⟨k,le,a,?_⟩; intro b
    change report u E (T^n) b=_; rw [eq,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]; rfl
  have all (q : B → ℝ) : (∀ n b,J n b=m n*q b) ↔ ∀ n < Fintype.card I,∀ b,J n b=m n*q b := by
    constructor; · intro g n _; exact g n
    intro small n b; obtain ⟨k,le,a,eq⟩ := ex n
    have total : m n=∑ j ∈ range k,a j*m j := by
      dsimp only [m]; simp_rw [eq]; rw [sum_comm]; simp_rw [mul_sum]
    rw [eq,total,sum_mul]; apply sum_congr rfl; intro j hj
    rw [small j ((mem_range.mp hj).trans_le le) b]; ring
  refine ⟨all,⟨?_,?_⟩,?_⟩
  · rintro ⟨n,b,nz⟩; by_contra! no; apply nz; obtain ⟨k,le,a,eq⟩ := ex n
    rw [eq]; exact sum_eq_zero (fun j hj ↦ by rw [no j ((mem_range.mp hj).trans_le le) b,mul_zero])
  · rintro ⟨j,_,b,nz⟩; exact ⟨j,b,nz⟩
  · intro t _ nz q; constructor
    · intro good; constructor
      · funext b; apply (eq_div_iff nz).mpr; rw [good t b,mul_comm]
      · intro n _ b; rw [good n b,good t b]; ring
    · rintro ⟨rfl,eq⟩; apply (all _).mpr; intro n hn b
      rw [← mul_div_assoc]; exact (eq_div_iff nz).mpr (eq n hn b)

end MathlibExt.Probability.FiniteExitLabelIndependenceTest
