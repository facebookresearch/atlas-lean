/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Inferring random batch sizes from confinement tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.6, hitting samplers, p. 77. Vadhan studies independent
samples and sets missed by a sampler. The cubic confinement inverse and small-alphabet ambiguity
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CubicBatchConfinementInverse
open Finset

/-- **Probability of confinement of a mixed-size independent batch.** If the menu
has single-draw mass $x$, all draws land there with probability $x^j$ for size $j$.
Here $a,b,c$ are the respective probabilities for one, two and three draws, independent of labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.6, hitting samplers, p. 77. Vadhan samples
independently and tests whether a set is missed. The random-size confinement report is defined
here. -/
def confine (a b c x : ℝ) := a*x+b*x^2+c*x^3

/-- **Menus of at most three labels identify both the source and a cubic batch law.**
Use at least four named labels, each of positive probability, and assume batches of three
have positive weight. For every menu of size at most three, observe only its confinement
probability, not the sizes of the retained batches. Any competing positive normalized label
law with the same readings has the original atoms and all three original batch weights.
With two equiprobable labels even the full menu table can conceal different batch laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §3.6, hitting samplers, p. 77. Vadhan considers finite
samples and hitting samplers. The separation using small menu readouts and the binary obstruction
are proved here. -/
theorem identify {I : Type*} [Fintype I] (size : 4 ≤ Fintype.card I)
    (p q : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (np : (∑ i, p i) = 1)
    (nq : (∑ i, q i) = 1) (a b c A B C : ℝ) (pc : 0 < c) :
    ((∀ S : Finset I,S.card ≤ 3 → confine a b c (∑ i ∈ S,p i)=confine A B C (∑ i ∈ S,q i)) →
      p=q ∧ a=A ∧ b=B ∧ c=C) ∧
      (∀ S : Finset Bool,let x := (S.card:ℝ)/2
        confine (1/3) (1/3) (1/3) x=confine (5/12) (1/12) (1/2) x) := by
  classical
  constructor
  · intro obs
    have one i := obs {i} (by simp); simp only [sum_singleton] at one
    have two i j (ij : i≠j) : confine a b c (p i+p j)=confine A B C (q i+q j) := by
      simpa [ij] using obs {i,j} (le_trans (card_le_two) (by decide))
    have triple i j k (ij : i≠j) (ik : i≠k) (jk : j≠k) : c*p i*p j*p k=C*q i*q j*q k := by
      have t : confine a b c (p i+p j+p k)=confine A B C (q i+q j+q k) := by
        have bound := card_insert_le i ({j,k} : Finset I)
        have bound₂ := card_le_two (a := j) (b := k)
        simpa [ij,ik,jk,add_assoc] using obs {i,j,k} (by omega)
      have h1 := two i j ij; have h2 := two i k ik; have h3 := two j k jk
      have u := one i; have v := one j; have w := one k
      dsimp [confine] at t h1 h2 h3 u v w; linear_combination (t-h1-h2-h3+u+v+w)/6
    have avoid (i j : I) : ∃ k l : I,k≠i ∧ k≠j ∧ l≠i ∧ l≠j ∧ k≠l := by
      have small := card_le_two (a := i) (b := j)
      obtain ⟨k,_,out⟩ := exists_mem_notMem_of_card_lt_card
        (s := ({i,j} : Finset I)) (t := univ) (by rw [card_univ]; omega)
      have small' := card_insert_le k ({i,j} : Finset I)
      obtain ⟨l,_,out'⟩ := exists_mem_notMem_of_card_lt_card
        (s := ({k,i,j} : Finset I)) (t := univ) (by rw [card_univ]; omega)
      simp only [mem_insert,mem_singleton,not_or] at out out'
      exact ⟨k,l,out.1,out.2,out'.2.1,out'.2.2,Ne.symm out'.1⟩
    have cross i j : p i*q j=p j*q i := by
      obtain ⟨k,l,ki,kj,li,lj,kl⟩ := avoid i j
      have u := triple i k l ki.symm li.symm kl; have v := triple j k l kj.symm lj.symm kl
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero pc.ne' (hp k).ne') (hp l).ne')
      linear_combination q j*u-q i*v
    have same : p=q := by
      funext i; have h := sum_congr (s₁ := univ) rfl (fun j _ ↦ cross i j)
      simpa only [← mul_sum,← sum_mul,np,nq,mul_one,one_mul] using h
    subst q; let i : I := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I))
    obtain ⟨j,k,ji,_,ki,_,jk⟩ := avoid i i
    have z := triple i j k ji.symm ki.symm jk
    have cc : c=C := by
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (hp i).ne' (hp j).ne') (hp k).ne')
      linear_combination z
    subst C; have u := one i; have v := one j; have w := two i j ji.symm
    dsimp [confine] at u v w
    have bb : b=B := by
      apply mul_right_cancel₀ (mul_ne_zero (hp i).ne' (hp j).ne'); linear_combination (w-u-v)/2
    subst B; have aa : a=A := by apply mul_right_cancel₀ (hp i).ne'; linear_combination u
    exact ⟨rfl,aa,rfl,rfl⟩
  · intro S x; have le := card_le_univ S; simp only [Fintype.card_bool] at le
    interval_cases h : S.card <;> norm_num [x,h,confine]

end MathlibExt.Probability.CubicBatchConfinementInverse
