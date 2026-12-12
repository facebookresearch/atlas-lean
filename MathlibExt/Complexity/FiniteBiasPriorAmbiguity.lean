/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial
open scoped BigOperators

/-- **The sharp next-moment ambiguity of a coin prior on a known grid.**
Let the bias take one of $n+2$ distinct specified values. Its $k$-th moment is the chance
of heads in all $k$ trials. Two weight vectors give the same moments through $n$ exactly
when their difference is a multiple of the signed barycentric weights of the grid. The
multiple is their difference at moment $n+1$. Among indistinguishable probability laws
the largest possible such difference equals $2/\sum_i|w_i|$, with both laws attained.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, considers fixed Hamming-weight layers. The
sharp finite-grid moment ambiguity for a latent coin bias is proved here. -/
theorem finite_bias_prior_ambiguity (n : ℕ) (u : Fin (n + 2) → Set.Icc (0 : ℝ) 1)
    (inj : Function.Injective u) :
    let x := fun i => (u i:ℝ)
    let w := fun i => (∏ j∈univ.erase i,(x i-x j))⁻¹
    let M := fun (p : Fin (n+2) → ℝ) (k : ℕ) => ∑ i,p i*(x i)^k
    let law := fun p => (∀ i,0≤p i) ∧ (∑ i,p i)=1
    let same := fun p q => ∀ k≤n,M p k=M q k
    (∀ p q,same p q ↔ ∀ i,p i-q i=(M p (n+1)-M q (n+1))*w i) ∧
      IsGreatest {z | ∃ p q,law p ∧ law q ∧ same p q ∧ z=M p (n+1)-M q (n+1)}
        (2/(∑ i,|w i|)) := by
  classical
  intro x w M law same
  have distinct : Set.InjOn x (univ : Finset (Fin (n+2))) := fun i _ j _ h => inj (Subtype.ext h)
  have dual k (hk : k≤n+1) : (∑ i,w i*x i^k)=if k=n+1 then 1 else 0 := by
    have deg : (X^k : ℝ[X]).degree<((univ : Finset (Fin (n+2))).card:WithBot ℕ) := by
      rw [degree_X_pow,card_univ,Fintype.card_fin]; exact_mod_cast (show k<n+2 by omega)
    have e := Lagrange.coeff_eq_sum distinct deg
    simp only [coeff_X_pow,eval_pow,eval_X,card_univ,Fintype.card_fin] at e
    simpa [w,div_eq_mul_inv,mul_comm,eq_comm] using e.symm
  have moment p q k : M p k-M q k=∑ i,(p i-q i)*x i^k := by simp [M,sub_mul,sum_sub_distrib]
  have result p q : same p q ↔ ∀ i,p i-q i=(M p (n+1)-M q (n+1))*w i := by
    constructor
    · intro h i
      let L := Lagrange.basis univ x i
      have deg : L.natDegree=n+1 := by simp [L,Lagrange.natDegree_basis distinct (mem_univ i)]
      have coeff : L.coeff (n+1)=w i := by
        rw [←deg,←leadingCoeff]; exact Lagrange.leadingCoeff_basis distinct (mem_univ i)
      have values j : L.eval (x j)=if i=j then 1 else 0 := by
        by_cases e : i=j
        · simpa [L,e] using Lagrange.eval_basis_self distinct (mem_univ j)
        · simp [L,e,Lagrange.eval_basis_of_ne e (mem_univ j)]
      have one : (∑ j,(p j-q j)*L.eval (x j))=p i-q i := by simp [values,mul_ite]
      rw [←one]
      simp_rw [eval_eq_sum_range' (p := L) (n := n+2) (by omega),mul_sum,
        mul_left_comm _ (L.coeff _)]
      rw [sum_comm]; simp_rw [←mul_sum,←moment]; rw [sum_range_succ,coeff]
      have z : (∑ k∈range (n+1),L.coeff k*(M p k-M q k))=0 := sum_eq_zero fun k hk => by
        rw [h k (by have := mem_range.mp hk; omega),sub_self,mul_zero]
      rw [z,zero_add,mul_comm]
    · intro e k hk; apply sub_eq_zero.mp; rw [moment]
      simp_rw [e,mul_assoc,←mul_sum,dual k (by omega),ite_eq_right (show k≠n+1 by omega),mul_zero]
  refine ⟨result,?_⟩
  have sum0 : (∑ i,w i)=0 := by simpa using dual 0 (by omega)
  let t := ∑ i,|w i|; have pos : 0<t := by
    apply sum_pos _ univ_nonempty; intro i _; apply abs_pos.mpr
    apply inv_ne_zero; apply prod_ne_zero_iff.mpr; intro j hj
    exact sub_ne_zero.mpr (fun e => (mem_erase.mp hj).1 (distinct (mem_univ j) (mem_univ i) e.symm))
  let p := fun i => (|w i|+w i)/t; let q := fun i => (|w i|-w i)/t
  have massP : law p := ⟨fun i => div_nonneg (by linarith only [neg_abs_le (w i)]) pos.le,
    by dsimp only [p]; rw [←sum_div,sum_add_distrib,sum0,add_zero,div_self pos.ne']⟩
  have massQ : law q := ⟨fun i => div_nonneg (sub_nonneg.mpr (le_abs_self _)) pos.le,
    by dsimp only [q]; rw [←sum_div,sum_sub_distrib,sum0,sub_zero,div_self pos.ne']⟩
  have gap i : p i-q i=(2/t)*w i := by dsimp only [p,q]; ring
  have next : M p (n+1)-M q (n+1)=2/t := by
    rw [moment]; simp_rw [gap,mul_assoc,←mul_sum,dual _ le_rfl,ite_true,mul_one]
  refine ⟨⟨p,q,massP,massQ,(result p q).mpr (next.symm ▸ gap),next.symm⟩,?_⟩
  rintro z ⟨P,Q,hP,hQ,e,rfl⟩; have H := (result P Q).mp e
  have bd i : |M P (n+1)-M Q (n+1)| * |w i|≤P i+Q i := by
    rw [←abs_mul,←H]; exact abs_sub_le_iff.mpr ⟨by linarith only [hQ.1 i],by linarith only [hP.1 i]⟩
  have a := sum_le_sum (s := univ) (fun i _ => bd i); rw [←mul_sum,sum_add_distrib,hP.2,hQ.2] at a
  exact (le_abs_self _).trans ((le_div_iff₀ pos).mpr (by linarith only [a]))

end MathlibExt.Probability
