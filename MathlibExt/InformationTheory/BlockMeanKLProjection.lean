/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset Real Set
universe u

/-- **KL projection with a block mean constraint reduces to one letter.**
Fix a positive reference probability vector $p$ on a finite alphabet, a real score $f$, a
positive blocklength $n$, and a set $A$ of allowed means. Consider all joint laws on words
for which the expected average score belongs to $A$. Their KL costs relative to $p^{\otimes n}$
have the same lower bounds as $nD(q\Vert p)$ over single-letter laws with mean in $A$.
Thus both minimizations have the same infimum; no independence of the competing block law
or convexity of $A$ is required. Relative entropies use natural logs.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §15.2, proof of Theorem 15.9, (15.14)–(15.16), pp. 300–301, for the
average-score projection with a half-line constraint; the finite proof permits any set of means.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem block_mean_kl_projection {X : Type u} [Fintype X] (n : ℕ)
    (hn : 0 < n) (p f : X → ℝ) (hp : ∀ x, 0 < p x) (pn : ∑ x, p x = 1) (A : Set ℝ) :
    let law := fun {I : Type u} [Fintype I] (q : I → ℝ) => (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1
    let D := fun {I : Type u} [Fintype I] (q r : I → ℝ) => ∑ i, q i * log (q i / r i)
    let prodP := fun (q : X → ℝ) (w : Fin n → X) => ∏ i, q (w i)
    law (prodP p) ∧ ∀ k : ℝ, (∀ q, law q → (∑ x, q x * f x) ∈ A → k ≤ n * D q p) ↔
      (∀ Q, law Q → ((∑ w, Q w * ∑ i, f (w i)) / n) ∈ A → k ≤ D Q (prodP p)) := by
  classical
  intro law D prodP
  have n0 : 0<(n:ℝ) := by exact_mod_cast hn
  have prob q (h : law q) : law (prodP q) := by
    refine ⟨fun w => prod_nonneg fun i _ => h.1 _,?_⟩
    dsimp only [prodP]; rw [← Fintype.prod_sum (fun (_ : Fin n) x => q x)]; simp [h.2]
  refine ⟨prob p ⟨fun x => (hp x).le,pn⟩,?_⟩; intro k
  have cross (Q : (Fin n → X) → ℝ) (r : X → ℝ) (Q0 : ∀ w, 0 ≤ Q w)
      (hr : ∀ w, 0 < Q w → ∀ i, 0 < r (w i)) :
      D Q (prodP p) - D Q (prodP r) = ∑ w, Q w * ∑ i, (log (r (w i))-log (p (w i))) := by
    dsimp only [D]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro w _
    rcases (Q0 w).eq_or_lt with h|h
    · simp [← h]
    · dsimp only [prodP]
      rw [log_div h.ne' (prod_pos fun i _ => hp _).ne',
        log_div h.ne' (prod_pos fun i _ => hr w h i).ne',log_prod (fun i _ => (hp _).ne'),
        log_prod (fun i _ => (hr w h i).ne'),sum_sub_distrib]; ring
  have term (q : X → ℝ) x (h : 0 ≤ q x) : q x * log (q x / p x) = q x*(log (q x)-log (p x)) := by
    rcases h.eq_or_lt with z|z
    · simp [← z]
    · rw [log_div z.ne' (hp _).ne']
  constructor
  · intro H Q ql feasible
    let m := fun x => (∑ w, ∑ i : Fin n, if w i=x then Q w else 0)/(n:ℝ)
    have m0 x : 0 ≤ m x := div_nonneg
      (sum_nonneg fun w _ => sum_nonneg fun i _ => by split <;> first | exact ql.1 w | rfl) n0.le
    have moment (g : X → ℝ) : (∑ x, m x*g x)*n = ∑ w, Q w*∑ i, g (w i) := by
      rw [sum_mul]
      have step x : m x*g x*n = ∑ w, ∑ i : Fin n, (if w i=x then Q w else 0)*g x := by
        dsimp only [m]; simp_rw [← sum_mul]; field_simp [n0.ne']
      simp_rw [step]; rw [sum_comm]; apply sum_congr rfl; intro w _
      rw [sum_comm,mul_sum]; apply sum_congr rfl; intro i _; simp [ite_mul]
    have norm : ∑ x, m x=1 := by
      have e := moment (fun _ => 1); simp [← sum_mul,ql.2] at e; nlinarith
    have supp w (h : 0<Q w) i : 0 < m (w i) := div_pos
      (sum_pos' (fun z _ => sum_nonneg fun j _ => by split <;> first | exact ql.1 z | rfl)
        ⟨w,mem_univ _,sum_pos' (fun j _ => by split <;> positivity)
          ⟨i,mem_univ _,by simp [h]⟩⟩) n0
    have lower := H m ⟨m0,norm⟩ (by
      rw [← moment,mul_div_cancel_right₀ _ n0.ne'] at feasible; exact feasible)
    have non : 0 ≤ D Q (prodP m) := by
      have row w : Q w-prodP m w ≤ Q w*log (Q w/prodP m w) := by
        rcases (ql.1 w).eq_or_lt with z|z
        · simp [← z,(prob m ⟨m0,norm⟩).1 w]
        · have rp : 0 < prodP m w := prod_pos fun i _ => supp w z i
          have t := log_le_sub_one_of_pos (div_pos rp z); rw [log_div rp.ne' z.ne'] at t
          rw [log_div z.ne' rp.ne']; have e := mul_le_mul_of_nonneg_left t z.le
          field_simp [z.ne'] at e; nlinarith
      have nn := sum_le_sum (s := univ) fun w _ => row w
      rw [sum_sub_distrib,ql.2,(prob m ⟨m0,norm⟩).2,sub_self] at nn; exact nn
    have gap := cross Q m ql.1 supp
    rw [← moment (fun x => log (m x)-log (p x))] at gap
    have single : D m p = ∑ x, m x*(log (m x)-log (p x)) :=
      sum_congr rfl fun x _ => term m x (m0 x)
    rw [← single] at gap; linarith
  · intro H q ql feasible
    have marg (j : Fin n) (g : X → ℝ) : (∑ w, prodP q w*g (w j)) = ∑ x, q x*g x := by
      let K := fun (i : Fin n) x => if i=j then q x*g x else q x
      have fac w : prodP q w*g (w j) = ∏ i, K i (w i) := by
        dsimp only [K,prodP]
        rw [show (∏ i, if i=j then q (w i)*g (w i) else q (w i)) =
            (∏ i, q (w i))*(∏ i, if i=j then g (w i) else 1) by
          rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _; split <;> simp_all]
        simp
      simp_rw [fac]; rw [← Fintype.prod_sum]; simp [K,ql.2]
    have M (g : X → ℝ) : (∑ w, prodP q w*∑ i, g (w i)) = n * ∑ x, q x*g x := by
      simp_rw [mul_sum]; rw [sum_comm]; simp_rw [marg]; simp [mul_sum]
    have qpos w (h : 0 < prodP q w) i : 0 < q (w i) := lt_of_le_of_ne (ql.1 _)
      (Ne.symm (fun z => h.ne' (prod_eq_zero (mem_univ i) z)))
    have e := cross (prodP q) q (prob q ql).1 qpos
    have self : D (prodP q) (prodP q)=0 := by simp [D]
    rw [self,sub_zero,M (fun x => log (q x)-log (p x))] at e
    have single : D q p = _ := sum_congr rfl fun x _ => term q x (ql.1 x)
    rw [← single] at e; rw [← e]; apply H _ (prob q ql)
    rw [M,mul_div_cancel_left₀ _ n0.ne']; exact feasible

end InformationTheory
