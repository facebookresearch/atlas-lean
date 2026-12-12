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
open Finset
open scoped BigOperators

/-- **A finite grid law is identified by its curve of asymmetric balance levels.**
At a proposed threshold $t$, record the expected deficit $(t-X)_+$ as a fraction
of the expected absolute distance to $t$. For positive masses on $0,\ldots,n+1$,
this fraction is defined at every real threshold. Its half-level occurs precisely
at the mean. Away from the mean the fraction and the mean recover the expected
excess $(X-t)_+$. Two laws with the same fraction curve agree at every atom,
even when the mean itself is a support point.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, works with positive masses on a finite space.
Identification of the score law from its asymmetric moment balance levels is proved here. -/
theorem expectile_balance_grid_inverse (n : ℕ) (p q : Fin (n + 2) → ℝ)
    (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (sp : (∑ i, p i) = 1) (sq : (∑ i, q i) = 1) :
    let U := fun (w : Fin (n+2) → ℝ) t => ∑ i,w i*max ((i.val:ℝ)-t) 0
    let L := fun (w : Fin (n+2) → ℝ) t => ∑ i,w i*max (t-(i.val:ℝ)) 0
    let mean := fun w : Fin (n+2) → ℝ => ∑ i,w i*i.val
    let tau := fun w t => L w t/(U w t+L w t)
    (∀ t,tau p t=1/2 ↔ t=mean p) ∧
      (∀ t,t≠mean p → U p t=(t-mean p)*(1-tau p t)/(2*tau p t-1)) ∧
      (tau p=tau q ↔ p=q) := by
  intro U L mean tau
  have id w (tot : (∑ i,w i)=1) t : L w t-U w t=t-mean w := by
    dsimp only [L,U,mean]; rw [←sum_sub_distrib]
    have point i : w i*max (t-(i.val:ℝ)) 0-w i*max ((i.val:ℝ)-t) 0=w i*t-w i*i.val := by
      rcases le_total t (i.val:ℝ) with le|le
      · rw [max_eq_right (sub_nonpos.mpr le),max_eq_left (sub_nonneg.mpr le)]; ring
      · rw [max_eq_left (sub_nonneg.mpr le),max_eq_right (sub_nonpos.mpr le)]; ring
    simp_rw [point]; rw [sum_sub_distrib,←sum_mul,tot,one_mul]
  have pos w (hw : ∀ i,0<w i) t : 0<U w t+L w t := by
    dsimp only [U,L]; rw [←sum_add_distrib]; apply sum_pos' (fun i _ => add_nonneg
      (mul_nonneg (hw _).le (le_max_right ..)) (mul_nonneg (hw _).le (le_max_right ..)))
    by_cases ht : 0<t
    · refine ⟨0,mem_univ _,?_⟩; simp only [Fin.val_zero,Nat.cast_zero,sub_zero,zero_sub]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (hw _).le (le_max_right ..))
        (mul_pos (hw _) (lt_max_of_lt_left ht))
    · refine ⟨Fin.last (n+1),mem_univ _,?_⟩; simp only [Fin.val_last,Nat.cast_add,Nat.cast_one]
      have e : 0<(n:ℝ)+1-t := by
        have nn : 0≤(n:ℝ) := by positivity
        linarith
      exact add_pos_of_pos_of_nonneg (mul_pos (hw _) (lt_max_of_lt_left e))
        (mul_nonneg (hw _).le (le_max_right ..))
  have half w (hw : ∀ i,0<w i) (tot : (∑ i,w i)=1) t : tau w t=1/2 ↔ t=mean w := by
    dsimp only [tau]; rw [div_eq_div_iff (pos w hw t).ne' (by norm_num : (2:ℝ)≠0)]
    constructor <;> intro h <;> linarith only [h,id w tot t]
  have formula w (hw : ∀ i,0<w i) (tot : (∑ i,w i)=1) t (ne : t≠mean w) :
      U w t=(t-mean w)*(1-tau w t)/(2*tau w t-1) := by
    have d : 2*tau w t-1≠0 := by intro e; apply ne; apply (half w hw tot t).mp; linarith only [e]
    apply (eq_div_iff d).mpr; dsimp only [tau]; rw [←id w tot t]
    field_simp [(pos w hw t).ne']; ring
  refine ⟨half p pp sp,formula p pp sp,⟨?_,fun e => e ▸ rfl⟩⟩
  intro eq
  have mu : mean p=mean q := (half q pq sq _).mp (by rw [←eq]; exact (half p pp sp _).mpr rfl)
  have cont (w : Fin (n+2) → ℝ) : Continuous (U w) := by dsimp only [U]; fun_prop
  have all : U p=U q := by
    have sub : ({mean p}ᶜ : Set ℝ) ⊆ {t | U p t=U q t} := by
      intro t ht; change t≠mean p at ht; change U p t=U q t
      rw [formula p pp sp _ ht,formula q pq sq _ (mu ▸ ht),eq,mu]
    exact funext (fun t => closure_minimal sub (isClosed_eq (cont p) (cont q))
      (dense_compl_singleton (mean p) t))
  have atom w (i : Fin (n+2)) : U w ((i.val:ℝ)-1)+U w ((i.val:ℝ)+1)-2*U w i.val=w i := by
    dsimp only [U]; rw [←sum_add_distrib,mul_sum,←sum_sub_distrib]
    have cell (j : Fin (n+2)) : w j*max ((j.val:ℝ)-(i.val-1:ℝ)) 0+
        w j*max ((j.val:ℝ)-(i.val+1:ℝ)) 0-2*(w j*max ((j.val:ℝ)-i.val) 0)=
          if j=i then w i else 0 := by
      rcases lt_trichotomy j i with h|e|h
      · have nat : j.val+1 ≤ i.val := h; have lt : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast nat
        rw [ite_eq_right h.ne,max_eq_right (by linarith : (j.val:ℝ)-(i.val-1:ℝ)≤0),
          max_eq_right (by linarith : (j.val:ℝ)-(i.val+1:ℝ)≤0),
          max_eq_right (by linarith : (j.val:ℝ)-i.val≤0)]; ring
      · subst j; simp
      · have nat : i.val+1≤j.val := h; have lt : (i.val:ℝ)+1≤j.val := by exact_mod_cast nat
        rw [ite_eq_right h.ne',max_eq_left (by linarith : 0≤(j.val:ℝ)-(i.val-1:ℝ)),
          max_eq_left (by linarith : 0≤(j.val:ℝ)-(i.val+1:ℝ)),
          max_eq_left (by linarith : 0≤(j.val:ℝ)-i.val)]; ring
    simp_rw [cell]; simp
  funext i; rw [←atom p i,all,atom]

end MathlibExt.Probability
