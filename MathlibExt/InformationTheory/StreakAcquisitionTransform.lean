/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Acquisition time for a marker made of consecutive successes.**
A Bernoulli stream has success probability $p>0$. A run of length $k>0$ completes the
marker. A failed attempt of length $i+1$ consists of $i<k$ successes and one failure;
a successful attempt has length $k$. The probability generating function of total time
is $(pz)^k/(1-F(z))$, where $F(z)$ is the defective length polynomial of failed attempts.
The mean is $(1-p^k)/((1-p)p^k)$ for $p<1$ and $k$ for $p=1$. This is also the unique
solution, at the starting state, of the remaining-time equations for partial runs.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, pp. 662–663 (independent coin tosses).
Proved here: the consecutive-success acquisition transform and mean.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem streak_acquisition_transform (p : ℝ) (hp : p ∈ Set.Ioc 0 1) (k : ℕ) :
    let F := fun z : ℝ => ∑ i ∈ range k,p^i*(1-p)*z^(i+1)
    let G := fun z : ℝ => ∑' h : ℕ,(F z)^h*(p*z)^k
    let T := (∑ i ∈ range k,p^i)/p^k
    (∀ z ∈ Set.Icc (0:ℝ) 1,G z=(p*z)^k/(1-F z)) ∧ G 1=1 ∧
      T=(if p=1 then (k:ℝ) else (1-p^k)/((1-p)*p^k)) ∧
      (∀ E : ℕ → ℝ,E k=0 → (∀ i<k,E i=1+p*E (i+1)+(1-p)*E 0) → E 0=T) ∧
      (∃ E : ℕ → ℝ,E k=0 ∧ (∀ i<k,E i=1+p*E (i+1)+(1-p)*E 0) ∧ E 0=T) := by
  intro F G T
  have pk := pow_pos hp.1 k
  have geom n : (1-p)*(∑ i ∈ range n,p^i)=1-p^n := by linarith only [geom_sum_mul p n]
  have f1 : F 1=1-p^k := by
    dsimp only [F]; simp only [one_pow,mul_one,←sum_mul]; linarith only [geom k]
  have gf z (h : z ∈ Set.Icc (0:ℝ) 1) : G z=(p*z)^k/(1-F z) := by
    have nn : 0≤F z := sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hp.1.le _) (sub_nonneg.mpr hp.2)) (pow_nonneg h.1 _)
    have cap : F z≤F 1 := by
      apply sum_le_sum; intro i _; rw [one_pow,mul_one]
      exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hp.1.le _) (sub_nonneg.mpr hp.2))
        (pow_le_one₀ h.1 h.2)
    dsimp only [G]
    rw [tsum_mul_right,tsum_geometric_of_lt_one nn (by linarith only [pk,f1,cap])]; ring
  have unique (E : ℕ → ℝ) (fin : E k=0) (rec : ∀ i<k,E i=1+p*E (i+1)+(1-p)*E 0) : E 0=T := by
    have unroll (n : ℕ) (hn : n≤k) : E 0=(1+(1-p)*E 0)*(∑ i ∈ range n,p^i)+p^n*E n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,pow_succ]; linear_combination ih (by omega)+p^n*rec n (by omega)
    have h := unroll k le_rfl; rw [fin,mul_zero,add_zero] at h
    apply (eq_div_iff pk.ne').mpr; linear_combination h+(E 0)*geom k
  have u : T=(1+(1-p)*T)*(∑ i ∈ range k,p^i) := by
    have t : T*p^k=(∑ i ∈ range k,p^i) := div_mul_cancel₀ _ pk.ne'
    linear_combination t-T*geom k
  let E := fun i : ℕ => (1+(1-p)*T)*(∑ j ∈ range (k-i),p^j)
  have init : E 0=T := by simpa only [E,Nat.sub_zero] using u.symm
  refine ⟨gf,?_,?_,unique,⟨E,by simp [E],?_,init⟩⟩
  · rw [gf 1 ⟨zero_le_one,le_rfl⟩,f1]; simp [pk.ne']
  · dsimp only [T]; split <;> rename_i h
    · subst p; simp
    · field_simp [pk.ne',sub_ne_zero.mpr (Ne.symm h)]; linarith only [geom k]
  · intro i hi; rw [init]; dsimp only [E]; rw [show k-i=k-(i+1)+1 by omega,sum_range_succ']
    simp only [pow_succ,pow_zero,←sum_mul]; ring

end InformationTheory
