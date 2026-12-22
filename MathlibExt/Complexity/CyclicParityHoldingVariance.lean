/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Even holding times minimize the variance of a periodically refreshed parity.**
At each of $k>0$ marked updates multiply the current parity by a fresh fair sign, starting
from $+1$. Record the post-update parity for $g_i$ consecutive observations before the next
mark. The cumulative score has mean zero and second moment $\sum_i g_i^2$. If the total
period is $L\ge k$ and $L=kq+r$ with $0\le r<k$, the least second moment for positive
integer holding times is $(k-r)q^2+r(q+1)^2$. Equality holds exactly when every gap is
$q$ or $q+1$. A schedule with the first $r$ gaps longer attains the bound.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.35, pp. 63–64, considers individual-coordinate noise
operators. The variance and optimal holding times of a periodic parity refresh are proved here. -/
theorem cyclic_parity_holding_variance (k L : ℕ) (hk : 0 < k) (enough : k ≤ L) :
    let S := fun i : Fin k => univ.filter (fun j : Fin k => j ≤ i)
    let T := fun (g : Fin k → ℕ) x => ∑ i,(g i:ℝ)*cubeChi k (S i) x
    let q := L/k; let r := L%k; let g₀ := fun i : Fin k => q+(if i.val<r then 1 else 0)
    let ok := fun g : Fin k → ℕ => (∀ i,0<g i) ∧ (∑ i,g i)=L
    let m : ℝ := (k-r:ℕ)*(q:ℝ)^2+(r:ℝ)*((q:ℝ)+1)^2
    ok g₀ ∧ (∀ g,(𝔼 x,T g x)=0 ∧ (𝔼 x,(T g x)^2)=∑ i,(g i:ℝ)^2) ∧
      (𝔼 x,(T g₀ x)^2)=m ∧ ∀ g,ok g → m≤(𝔼 x,(T g x)^2) ∧
        ((𝔼 x,(T g x)^2)=m ↔ ∀ i,g i=q ∨ g i=q+1) := by
  classical
  intro S T q r g₀ ok m
  have inject : Function.Injective S := by
    intro i j eq; have self z : z∈S z := by simp [S]
    have a : i∈S j := eq ▸ self i; have b : j∈S i := eq.symm ▸ self j
    exact le_antisymm (by simpa [S] using a) (by simpa [S] using b)
  have moments g : (𝔼 x,T g x)=0 ∧ (𝔼 x,(T g x)^2)=∑ i,(g i:ℝ)^2 := by
    have nonempty i : S i≠∅ := nonempty_iff_ne_empty.mp ⟨i,by simp [S]⟩
    have pn : (2:ℝ)^k≠0 := by positivity
    constructor
    · rw [expect_eq_sum_div_two_pow]; dsimp only [T]; rw [sum_comm]
      simp_rw [←mul_sum,sum_cubeChi_eq_ite,ite_eq_right (nonempty _),
        mul_zero,sum_const_zero,zero_div]
    · have ortho (i j : Fin k) : (∑ x,cubeChi k (S i) x*cubeChi k (S j) x)=
          if i=j then (2:ℝ)^k else 0 := by simp only [sum_cubeChi_mul_cubeChi_eq_ite,inject.eq_iff]
      have each x : (T g x)^2=∑ i,∑ j,(g i:ℝ)*(g j:ℝ)*(cubeChi k (S i) x*cubeChi k (S j) x) := by
        dsimp only [T]; rw [pow_two,sum_mul]; apply sum_congr rfl; intro i _
        rw [mul_sum]; apply sum_congr rfl; intro j _; ring
      rw [expect_eq_sum_div_two_pow]; simp_rw [each]; rw [sum_comm]; apply (div_eq_iff pn).mpr
      rw [sum_mul]; apply sum_congr rfl; intro i _; rw [sum_comm]; simp_rw [←mul_sum,ortho]
      simp [mul_ite,pow_two,mul_assoc]
  have rk : r<k := Nat.mod_lt L hk
  have size : q*k+r=L := by simpa [q,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div L k
  have ok₀ : ok g₀ := by
    constructor
    · intro i; have p : 0<q := Nat.div_pos enough hk; dsimp only [g₀]; omega
    · have filter : (range k).filter (fun i => i<r)=range r := by ext i; simp; omega
      dsimp only [g₀]
      rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i => if i<r then 1 else 0)]
      simp [filter,←size,mul_comm]
  have eqm : m=(2*(q:ℝ)+1)*L-k*((q:ℝ)*((q:ℝ)+1)) := by
    dsimp only [m]; rw [Nat.cast_sub rk.le]; have e : (q:ℝ)*k+r=L := by exact_mod_cast size
    linear_combination (2*(q:ℝ)+1)*e
  let gap := fun (z : ℕ) => ((z:ℝ)-q)*((z:ℝ)-q-1)
  have nn (z : ℕ) : 0≤gap z := by
    rcases le_or_gt z q with h|h
    · have le : (z:ℝ)≤q := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) (by linarith only [le])
    · have le : (q:ℝ)+1≤z := by exact_mod_cast h
      exact mul_nonneg (by linarith only [le]) (by linarith only [le])
  have zs z : gap z=0 ↔ z=q ∨ z=q+1 := by
    dsimp only [gap]; rw [mul_eq_zero]; constructor
    · rintro (h|h)
      · exact Or.inl (by exact_mod_cast sub_eq_zero.mp h)
      · exact Or.inr (by exact_mod_cast (show (z:ℝ)=(q:ℝ)+1 by linarith only [h]))
    · rintro (rfl|rfl) <;> simp
  have parts g (h : ok g) : (∑ i,(g i:ℝ)^2)-m=∑ i,gap (g i) := by
    have e : (∑ i,(g i:ℝ))=L := by exact_mod_cast h.2
    have pt i : gap (g i)=(g i:ℝ)^2-(2*q+1)*(g i:ℝ)+(q:ℝ)*(q+1) := by dsimp [gap]; ring
    rw [eqm]; simp only [pt,sum_add_distrib,sum_sub_distrib,←mul_sum,e,
      sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; ring
  have opt g (h : ok g) : m≤(𝔼 x,(T g x)^2) ∧ ((𝔼 x,(T g x)^2)=m ↔ ∀ i,g i=q ∨ g i=q+1) := by
    rw [(moments g).2]; have e := parts g h; refine ⟨?_,?_⟩
    · linarith only [e,sum_nonneg (s := univ) (fun i _ => nn (g i))]
    · rw [←sub_eq_zero,e,sum_eq_zero_iff_of_nonneg (fun i _ => nn (g i))]; simp [zs]
  exact ⟨ok₀,moments,(opt _ ok₀).2.mpr (fun i => by dsimp only [g₀]; split <;> simp),opt⟩

end BooleanCube
