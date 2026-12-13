/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **A missing deletion-variance contrast is repairable exactly when the opposite bank is plural.**
Split finitely many named positive-weight sites into two nonempty banks, with total weight
one. Use two opposite calibration shifts: add the other bank's total weight at each left
site and subtract the left bank's total at each right site, then reverse every shift. This
pilot itself has mean zero. Compute the conditional variance after deleting each site at
both settings. Their difference cancels any additive instrument floor fixed at that site.
Multiply by the square of the surviving weight and divide by four. For centered score
perturbations with weight-times-score coordinates $a_i,b_j$ and left sum $T$, the resulting
contrasts are $(1-w_i)T-v a_i$ and $(1-z_j)T+(1-v)b_j$, where $v$ is total right weight.
If any one specified left reading is lost, the remaining contrasts distinguish all centered
perturbations from zero exactly when there are at least two right sites, irrespective of
how many left sites remain. No individual deletion mean or absolute variance level is used.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.21, p. 178, considers an integrable real-valued observation.
Proved here: the opposite-bank erasure threshold for antisymmetric deletion-variance probes.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_bank_deletion_pilot_erasure {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (w : I → ℝ) (z : J → ℝ) (missing : I) (wp : ∀ i, 0 < w i) (zp : ∀ j, 0 < z j)
    (unit : (∑ i, w i) + (∑ j, z j) = 1) :
    let v := ∑ j,z j
    (∀ (a : I → ℝ) (b : J → ℝ),(∑ i,a i)+(∑ j,b j)=0 →
      (∀ i,i≠missing → (1-w i)*(∑ k,a k)-v*a i=0) →
      (∀ j,(1-z j)*(∑ k,a k)+(1-v)*b j=0) → (∀ i,a i=0) ∧ ∀ j,b j=0) ↔
      2≤Fintype.card J := by
  classical
  intro v; let j₀ : J := Classical.choice ‹Nonempty J›
  have vp : 0<v := lt_of_lt_of_le (zp j₀) (single_le_sum (fun j _ => (zp j).le) (mem_univ j₀))
  have wl : 0<∑ i,w i := lt_of_lt_of_le (wp missing)
    (single_le_sum (fun i _ => (wp i).le) (mem_univ missing))
  have vu : v<1 := by change _+v=1 at unit; linarith
  constructor
  · intro recover; by_contra! few
    have one : Fintype.card J=1 := by have pos := Fintype.card_pos (α:=J); omega
    have eq (j : J) : j=j₀ := (Fintype.card_eq_one_iff.mp one).elim
      (fun k hk => (hk j).trans (hk j₀).symm)
    have sumJ (f : J → ℝ) : ∑ j,f j=f j₀ := by
      apply sum_eq_single j₀
      · intro j _ ne; exact (ne (eq j)).elim
      · simp
    let f := fun i => (1-w i)/v
    let a := fun i => if i=missing then 1-∑ k∈univ.erase missing,f k else f i
    have total : ∑ i,a i=1 := by
      rw [←add_sum_erase _ _ (mem_univ missing)]; dsimp only [a]; simp only [ite_true]
      have e : ∑ i∈univ.erase missing,(if i=missing then 1-∑ k∈univ.erase missing,f k else f i)=
          ∑ i∈univ.erase missing,f i := by
        apply sum_congr rfl; intro i hi; simp [ne_of_mem_erase hi]
      rw [e]; ring
    have fail := recover a (fun _ => -1) (by rw [total,sumJ]; norm_num) (by
      intro i ne; rw [total]; dsimp only [a,f]; simp only [ne,ite_false,mul_one]
      field_simp [vp.ne']; ring) (by
      intro j; rw [total,eq j]; have vz : v=z j₀ := sumJ z; rw [vz]; ring)
    exact (by norm_num : (-1:ℝ)≠0) (fail.2 j₀)
  · intro many a b center left right
    let T := ∑ i,a i
    have all : ∑ j,((1-z j)*T+(1-v)*b j)=0 := by simp only [right,sum_const_zero,T]
    rw [sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib] at all
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at all
    change ((Fintype.card J:ℝ)-v)*T+(1-v)*(∑ j,b j)=0 at all
    change T+_=0 at center
    have mul : ((Fintype.card J:ℝ)-1)*T=0 := by linear_combination all-(1-v)*center
    have two : (2:ℝ)≤Fintype.card J := by exact_mod_cast many
    have zero := (mul_eq_zero.mp mul).resolve_left (by linarith only [two])
    have b0 j : b j=0 := by
      have e:=right j; change _*T+_=0 at e; rw [zero,mul_zero,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_pos.mpr vu).ne'
    have rest i (ne : i≠missing) : a i=0 := by
      have e:=left i ne; change _*T-_=0 at e; rw [zero,mul_zero,zero_sub,neg_eq_zero] at e
      exact (mul_eq_zero.mp e).resolve_left vp.ne'
    refine ⟨fun i => ?_,b0⟩; by_cases ne : i=missing
    · subst i; change (∑ i,a i)=0 at zero
      have eq : ∑ i,a i=a missing := sum_eq_single missing (fun i _ h => rest i h) (by simp)
      linarith only [eq,zero]
    · exact rest i ne

end InformationTheory
