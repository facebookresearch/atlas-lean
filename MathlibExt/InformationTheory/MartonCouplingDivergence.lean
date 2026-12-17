/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset

/-- **Marton's divergence minimizes a conditional mismatch cost.** For two laws $p,q$ on one
finite alphabet, choose a joint law of $X,Y$ having these respective marginals. The least
value of $E[\Pr(X\ne Y\mid Y)^2]$ is $\sum_y (q_y-p_y)_+^2/q_y$, where $u_+=\max(u,0)$
and a letter of zero $q$-mass contributes zero. There is an optimal coupling assigning
$\min(p_y,q_y)$ to each diagonal cell simultaneously.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.13, Remark 7.15, p. 151, states the infimum formula for Marton’s
divergence. Exercise I.44(a), p. 183, suggests the coupling from the proof of Theorem 7.7(b), pp.
122–123. This formalization verifies that this coupling attains the finite sum, including at
zero-mass letters.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem marton_coupling_divergence {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) :
    let couplings := {C : X → X → ℝ | (∀ x y, 0 ≤ C x y) ∧
      (∀ x, ∑ y, C x y = p x) ∧ ∀ y, ∑ x, C x y = q y}
    let cost := fun (C : X → X → ℝ) => ∑ y, q y * ((q y - C y y)/q y)^2
    let D := ∑ y, (max (q y-p y) 0)^2/q y
    (∃ C ∈ couplings, (∀ y, C y y = min (p y) (q y)) ∧ cost C = D) ∧
      IsLeast (cost '' couplings) D := by
  classical
  intro couplings cost D
  let d := fun y => min (p y) (q y)
  let a := fun x => p x-d x
  let b := fun x => q x-d x
  let t := ∑ x, a x
  have a0 x : 0 ≤ a x := sub_nonneg.mpr (min_le_left _ _)
  have b0 x : 0 ≤ b x := sub_nonneg.mpr (min_le_right _ _)
  have ts : ∑ x, b x = t := by dsimp [t,a,b]; rw [sum_sub_distrib,sum_sub_distrib,pn,qn]
  have tp : 0 ≤ t := sum_nonneg fun x _ => a0 x
  let C := fun x y => (if x=y then d x else 0)+a x*b y/t
  have zz (x) : a x*b x=0 := by rcases le_total (p x) (q x) with h | h <;> simp [a,b,d,h]
  have diag x : C x x = d x := by simp [C,zz]
  have tzero (h : t=0) x : a x = 0 ∧ b x = 0 := by
    exact ⟨(a0 x).antisymm'
      ((single_le_sum (fun i (_ : i ∈ univ) => a0 i) (mem_univ x)).trans_eq h),
      (b0 x).antisymm'
        ((single_le_sum (fun i (_ : i ∈ univ) => b0 i) (mem_univ x)).trans_eq (ts.trans h))⟩
  have mem : C ∈ couplings := by
    refine ⟨fun x y => add_nonneg (by split <;> simp [d,hp,hq])
      (div_nonneg (mul_nonneg (a0 x) (b0 y)) tp),?_,?_⟩
    · intro x; dsimp only [C]; rw [sum_add_distrib,← sum_div,← mul_sum,ts]
      simp only [sum_ite_eq,mem_univ,ite_true]
      by_cases z : t=0
      · have := (tzero z x).1; dsimp [a] at this; rw [z,div_zero,add_zero]; linarith
      · rw [mul_div_cancel_right₀ _ z]; dsimp [a]; ring
    · intro y; dsimp only [C]; rw [sum_add_distrib,← sum_div,← sum_mul]; change _ + t*b y/t = _
      simp only [sum_ite_eq',mem_univ,ite_true]; by_cases z : t=0
      · have := (tzero z y).2; dsimp [b] at this; rw [z,div_zero,add_zero]; linarith
      · rw [mul_div_cancel_left₀ _ z]; dsimp [b]; ring
  have e (x) : q x-d x = max (q x-p x) 0 := by
    rcases le_total (p x) (q x) with h | h <;> simp [d,h,sub_nonneg.mpr,sub_nonpos.mpr]
  have norm (y) (v : ℝ) : q y*(v/q y)^2 = v^2/q y := by
    by_cases h : q y=0 <;> simp [h,div_pow]; field_simp
  have optimal : cost C = D := by dsimp only [cost,D]; simp_rw [diag,e,norm]
  refine ⟨⟨C,mem,diag,optimal⟩,⟨⟨C,mem,optimal⟩,?_⟩⟩; rintro _ ⟨K,⟨k0,kr,kc⟩,rfl⟩
  apply sum_le_sum; intro y _; rw [norm,← e]
  have le : K y y ≤ d y := le_min
    ((single_le_sum (fun i (_ : i ∈ univ) => k0 y i) (mem_univ y)).trans_eq (kr y))
    ((single_le_sum (fun i (_ : i ∈ univ) => k0 i y) (mem_univ y)).trans_eq (kc y))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (b0 y) (sub_le_sub_left le _) 2) (hq y)

end InformationTheory
