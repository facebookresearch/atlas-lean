/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators symmDiff

/-- **Parity-modulated stability at one interior rate determines the entire Walsh energy table.**
Before measuring stability, multiply the score by each possible parity. At fixed $0<r<1$,
the resulting table convolves the squared coefficients with $r^{|S\triangle T|}$ using an
unnormalized sum. Inverting uses the same kernel with $-r$, divided by $(1-r^2)^n$; the
result identifies individual energies, not the signs of the coefficients.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, expresses stability as a degree-weighted
coefficient sum, and Theorem 1.27, p. 30, diagonalizes convolution. The recovery of every
individual squared coefficient from all parity-modulated stability measurements at one fixed
interior correlation is proved here. -/
theorem modulated_stability_energy_recovery {n : ℕ} (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (f : BoolCube n → ℝ) :
    let H := fun T => boolNoiseStab r (fun x => f x*cubeChi n T x)
    let E := fun S => boolFourierCoeff n f S^2
    (∀ T,H T=∑ S : Finset (Fin n),r^(S ∆ T).card*E S) ∧
      ∀ S : Finset (Fin n),E S=(∑ T : Finset (Fin n),(-r)^(S ∆ T).card*H T)/(1-r^2)^n := by
  classical
  intro H E
  have chi A B x : cubeChi n A x*cubeChi n B x=cubeChi n (A ∆ B) x := by
    have all U : cubeChi n U x=∏ i,if i∈U then cubeVal (x i) else 1 := by simp [cubeChi]
    simp_rw [all]; rw [←prod_mul_distrib]; apply prod_congr rfl; intro i _
    by_cases l : i∈A <;> by_cases t : i∈B <;> simp [mem_symmDiff,l,t]
  have form T : H T=∑ S : Finset (Fin n),r^(S ∆ T).card*E S := by
    dsimp only [H]; rw [boolNoiseStab_eq_sum]
    have cf S : boolFourierCoeff n (fun x => f x*cubeChi n T x) S=
        boolFourierCoeff n f (S ∆ T) := by
      simp_rw [boolFourierCoeff_eq_expect,mul_assoc,chi,symmDiff_comm T S]
    simp_rw [cf]
    let e : Finset (Fin n) ≃ Finset (Fin n) := ⟨(· ∆ T),(· ∆ T),
      fun _ => symmDiff_symmDiff_cancel_right ..,fun _ => symmDiff_symmDiff_cancel_right ..⟩
    simpa [E,e] using e.sum_comp (fun S => r^(S ∆ T).card*E S)
  let W := fun (t : ℝ) (A B : Finset (Fin n)) i => if (i∈A) ↔ (i∈B) then 1 else t
  have factor t A B : t^(A ∆ B).card=∏ i,W t A B i := by
    dsimp only [W]; have bit i : (if (i∈A) ↔ (i∈B) then (1:ℝ) else t)=if i∈A ∆ B then t else 1 := by
      by_cases l : i∈A <;> by_cases h : i∈B <;> simp [mem_symmDiff,l,h]
    simp_rw [bit]; simp
  have conv (A B : Finset (Fin n)) : (∑ T : Finset (Fin n),(-r)^(A ∆ T).card*r^(B ∆ T).card)=
      if A=B then (1-r^2)^n else 0 := by
    simp_rw [factor,←prod_mul_distrib]; let e : BoolCube n ≃ Finset (Fin n) :=
      { toFun := fun x => univ.filter fun i => x i=true, invFun := fun A i => decide (i∈A)
        left_inv := fun x => by funext i; simp, right_inv := fun A => by ext i; simp }
    let v := fun (i : Fin n) (b : Bool) =>
      (if (i∈A) ↔ b=true then 1 else -r)*(if (i∈B) ↔ b=true then 1 else r)
    have eq x i : W (-r) A (e x) i*W r B (e x) i=v i (x i) := by simp [W,e,v]
    rw [←e.sum_comp]; simp_rw [eq,←Fintype.prod_sum]
    have bit i : (∑ b,v i b)=if (i∈A ↔ i∈B) then 1-r^2 else 0 := by
      by_cases a : i∈A <;> by_cases b : i∈B <;> simp [v,a,b] <;> ring
    simp_rw [bit]; by_cases ab : A=B
    · subst B; simp
    · obtain ⟨i,h⟩ : ∃ i,¬(i∈A ↔ i∈B) := by by_contra! h; exact ab (ext h)
      rw [ite_eq_right ab,prod_eq_zero (mem_univ i) (ite_eq_right h)]
  refine ⟨form,?_⟩; intro S; simp_rw [form,mul_sum,←mul_assoc]; rw [sum_comm]
  simp_rw [←sum_mul,conv,ite_mul,zero_mul]; simp
  have pos : 0<1-r^2 := by nlinarith only [mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0<1+r)]
  field_simp [(pow_pos pos n).ne']

end BooleanCube
