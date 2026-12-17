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

/-- **Mixing tests loses exactly half their mean pairwise spectral energy.**
Give each Walsh frequency a nonnegative weight, and define energy as the weighted sum of
squared coefficients. In a finite probability mixture of real cube scores, mean energy
minus the energy of the mean equals half the expected energy of the difference of two
independent draws. The gap vanishes exactly when all positive-mass scores agree on every
positively weighted frequency. Neither the frequency weights nor the masses must be strict.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.48, p. 65, which asks for convexity of nonnegatively weighted
squared Fourier coefficients under mixing two scores. The exact gap and its equality criterion
for any finite probability mixture are proved here. -/
theorem spectral_test_mixture_gap {n : ℕ} {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (total : (∑ i, p i) = 1) (w : Finset (Fin n) → ℝ) (hw : ∀ S, 0 ≤ w S)
    (f : I → BoolCube n → ℝ) :
    let E := fun h => ∑ S, w S * boolFourierCoeff n h S ^ 2
    let avg := fun x => ∑ i, p i * f i x
    (∑ i, p i * E (f i)) - E avg = (∑ i, ∑ j, p i*p j*E (fun x => f i x-f j x))/2 ∧
      E avg ≤ (∑ i, p i * E (f i)) ∧
        (E avg = (∑ i, p i * E (f i)) ↔ ∀ i, 0 < p i → ∀ j, 0 < p j → ∀ S, 0 < w S →
          boolFourierCoeff n (f i) S = boolFourierCoeff n (f j) S) := by
  intro E avg; let c i := boolFourierCoeff n (f i)
  have lin S : boolFourierCoeff n avg S=∑ i,p i*c i S := by
    rw [boolFourierCoeff_eq_sum_div_two_pow]; dsimp only [avg,c]
    simp_rw [sum_mul]; rw [sum_comm,sum_div]
    apply sum_congr rfl; intro i _; rw [boolFourierCoeff_eq_sum_div_two_pow,mul_div_assoc',mul_sum]
    congr 1; exact sum_congr rfl fun x _ => by ring
  have pair (u : I → ℝ) : (∑ i,∑ j,p i*p j*(u i-u j)^2)=
      2*((∑ i,p i*u i^2)-(∑ i,p i*u i)^2) := by
    have t i j : p i*p j*(u i-u j)^2=(p i*u i^2)*p j-(2*p i*u i)*(p j*u j)+p i*(p j*u j^2) := by
      ring
    simp_rw [t,sum_add_distrib,sum_sub_distrib, ← mul_sum,total,mul_one]
    rw [← sum_mul, ← sum_mul,total,one_mul]
    have c : (∑ x,2*p x*u x)=2*∑ x,p x*u x := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [c]; ring
  let D i j S := p i*p j*w S*(c i S-c j S)^2
  have gap : (∑ i,∑ j,p i*p j*E (fun x => f i x-f j x))=∑ S,∑ i,∑ j,D i j S := by
    dsimp only [E,D,c]; simp_rw [boolFourierCoeff_sub,mul_sum,mul_assoc]
    conv_lhs => enter [2,i]; rw [sum_comm]
    rw [sum_comm]
  have form : (∑ i,p i*E (f i))-E avg=(∑ S,∑ i,∑ j,D i j S)/2 := by
    dsimp only [E]; simp_rw [mul_sum,lin]; rw [sum_comm, ← sum_sub_distrib,sum_div]
    apply sum_congr rfl; intro S _
    have h i j : D i j S=w S*(p i*p j*(c i S-c j S)^2) := by dsimp only [D]; ring
    simp_rw [h, ← mul_sum,pair]; dsimp only [c]
    simp_rw [mul_left_comm (p _) (w S), ← mul_sum]; ring
  have nn i j S : 0≤D i j S :=
    mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hp j)) (hw S)) (sq_nonneg _)
  have pos : 0≤∑ S,∑ i,∑ j,D i j S :=
    sum_nonneg fun S _ => sum_nonneg fun i _ => sum_nonneg fun j _ => nn i j S
  refine ⟨by rwa [gap],by linarith,?_⟩; constructor
  · intro eq i hi j hj S hs; have z : (∑ S,∑ i,∑ j,D i j S)=0 := by linarith only [form,eq]
    have hS := (sum_eq_zero_iff_of_nonneg fun S _ => sum_nonneg fun i _ =>
      sum_nonneg fun j _ => nn i j S).mp z S (mem_univ S)
    have hI := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => nn i j S).mp
      hS i (mem_univ i)
    have e := (sum_eq_zero_iff_of_nonneg fun j _ => nn i j S).mp hI j (mem_univ j)
    dsimp only [D,c] at e
    exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2≠0) |>.mp
      ((mul_eq_zero.mp e).resolve_left (mul_pos (mul_pos hi hj) hs).ne'))
  · intro eq; have z i j S : D i j S=0 := by
      rcases (hp i).eq_or_lt with h|hi; · simp [D,← h]
      rcases (hp j).eq_or_lt with h|hj; · simp [D,← h]
      rcases (hw S).eq_or_lt with h|hs; · simp [D,← h]
      simp [D,c,eq i hi j hj S hs]
    simp only [z,sum_const_zero,zero_div,sub_eq_zero] at form; exact form.symm

end BooleanCube
