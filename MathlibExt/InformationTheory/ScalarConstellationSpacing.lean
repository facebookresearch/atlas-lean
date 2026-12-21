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

namespace InformationTheory
open Finset

/-- **Least average energy of a scalar constellation with prescribed spacings.**
Levels indexed in increasing order have positive probabilities. A template specifies
nondecreasing reference levels; a feasible constellation has at least each reference
spacing. The unique placement of least weighted squared energy is the template translated
to weighted mean zero. The excess energy is its squared displacement from that placement
plus a nonnegative sum over pairs of indices. Both unequal spacing and nonuniform symbol
probabilities are allowed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, p. 459 (pulse-amplitude constellation).
Proved here: the prescribed-spacing energy minimum and exact excess.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem scalar_constellation_spacing {n : ℕ} (p y : Fin n → ℝ) (hp : ∀ i, 0 < p i)
    (norm : ∑ i, p i = 1) (order : Monotone y) :
    let avg := ∑ i,p i*y i
    let z := fun i => y i-avg
    let P := fun x : Fin n → ℝ => ∑ i,p i*(x i)^2
    let ok := fun x : Fin n → ℝ => ∀ i j, i ≤ j → y j-y i ≤ x j-x i
    IsLeast {v | ∃ x, ok x ∧ P x=v} (P z) ∧ ∀ x,ok x →
      (let h := fun i => x i-z i
       P x-P z = (∑ i,p i*(h i)^2) +
         ∑ i, ∑ j,p i*p j*(y i-y j)*(h i-h j)) ∧
      (let h := fun i => x i-z i
       0 ≤ ∑ i, ∑ j,p i*p j*(y i-y j)*(h i-h j)) ∧
      (P x=P z ↔ x=z) := by
  intro avg z P ok
  have cert (x : Fin n → ℝ) (good : ok x) :
      (let h := fun i => x i-z i
       P x-P z=(∑ i,p i*(h i)^2)+∑ i,∑ j,p i*p j*(y i-y j)*(h i-h j)) ∧
      (let h := fun i => x i-z i
       0 ≤ ∑ i,∑ j,p i*p j*(y i-y j)*(h i-h j)) ∧
      P z ≤ P x ∧ (P x=P z ↔ x=z) := by
    let h := fun i => x i-z i
    have inc : Monotone h := by intro i j le; dsimp only [h,z]; linarith only [good i j le]
    have pair i j : 0 ≤ p i*p j*(y i-y j)*(h i-h j) := by
      rw [mul_assoc]; apply mul_nonneg (mul_nonneg (hp i).le (hp j).le)
      rcases le_total i j with le|le
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (order le)) (sub_nonpos.mpr (inc le))
      · exact mul_nonneg (sub_nonneg.mpr (order le)) (sub_nonneg.mpr (inc le))
    have expand i j : p i*p j*(y i-y j)*(h i-h j) =
        p i*y i*h i*p j-(p i*y i)*(p j*h j)-(p i*h i)*(p j*y j)+p i*(p j*y j*h j) := by ring
    have cross : (∑ i,∑ j,p i*p j*(y i-y j)*(h i-h j)) = 2*(∑ i,p i*z i*h i) := by
      simp_rw [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,norm,mul_one]
      rw [←sum_mul,←sum_mul,←sum_mul,norm,one_mul]
      have d i : p i*z i*h i = p i*y i*h i-(p i*h i)*avg := by dsimp [z]; ring
      simp_rw [d]; rw [sum_sub_distrib,←sum_mul]; dsimp only [avg]; ring
    have en : P x-P z = (∑ i,p i*(h i)^2)+(∑ i,∑ j,p i*p j*(y i-y j)*(h i-h j)) := by
      rw [cross,mul_sum,←sum_add_distrib]; dsimp only [P]; rw [←sum_sub_distrib]
      exact sum_congr rfl fun i _ => by dsimp [h]; ring
    have nn i : 0 ≤ p i*(h i)^2 := mul_nonneg (hp i).le (sq_nonneg _)
    have u := sum_nonneg (s:=univ) fun i _ => nn i
    have v := sum_nonneg (s:=univ) fun i _ => sum_nonneg (s:=univ) fun j _ => pair i j
    refine ⟨en,v,by linarith only [u,v,en],⟨?_,fun e => e ▸ rfl⟩⟩
    intro eq; have zero : ∑ i,p i*(h i)^2=0 := by linarith only [eq,u,v,en]
    funext i; have g := (sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp zero i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp g).resolve_left (hp i).ne'))
  have gok : ok z := by intro i j _; dsimp only [z]; linarith
  refine ⟨⟨⟨z,gok,rfl⟩,?_⟩,fun x h => ⟨(cert x h).1,(cert x h).2.1,(cert x h).2.2.2⟩⟩
  rintro _ ⟨x,h,rfl⟩; exact (cert x h).2.2.1

end InformationTheory
