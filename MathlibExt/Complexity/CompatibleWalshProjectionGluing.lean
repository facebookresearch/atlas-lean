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

/-- **Pairwise agreement on common Walsh frequencies is exactly the criterion for gluing.**
A finite family of blocks prescribes tables with no frequencies outside the respective
blocks. These are simultaneous coordinate projections of a real cube table exactly when
they agree on each common frequency. In that case there is a solution such that the solutions
are exactly the tables with its coefficients on every covered frequency, and its mean square is
strictly smaller than that of every other solution.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.28, p. 88, asks for the expansion of the projection keeping a
subset of coordinates. For an arbitrary finite family of blocks and Fourier-projected real
tables, the pairwise consistency criterion, full solution set and the solution of strictly least
mean square are proved here. -/
theorem compatible_walsh_projection_gluing {n : ℕ} (F : Finset (Finset (Fin n)))
    (g : Finset (Fin n) → BoolCube n → ℝ)
    (locality : ∀ R ∈ F, ∀ S : Finset (Fin n), ¬S⊆R → boolFourierCoeff n (g R) S=0) :
    let proj := fun (f : BoolCube n → ℝ) R x => ∑ S : Finset (Fin n),
      (if S⊆R then boolFourierCoeff n f S else 0)*cubeChi n S x
    let sol := fun f => ∀ R∈F,proj f R=g R
    let ok := ∀ R∈F,∀ T∈F,∀ S : Finset (Fin n),S⊆R → S⊆T →
      boolFourierCoeff n (g R) S=boolFourierCoeff n (g T) S
    ((∃ f,sol f) ↔ ok) ∧ (ok → ∃ f,sol f ∧
      (∀ h,sol h ↔ ∀ S : Finset (Fin n),(∃ R∈F,S⊆R) →
        boolFourierCoeff n h S=boolFourierCoeff n f S) ∧
      ∀ h,sol h → (𝔼 x,f x^2) ≤ (𝔼 x,h x^2) ∧ ((𝔼 x,f x^2)=(𝔼 x,h x^2) ↔ f=h)) := by
  classical
  intro proj sol ok
  have cf f R S : boolFourierCoeff n (proj f R) S=if S⊆R then boolFourierCoeff n f S else 0 :=
    boolFourierCoeff_sum_mul_cubeChi ..
  have iffSol f : sol f ↔ ∀ R∈F,∀ S : Finset (Fin n),S⊆R →
      boolFourierCoeff n f S=boolFourierCoeff n (g R) S := by
    constructor
    · intro h R hr S sub
      have e := congrArg (fun u => boolFourierCoeff n u S) (h R hr)
      simpa only [cf,ite_eq_left sub] using e
    · intro h R hr; apply boolFourierCoeff_injective; funext S; rw [cf]; by_cases sub : S⊆R
      · simp [sub,h R hr S sub]
      · simp [sub,locality R hr S sub]
  have nec f (h : sol f) : ok := fun R hr T ht S l r =>
    ((iffSol f).mp h R hr S l).symm.trans ((iffSol f).mp h T ht S r)
  have solve (h : ok) : ∃ f,sol f ∧
      (∀ u,sol u ↔ ∀ S : Finset (Fin n),(∃ R∈F,S⊆R) →
        boolFourierCoeff n u S=boolFourierCoeff n f S) ∧
      ∀ u,sol u → (𝔼 x,f x^2) ≤ (𝔼 x,u x^2) ∧ ((𝔼 x,f x^2)=(𝔼 x,u x^2) ↔ f=u) := by
    let C := fun S : Finset (Fin n) => ∃ R∈F,S⊆R
    let d := fun S => if c : C S then boolFourierCoeff n (g c.choose) S else 0
    let f := fun x => ∑ S,d S*cubeChi n S x
    have ff S : boolFourierCoeff n f S=d S := boolFourierCoeff_sum_mul_cubeChi ..
    have matchR R (hr : R∈F) S (sub : S⊆R) : d S=boolFourierCoeff n (g R) S := by
      have c : C S := ⟨R,hr,sub⟩; dsimp only [d]; rw [dite_eq_left c]
      exact h _ c.choose_spec.1 R hr S c.choose_spec.2 sub
    have sf : sol f := (iffSol f).mpr fun R hr S sub => (ff S).trans (matchR R hr S sub)
    have char u : sol u ↔ ∀ S,C S → boolFourierCoeff n u S=boolFourierCoeff n f S := by
      rw [iffSol]; constructor
      · rintro eq S ⟨R,hr,sub⟩; rw [eq R hr S sub,ff,matchR R hr S sub]
      · intro eq R hr S sub; rw [eq S ⟨R,hr,sub⟩,ff,matchR R hr S sub]
    refine ⟨f,sf,char,?_⟩; intro u su
    have le S : boolFourierCoeff n f S^2 ≤ boolFourierCoeff n u S^2 := by
      by_cases c : C S
      · rw [(char u).mp su S c]
      · simp [ff,d,c,sq_nonneg]
    simp only [expect_sq_eq_sum_boolFourierCoeff_sq]
    refine ⟨sum_le_sum (fun S _ => le S),⟨?_,fun e => by rw [e]⟩⟩
    intro eq; have all := (sum_eq_sum_iff_of_le (fun S (_ : S∈univ) => le S)).mp eq
    apply boolFourierCoeff_injective; funext S; by_cases c : C S
    · exact ((char u).mp su S c).symm
    · have z := all S (mem_univ _)
      simp only [ff,d,dite_eq_right c,zero_pow (by decide : 2≠0)] at z ⊢
      exact (sq_eq_zero_iff.mp z.symm).symm
  exact ⟨⟨fun ⟨f,h⟩ => nec f h,fun h => (solve h).imp fun _ s => s.1⟩,solve⟩

end BooleanCube
