/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Complex.TwoCirclePolynomialModuli
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum

open Polynomial Complex

-- Jiří Lebl, Basic Analysis II, v6.3, §11.5, Exercise 11.5.4, p. 171: a nonzero rational
-- function has finitely many zeros and singularities, and a nonzero polynomial has at most
-- its degree many distinct roots. The hint is induction after translating a root to zero;
-- here the library's polynomial root bound supplies that step.
example (P Q : ℂ[X]) (hp : P ≠ 0) (hq : Q ≠ 0) :
    {z : ℂ | Q.eval z ≠ 0 ∧ P.eval z / Q.eval z = 0}.Finite ∧
    {z : ℂ | Q.eval z = 0}.Finite ∧ ∀ s : Finset ℂ, (∀ z ∈ s, P.eval z = 0) →
      s.card ≤ P.natDegree := by
  refine ⟨P.finite_setOfPred_isRoot hp |>.subset (fun z hz => ?_), finite_setOfPred_isRoot hq, ?_⟩
  · exact (div_eq_zero_iff.mp hz.2).resolve_right hz.1
  · intro s hs; apply card_le_degree_of_subset_roots
    intro z hz; exact (mem_roots hp).mpr (hs z hz)

-- A normalizing value fixes the global phase for affine polynomials. Use three distinct
-- nodes on each circle; their angular positions need not differ between circles.
example (P Q : ℂ[X]) (hp : P.natDegree ≤ 1) (hq : Q.natDegree ≤ 1)
    (hp₀ : P.eval 0 = 1) (hq₀ : Q.eval 0 = 1)
    (h₁ : ∀ z ∈ ({1, -1, I} : Finset ℂ), ‖P.eval z‖ = ‖Q.eval z‖)
    (h₂ : ∀ z ∈ ({2, -2, 2 * I} : Finset ℂ), ‖P.eval z‖ = ‖Q.eval z‖) : P = Q := by
  classical
  have hI (t : ℝ) : (t : ℂ) ≠ I := by intro h; have := congrArg im h; norm_num at this
  have h₂I (t : ℝ) : (t : ℂ) ≠ 2 * I := by intro h; have := congrArg im h; norm_num at this
  have hn : (1 : ℂ) ≠ I := by exact_mod_cast hI 1
  have hn' : (-1 : ℂ) ≠ I := by exact_mod_cast hI (-1)
  have hm : (2 : ℂ) ≠ 2 * I := by exact_mod_cast h₂I 2
  have hm' : (-2 : ℂ) ≠ 2 * I := by exact_mod_cast h₂I (-2)
  obtain ⟨c, _, hc⟩ := (norm_samples_two_circles_iff hp hq (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) {1, -1, I} {2, -2, 2 * I}
    (by norm_num [hn, hn']) (by norm_num [hm, hm'])
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> norm_num)
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> norm_num)).mp ⟨h₁, h₂⟩
  have he := congrArg (eval (0 : ℂ)) hc
  simp only [hp₀, hq₀, eval_mul, eval_C, mul_one] at he
  simpa [← he] using hc

-- On just one circle even infinitely many samples cannot distinguish z from 1.
example : (∀ z : ℂ, ‖z‖ = 1 → ‖(X : ℂ[X]).eval z‖ = ‖(1 : ℂ[X]).eval z‖) ∧
    ¬ ∃ c : ℂ, X = C c * (1 : ℂ[X]) := by
  constructor
  · simp
  · rintro ⟨c, h⟩; have := congrArg natDegree h; simp at this

-- The reverse implication permits a nonreal phase.
example (Q : ℂ[X]) (A B : Finset ℂ) {d : ℕ} (hq : Q.natDegree ≤ d)
    (hA : 2 * d < A.card) (hB : 2 * d < B.card) (h₁ : ∀ z ∈ A, ‖z‖ = 1)
    (h₂ : ∀ z ∈ B, ‖z‖ = 2) : ∀ z ∈ A, ‖(C I * Q).eval z‖ = ‖Q.eval z‖ := by
  exact ((norm_samples_two_circles_iff (P := C I * Q) (by simpa [natDegree_C_mul I_ne_zero]) hq
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) A B hA hB h₁ h₂).mpr
    ⟨I, norm_I, rfl⟩).1

-- At degree 2 there can be four ambiguous samples on every circle with the *same* pair.
example : ∃ P Q : ℂ[X], P.natDegree = 2 ∧ Q.natDegree = 2 ∧ (¬ ∃ c : ℂ, P = C c * Q) ∧
    ∀ r > (0 : ℝ), ∃ S : Finset ℂ, S.card = 4 ∧ ∀ z ∈ S, ‖z‖ = r ∧ ‖P.eval z‖ = ‖Q.eval z‖ :=
  exists_nonproportional_eq_norm_on_circles 2 (by decide)
