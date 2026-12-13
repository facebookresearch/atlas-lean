/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.GridDifferenceRigidity
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.Real.Irrational

open Set Finset Function Polynomial

-- Jiří Lebl, Basic Analysis I, v6.3, §4.3, Exercise 4.3.2, p. 174. At any real center the
-- ordinary Taylor expansion through the polynomial's degree recovers its values everywhere.
example (P : ℝ[X]) (a x : ℝ) : P.eval x = ∑ j ∈ Finset.range (P.natDegree + 1),
    iteratedDeriv j P.eval a / j.factorial * (x - a)^j := by
  have hd (j : ℕ) : iteratedDeriv j P.eval = (derivative^[j] P).eval := by
    have h : Semiconj (fun R : ℝ[X] ↦ R.eval) derivative deriv :=
      fun R ↦ funext fun y ↦ (R.deriv (x := y)).symm
    rw [iteratedDeriv_eq_iterate]; exact (h.iterate_right j P).symm
  have ht := (taylor a P).eval_eq_sum_range' (n := P.natDegree + 1)
    (by rw [natDegree_taylor]; omega) (x-a)
  rw [taylor_eval_sub] at ht; rw [ht]; apply sum_congr rfl; intro j _
  rw [taylor_coeff, hd, ← factorial_smul_hasseDeriv, LinearMap.smul_apply]
  dsimp only; rw [eval_smul, nsmul_eq_mul]; field_simp

private lemma dyadic_pos : ∀ q ∈ Set.range (fun j : ℕ => 2 ^ j), 0 < q := by
  rintro _ ⟨j, rfl⟩; positivity

private lemma dyadic_unbounded : ¬ BddAbove (Set.range (fun j : ℕ => 2 ^ j)) :=
  not_bddAbove_iff.mpr fun k => ⟨2 ^ k, mem_range_self k, Nat.lt_two_pow_self⟩

-- Vanishing second differences on each dyadic grid force a single affine law.
example {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (h : ∀ j : ℕ, (fwdDiff 1)^[2] (fun k : ℕ => f ((k : ℝ) / (2 : ℝ)^j)) = 0) :
    ∃ a b : ℝ, ∀ x ∈ Ici (0 : ℝ), f x = a*x+b := by
  obtain ⟨P, hp, he⟩ := (Real.exists_polynomial_iff_grid_differences dyadic_pos dyadic_unbounded
    hf 1).mpr (by rintro _ ⟨j, rfl⟩; simpa using h j)
  refine ⟨P.coeff 1, P.coeff 0, fun x hx => ?_⟩
  have hP := congrArg (Polynomial.eval x) (eq_X_add_C_of_natDegree_le_one hp)
  simpa [he x hx] using hP

-- In the other direction, third differences annihilate the quadratic on every such grid.
example (q : ℕ) (hq : q ∈ Set.range (fun j : ℕ => 2 ^ j)) :
    (fwdDiff 1)^[3] (fun k : ℕ => (k / (q : ℝ))^2) = 0 := by
  apply ((Real.exists_polynomial_iff_grid_differences dyadic_pos dyadic_unbounded
    (f := fun x => x^2) (continuous_id.pow 2).continuousOn 2).mp ?_) q hq
  exact ⟨X^2, by simp, by simp⟩

-- A continuous nonpolynomial can be indistinguishable from zero at every node, hence pass
-- differences of every positive order, if the denominators are bounded.
example : ∃ f : ℝ → ℝ, Continuous f ∧ (∀ q ∈ ({2, 3} : Set ℕ), ∀ d : ℕ,
    (fwdDiff 1)^[d + 1] (fun k : ℕ => f ((k : ℝ) / q)) = 0) ∧
    ¬ ∃ P : ℝ[X], ∀ x ∈ Ici (0 : ℝ), P.eval x = f x := by
  obtain ⟨f, hf, hz, hP⟩ := Real.exists_nonpolynomial_zero_on_bounded_grids
    (D := {2, 3}) (by simp) ((Set.finite_singleton (3 : ℕ)).insert 2).bddAbove
  refine ⟨f, hf, fun q hq d => ?_, hP⟩
  have hh : (fun k : ℕ => f ((k : ℝ)/q)) = 0 := funext (hz q hq)
  funext k; rw [hh, fwdDiff_iter_eq_sum_shift]; simp

-- Without continuity even *all* reciprocal-integer grids miss the spike at √2.
example : let f (x : ℝ) := if x = Real.sqrt 2 then (1 : ℝ) else 0
    (∀ k q : ℕ, f (k / (q : ℝ)) = 0) ∧ ¬ ∃ P : ℝ[X], ∀ x ∈ Ici (0 : ℝ), P.eval x = f x := by
  intro f
  have hrat (k q : ℕ) : (k : ℝ) / q ≠ Real.sqrt 2 := by
    intro he; apply irrational_sqrt_two; exact ⟨(k : ℚ)/q, by push_cast; exact he⟩
  refine ⟨fun k q => by simp [f, hrat k q], ?_⟩
  rintro ⟨P, hP⟩
  have hz : P = 0 := by
    apply P.eq_zero_of_infinite_isRoot
    apply (infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨k, rfl⟩; change P.eval (k : ℝ) = 0
    have hn := hrat k 1; simp at hn; simp [hP _ (Nat.cast_nonneg k), f, hn]
  have he := hP (Real.sqrt 2) (Real.sqrt_nonneg _); simp [hz, f] at he
