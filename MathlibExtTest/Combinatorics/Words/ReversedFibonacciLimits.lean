/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.ReversedFibonacciLimits
import Mathlib.Data.List.GetD

/-! # One substitution exchanges the two iccanobiF limits -/

open MetaMathlibExt

private def rule (b : Bool) : List Bool := if b then [false, true] else [true]
private abbrev step (u : List Bool) := u.flatMap rule
private abbrev approx (n : ℕ) (b : Bool) := step^[2 * n] [b]
private abbrev ab : Stream' Bool := [true, false] ++ₛ fun i ↦ !fibInf i
private abbrev ba : Stream' Bool := [false, true] ++ₛ fun i ↦ !fibInf i

private lemma expands (u : List Bool) : u.length ≤ (step u).length := by
  induction u with
  | nil => decide
  | cons b u ih => cases b <;> simp [step, rule, List.flatMap_cons] at ih ⊢ <;> omega

-- A finite observation of the source is contained in a long enough approximant;
-- its substituted image is therefore a prefix of the image of that approximant.
private lemma image_of_approximants {U : ℕ → List Bool} {src dst : Stream' Bool}
    (grows : ∀ N, ∃ k, N ≤ (U k).length)
    (source : ∀ k i, i < (U k).length → (U k).getD i false = src i)
    (target : ∀ k i, i < (step (U k)).length → (step (U k)).getD i false = dst i) :
    IsSubstitutionImage rule src dst := by
  constructor
  · intro N; exact ⟨N, by simpa using expands (List.ofFn fun j : Fin N ↦ src j)⟩
  · intro m i hi
    obtain ⟨k, hk⟩ := grows m
    have hpre : List.ofFn (fun j : Fin m ↦ src j) <+: U k := by
      apply List.prefix_iff_getElem.mpr
      refine ⟨by simpa using hk, fun j hj ↦ ?_⟩
      have hj' : j < (U k).length := lt_of_lt_of_le (by simpa using hj) hk
      simpa only [List.getElem_ofFn, List.getD_eq_getElem _ _ hj'] using (source k j hj').symm
    have hp := hpre.flatMap rule
    have hlong := lt_of_lt_of_le hi hp.length_le
    rw [← target k i hlong, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hlong]
    exact (hp.getElem hi).symm

example : IsSubstitutionImage rule ab ba ∧ IsSubstitutionImage rule ba ab := by
  obtain ⟨ha, hb, hg, _⟩ := iccanobiF_fixed_points
  have next_a (k : ℕ) : step (approx k true) = approx (k + 1) false := by
    change step (step^[2 * k] [true]) = step^[2 * (k + 1)] [false]
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply]
    exact (Function.iterate_succ_apply' step (2 * k) [true]).symm
  have next_b (k : ℕ) : step (approx k false) = approx k true := by
    change step (step^[2 * k] [false]) = step^[2 * k] [true]
    rw [← Function.iterate_succ_apply' step (2 * k) [false], Function.iterate_succ_apply]; rfl
  constructor
  · apply image_of_approximants (U := fun k ↦ approx k true) _ ha
    · intro k i hi; rw [next_a] at hi ⊢; exact hb _ _ hi
    · intro N; obtain ⟨k, h, _⟩ := hg N; exact ⟨k, h⟩
  · apply image_of_approximants (U := fun k ↦ approx k false) _ hb
    · intro k i hi; rw [next_b] at hi ⊢; exact ha _ _ hi
    · intro N; obtain ⟨k, _, h⟩ := hg N; exact ⟨k, h⟩
