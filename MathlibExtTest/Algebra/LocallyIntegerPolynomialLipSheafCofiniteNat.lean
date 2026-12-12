/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.LocallyIntegerPolynomialLipSheafCofiniteNat
import Mathlib.Tactic.NormNum

/-!
# Tests for cofinite positive-integer LIP gluing

The gluing test uses arbitrary data on two proper positive patches omitting distinct points.
Incompatible values at `1` and `3` rule out cofinite local LIP neighbourhoods. The converse is
also exercised on a proper cofinite positive domain.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 4 (`integers-2025-A41-cor-4`).
-/

open MetaMathlibExt Polynomial

namespace MathlibExtTest.Algebra.LocallyIntegerPolynomialLipSheafCofiniteNat

private def positive : Set ℤ := {n | 0 < n}
private def omitOne : Set ℤ := positive \ {1}
private def omitThree : Set ℤ := positive \ {3}

example (f : ℤ → ℤ) (h₁ : omitOne.domRestrict f ∈ lipSubring omitOne)
    (h₃ : omitThree.domRestrict f ∈ lipSubring omitThree) :
    positive.domRestrict f ∈ lipSubring positive := by
  apply (lip_sheaf_cofinite_nat positive Set.Subset.rfl (by simp [positive]) f).mp
  intro a ha
  by_cases h : a = 1
  · refine ⟨omitThree, Set.sdiff_subset, ?_, ?_, h₃⟩
    · simp [omitThree, positive, h]
    · exact (Set.finite_singleton 3).subset fun n hn =>
        Classical.byContradiction fun hne => hn.2 ⟨hn.1, hne⟩
  · refine ⟨omitOne, Set.sdiff_subset, ⟨ha, h⟩, ?_, h₁⟩
    exact (Set.finite_singleton 1).subset fun n hn =>
      Classical.byContradiction fun hne => hn.2 ⟨hn.1, hne⟩

example (f : ℤ → ℤ) (hf₁ : f 1 = 0) (hf₃ : f 3 = 1) :
    ¬ (∀ a ∈ positive, ∃ W ⊆ positive, a ∈ W ∧ (positive \ W).Finite ∧
      W.domRestrict f ∈ lipSubring W) := by
  intro hlocal
  have hf := (lip_sheaf_cofinite_nat positive Set.Subset.rfl (by simp [positive]) f).mp hlocal
  let a : positive := ⟨1, by norm_num [positive]⟩
  let b : positive := ⟨3, by norm_num [positive]⟩
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf {a, b}
  have ha : p.eval 1 = 0 := by simpa [a, Set.domRestrict, hf₁] using hp a (by simp)
  have hb : p.eval 3 = 1 := by simpa [b, Set.domRestrict, hf₃] using hp b (by simp)
  have hdiv := sub_dvd_eval_sub (3 : ℤ) 1 p
  rw [ha, hb] at hdiv
  norm_num at hdiv

example : ∀ a ∈ omitOne, ∃ W ⊆ omitOne, a ∈ W ∧ (positive \ W).Finite ∧
    W.domRestrict (fun z : ℤ => (z ^ 2 + 1 : ℤ)) ∈ lipSubring W := by
  have hfinite : (positive \ omitOne).Finite :=
    (Set.finite_singleton 1).subset fun n hn =>
      Classical.byContradiction fun hne => hn.2 ⟨hn.1, hne⟩
  apply (lip_sheaf_cofinite_nat omitOne Set.sdiff_subset hfinite
    (fun z : ℤ => (z ^ 2 + 1 : ℤ))).mpr
  exact mem_lipSubring_iff.mpr fun _ => ⟨X ^ 2 + C 1, fun _ _ => by simp [Set.domRestrict]⟩

end MathlibExtTest.Algebra.LocallyIntegerPolynomialLipSheafCofiniteNat
