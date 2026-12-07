/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

open MetaMathlibExt

private theorem classical_correction : genCohnS 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [genCohnS_apply]

private theorem classical_root : genCohnTree 0 1 [] =
    (!![(1 : ℤ), 1; 1, 2], !![3, 2; 4, 3], !![2, 1; 1, 1]) := by
  rw [genCohnTree_foldl, classical_correction]
  decide

private theorem root_triple :
    IsGenCohnTriple 0 !![(1 : ℤ), 1; 1, 2] !![3, 2; 4, 3] !![2, 1; 1, 1] 1 2 1 := by
  simpa only [classical_root] using genCohnTree_nil_isGenCohnTriple 0 1

example : ∃! p : ℤ × List Bool,
    genCohnTree 0 p.1 p.2 = (!![(1 : ℤ), 1; 1, 2], !![3, 2; 4, 3], !![2, 1; 1, 1]) :=
  IsGenCohnTriple.existsUnique_mem_genCohnTree root_triple (by decide) (by decide)

example (ℓ : ℤ) (w : List Bool)
    (h : genCohnTree 0 ℓ w = (!![(1 : ℤ), 1; 1, 2], !![3, 2; 4, 3], !![2, 1; 1, 1])) :
    (ℓ, w) = (1, []) := by
  obtain ⟨_, _, hu⟩ :=
    IsGenCohnTriple.existsUnique_mem_genCohnTree root_triple (by decide) (by decide)
  exact (hu (ℓ, w) h).trans (hu (1, []) classical_root).symm

private theorem classical_left : genCohnTree 0 1 [false] =
    (!![(1 : ℤ), 1; 1, 2], !![7, 5; 11, 8], !![3, 2; 4, 3]) := by
  rw [genCohnTree_foldl, List.foldl_cons, List.foldl_nil, genCohnStep_false, classical_correction]
  decide

private theorem classical_right : genCohnTree 0 1 [true] =
    (!![(3 : ℤ), 2; 4, 3], !![8, 5; 11, 7], !![2, 1; 1, 1]) := by
  rw [genCohnTree_foldl, List.foldl_cons, List.foldl_nil, genCohnStep_true, classical_correction]
  decide

private def upperRightEntries
    (T : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    ℤ × ℤ × ℤ :=
  (T.1 0 1, T.2.1 0 1, T.2.2 0 1)

-- The root and its two children have upper-right entries (1,2,1), (1,5,2) and (2,5,1).
example : upperRightEntries (genCohnTree 0 1 []) = (1, 2, 1) := by rw [classical_root]; decide
example : upperRightEntries (genCohnTree 0 1 [false]) = (1, 5, 2) := by rw [classical_left]; decide
example : upperRightEntries (genCohnTree 0 1 [true]) = (2, 5, 1) := by rw [classical_right]; decide

-- The children have the same upper-right entry, but different middle matrices. Their indices
-- are 7/5 and 8/5; the root has index 3/2. This checks both sides of the interval split.
example :
    (let index (w : List Bool) : ℚ :=
      let M := (genCohnTree 0 1 w).2.1
      (M 0 0 : ℚ) / (M 0 1 : ℚ)
     index [false] = 7 / 5 ∧ index [] = 3 / 2 ∧ index [true] = 8 / 5) := by
  dsimp only
  rw [classical_left, classical_root, classical_right]
  norm_num

example (w : List Bool) (h : (genCohnTree 0 1 w).2.1 = !![7, 5; 11, 8]) : w = [false] :=
  genCohnTree_snd_injective 0 1 (h.trans (congrArg (fun T => T.2.1) classical_left).symm)

-- Compute the matrix and numerical moves independently on the asymmetric triple $(1,5,2)$.
private theorem left_step_calculation :
    upperRightEntries (genCohnStep 0 false (genCohnTree 0 1 [false])) = (1, 13, 5) ∧
      genMarkovVieta 0 false (1, 5, 2) = (1, 13, 5) := by
  rw [classical_left, genCohnStep_false, classical_correction, genMarkovVieta_false]
  decide

private theorem right_step_calculation :
    upperRightEntries (genCohnStep 0 true (genCohnTree 0 1 [false])) = (5, 29, 2) ∧
      genMarkovVieta 0 true (1, 5, 2) = (5, 29, 2) := by
  rw [classical_left, genCohnStep_true, classical_correction, genMarkovVieta_true]
  decide

-- A client needs only the numerical triple to get a matrix lift.
example : ∃ P Q R w, IsGenCohnTriple 0 P Q R 1 1 1 ∧
    (let T := genCohnPath 0 (P, Q, R) w
     IsGenCohnTriple 0 T.1 T.2.1 T.2.2 1 1 1) :=
  cohnTriple_reachable.1 1 1 1 (isGenMarkovTriple_one_one_one 0) le_rfl le_rfl

-- Lift the numerical triple, then use both Vieta directions on the certified endpoint.
example : ∃ P Q R w, IsGenCohnTriple 0 P Q R 1 1 1 ∧
    (let T := genCohnPath 0 (P, Q, R) w
     IsGenCohnTriple 0 T.1 T.2.1 T.2.2 1 5 2 ∧
       upperRightEntries (genCohnStep 0 false T) = (1, 13, 5) ∧
       upperRightEntries (genCohnStep 0 true T) = (5, 29, 2)) := by
  have hMarkov : IsGenMarkovTriple 0 1 5 2 := by norm_num [isGenMarkovTriple_iff]
  obtain ⟨P, Q, R, w, hRoot, hLift⟩ := cohnTriple_reachable.1 1 5 2 hMarkov (by decide) (by decide)
  let T := genCohnPath 0 (P, Q, R) w
  have hEntries (d : Bool) :
      upperRightEntries (genCohnStep 0 d T) =
        (↑(genMarkovVieta 0 d (1, 5, 2)).1, ↑(genMarkovVieta 0 d (1, 5, 2)).2.1,
          ↑(genMarkovVieta 0 d (1, 5, 2)).2.2) := by
    obtain ⟨h₁, h₂, h₃⟩ := cohnTriple_reachable.2 T.1 T.2.1 T.2.2 1 5 2 d hLift
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  refine ⟨P, Q, R, w, hRoot, hLift, ?_, ?_⟩
  · rw [hEntries false, left_step_calculation.2]
    decide
  · rw [hEntries true, right_step_calculation.2]
    decide

private theorem cohn_at_path {k : ℕ} (ℓ : ℤ) {w : List Bool} {a b c : ℕ}
    (hw : wideGenMarkovTree k w = (a, b, c)) :
    IsGenCohnTriple k (wideGenCohnTree k ℓ w).1 (wideGenCohnTree k ℓ w).2.1
      (wideGenCohnTree k ℓ w).2.2 a b c := by
  simpa only [hw] using (wideGenCohnTree_isGenCohnTriple k ℓ).1 w

private theorem cohn_entries_at_path {k : ℕ} (ℓ : ℤ) {w : List Bool} {a b c : ℕ}
    (hw : wideGenMarkovTree k w = (a, b, c)) :
    upperRightEntries (wideGenCohnTree k ℓ w) = (↑a, ↑b, ↑c) := by
  obtain ⟨hp, hq, hr⟩ := (cohn_at_path ℓ hw).upper_right_entries
  exact Prod.ext hp (Prod.ext hq hr)

private theorem markov_first_left (k : ℕ) : wideGenMarkovTree k [false] = (1, k + 2, 1) := by
  rw [← List.nil_append [false], wideGenMarkovTree_append_singleton, wideGenMarkovTree_nil,
    genMarkovVieta_false]
  simp only [one_pow, mul_one, Nat.div_one, Prod.mk.injEq, true_and, and_true]
  omega

-- At k = 1 the tied root has entries (1,1,1) and its left child has entries (1,3,1).
example : upperRightEntries (wideGenCohnTree 1 0 []) = (1, 1, 1) :=
  cohn_entries_at_path 0 (wideGenMarkovTree_nil 1)

example : upperRightEntries (wideGenCohnTree 1 0 [false]) = (1, 3, 1) :=
  cohn_entries_at_path 0 (markov_first_left 1)

-- Independently check the left-child matrix formula at this root.
example : wideGenCohnTree 1 0 [false] =
    (genCohnP1 1 0, genCohnP1 1 0 * genCohnQ1 1 0 - genCohnS 1, genCohnQ1 1 0) := by
  rw [← List.nil_append [false], wideGenCohnTree_append_singleton, wideGenCohnTree_nil,
    genCohnStep_false]

-- Clients use both the tied and the strict branches with the certified vertices.
example : ∃ ℓ w, wideGenCohnTree 1 ℓ w = wideGenCohnTree 1 0 [] :=
  (cohn_at_path 0 (wideGenMarkovTree_nil 1)).mem_wideGenCohnTree le_rfl le_rfl

example : ∃ ℓ w, wideGenCohnTree 1 ℓ w = wideGenCohnTree 1 0 [false] :=
  (cohn_at_path 0 (markov_first_left 1)).mem_wideGenCohnTree (by decide) (by decide)

-- The wide root and its right child have different middle matrices: their (1,2)-entries
-- are 1 and 3, computed from the corresponding Markov vertices.
example : (wideGenCohnTree 1 0 []).2.1 ≠ (wideGenCohnTree 1 0 [true]).2.1 := by
  have hmarkov : wideGenMarkovTree 1 [true] = (1, 3, 1) := by
    rw [← List.nil_append [true], wideGenMarkovTree_append_singleton, wideGenMarkovTree_nil,
      genMarkovVieta_true]
    decide
  intro h
  have hroot := (cohn_at_path 0 (wideGenMarkovTree_nil 1)).upper_right_entries.2.1
  have hchild := (cohn_at_path 0 hmarkov).upper_right_entries.2.1
  rw [h, hchild] at hroot
  norm_num at hroot

-- These two paths have the same first step and equal middle (1,2)-entries, but the
-- concrete middle matrices computed above differ (already in their (1,1)-entries).
example : (wideGenCohnTree 0 1 [false, false]).2.1 ≠
    (wideGenCohnTree 0 1 [false, true]).2.1 := by
  rw [← genCohnTree_eq_wideGenCohnTree 0 1 [false],
    ← genCohnTree_eq_wideGenCohnTree 0 1 [true], classical_left, classical_right]
  decide

example (w : List Bool) (h : (wideGenCohnTree 1 0 w).2.1 = (wideGenCohnTree 1 0 []).2.1) :
    w = [] :=
  wideGenCohnTree_snd_injective 1 0 h

-- Exhaust the endpoint pairs up to the first nontrivial maximum. This uses the Markov
-- equation, not the characteristic-number theorem or a Cohn-tree calculation.
example : ∀ a c : Fin 6, IsGenMarkovTriple 0 5 a.val c.val ↔
    (a.val = 1 ∧ c.val = 2) ∨ (a.val = 2 ∧ c.val = 1) := by
  simp only [isGenMarkovTriple_iff]
  decide

-- At x = 2, the two orders use opposite signs, and neither order satisfies the other sign.
example : ((5 : ℤ) ∣ 1 * 2 - 2) ∧ ¬ ((5 : ℤ) ∣ 1 * 2 + 2) ∧
    ¬ ((5 : ℤ) ∣ 2 * 2 - 1) ∧ ((5 : ℤ) ∣ 2 * 2 + 1) := by decide

example : (1 = (2 : ℕ) ∧ 2 = 1) ∨ (1 = 1 ∧ 2 = 2) :=
  markov_eq_of_characteristic_number_eq (m := 5) (x := 2) (by decide)
    (by norm_num [isGenMarkovTriple_iff]) (by norm_num [isGenMarkovTriple_iff])
    (by decide) (by decide) (by decide) (Or.inl (by decide)) (Or.inr (by decide))

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
