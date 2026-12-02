/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

open MetaMathlibExt

private def upperRightEntries
    (T : Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ × Matrix (Fin 2) (Fin 2) ℤ) :
    ℤ × ℤ × ℤ :=
  (T.1 0 1, T.2.1 0 1, T.2.2 0 1)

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

private theorem root_triple :
    IsGenCohnTriple 0 (wideGenCohnTree 0 1 [false]).1 (wideGenCohnTree 0 1 [false]).2.1
      (wideGenCohnTree 0 1 [false]).2.2 1 2 1 :=
  cohn_at_path 1 (markov_first_left 0)

example : ∃! p : ℤ × List Bool, genCohnTree 0 p.1 p.2 = wideGenCohnTree 0 1 [false] :=
  root_triple.existsUnique_mem_genCohnTree (by decide) (by decide)

example (ℓ : ℤ) (w : List Bool) (h : genCohnTree 0 ℓ w = wideGenCohnTree 0 1 [false]) :
    (ℓ, w) = (1, []) := by
  obtain ⟨_, _, hu⟩ := root_triple.existsUnique_mem_genCohnTree (by decide) (by decide)
  exact (hu (ℓ, w) h).trans (hu (1, []) (genCohnTree_eq_wideGenCohnTree 0 1 [])).symm

private theorem markov_left_left : wideGenMarkovTree 0 [false, false] = (1, 5, 2) := by
  change wideGenMarkovTree 0 ([false] ++ [false]) = _
  rw [wideGenMarkovTree_append_singleton, markov_first_left, genMarkovVieta_false]
  decide

private theorem markov_left_right : wideGenMarkovTree 0 [false, true] = (2, 5, 1) := by
  change wideGenMarkovTree 0 ([false] ++ [true]) = _
  rw [wideGenMarkovTree_append_singleton, markov_first_left, genMarkovVieta_true]
  decide

example : upperRightEntries (wideGenCohnTree 0 1 [false, false]) = (1, 5, 2) :=
  cohn_entries_at_path 1 markov_left_left

example : upperRightEntries (wideGenCohnTree 0 1 [false, true]) = (2, 5, 1) :=
  cohn_entries_at_path 1 markov_left_right

-- Compute both directions at the asymmetric triple (1,5,2) without the reachability theorem.
private theorem left_step_calculation :
    upperRightEntries (genCohnStep 0 false (wideGenCohnTree 0 1 [false, false])) =
      (1, 13, 5) ∧ genMarkovVieta 0 false (1, 5, 2) = (1, 13, 5) := by
  have hv : genMarkovVieta 0 false (1, 5, 2) = (1, 13, 5) := by
    rw [genMarkovVieta_false]
    decide
  refine ⟨?_, hv⟩
  rw [← wideGenCohnTree_append_singleton]
  exact cohn_entries_at_path 1 (by rw [wideGenMarkovTree_append_singleton, markov_left_left, hv])

private theorem right_step_calculation :
    upperRightEntries (genCohnStep 0 true (wideGenCohnTree 0 1 [false, false])) =
      (5, 29, 2) ∧ genMarkovVieta 0 true (1, 5, 2) = (5, 29, 2) := by
  have hv : genMarkovVieta 0 true (1, 5, 2) = (5, 29, 2) := by
    rw [genMarkovVieta_true]
    decide
  refine ⟨?_, hv⟩
  rw [← wideGenCohnTree_append_singleton]
  exact cohn_entries_at_path 1 (by rw [wideGenMarkovTree_append_singleton, markov_left_left, hv])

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

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
