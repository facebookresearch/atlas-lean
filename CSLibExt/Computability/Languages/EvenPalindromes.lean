/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.MyhillNerode
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Even-length palindromes are not regular
-/

@[expose] public section

namespace Cslib.Language

/-- **Even-length palindromes are not regular.** Over an alphabet $\Sigma$ with at least two
distinct symbols, no finite automaton recognizes precisely the words $ww^R$, where $w$ is any
word and $w^R$ is its reversal. The empty word belongs to this language.

Source: J. Erickson, *Models of Computation* (2018), Lecture 3, §3.8.2, Lemma 3.7, p. 15,
for the finite-alphabet case. The extension to infinite alphabets is derived here.
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf> -/
theorem not_isRegular_evenPalindromes (α : Type*) [Nontrivial α] :
    ¬ _root_.Language.IsRegular {s | ∃ w : List α, s = w ++ w.reverse} := by
  classical
  intro h
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let L : Language α := {s | ∃ w : List α, s = w ++ w.reverse}
  let u (n : ℕ) := List.replicate n a ++ [b]
  change L.IsRegular at h
  have : Finite (Set.range L.leftQuotient) := h.finite_range_leftQuotient
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨L.leftQuotient (u n), u n, rfl⟩ : Set.range L.leftQuotient))
  have hmem : (u i).reverse ∈ L.leftQuotient (u i) := ⟨u i, rfl⟩
  rw [show L.leftQuotient (u i) = L.leftQuotient (u j) from congrArg Subtype.val heq] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hsym : u j ++ (u i).reverse = u i ++ (u j).reverse := by
    have hr := congrArg List.reverse hw
    simp only [List.reverse_append, List.reverse_reverse] at hr
    exact hw.trans hr.symm
  -- The first occurrence of b determines the length of the initial run of a's.
  have first (n : ℕ) (tail : List α) : (u n ++ tail).idxOf b = n := by
    have hb : b ∉ List.replicate n a := by simp [hab.symm]
    simp [u, List.append_assoc, List.idxOf_append_of_notMem hb]
  exact hij (by simpa only [first] using (congrArg (List.idxOf b) hsym).symm)

end Cslib.Language
