/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.UniversalTreeSet
import Mathlib.Tactic.NormNum

/-! # Tests for `UniversalTreeSet`

Positive nonzero tests for both `universalIncompatibility_eq` (including even $n = 4 \mapsto 3$,
odd $n = 5 \mapsto 5$, odd-binomial $n = 7 \mapsto 18$, and $n = 3 \mapsto 1$) and
`normalizedIncompatibility_pos_and_le_one` (both on a nonempty incompatible split system on
$n = 4$ taxa and on the empty split system), plus genuine negative boundary tests for both
theorems ($n = 3$ violating $U(3) = \lceil \binom{3}{1}/2 \rceil = 2$, and $S = \{\emptyset\}$
on $n = 2$ violating $0 < \mathrm{Norm}(S)$).
-/

namespace WantedExt.Biology.UniversalTreeSetWanted.Test

/-- Positive nonzero tests for `universalIncompatibility_eq`:
$U(4) = 3$, $U(5) = 5$, $U(7) = 18$, and $U(3) = 1$. -/
example :
    universalIncompatibility 4 = 3 ∧
    universalIncompatibility 5 = 5 ∧
    universalIncompatibility 7 = 18 ∧
    universalIncompatibility 3 = 1 := by
  obtain ⟨hmain, h3⟩ := universalIncompatibility_eq
  refine ⟨?_, ?_, ?_, h3⟩
  · rw [hmain 4 2 (Or.inr le_rfl) (Or.inl rfl)]
    have hc : Nat.choose 4 2 = 6 := by decide
    rw [hc]; norm_num
  · rw [hmain 5 2 (Or.inr (by omega)) (Or.inr rfl)]
    have hc : Nat.choose 5 2 = 10 := by decide
    rw [hc]; norm_num
  · rw [hmain 7 3 (Or.inr (by omega)) (Or.inr rfl)]
    have hc : Nat.choose 7 3 = 35 := by decide
    rw [hc]
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num

/-- Positive nonzero test for `normalizedIncompatibility_pos_and_le_one` on the nonempty
split system $S = \{\{0, 1\}, \{0, 2\}\}$ on $n = 4$ taxa, and on the empty split system. -/
example :
    let S : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}}
    (0 < normalizedIncompatibility 4 S ∧ normalizedIncompatibility 4 S ≤ 1) ∧
    (0 < normalizedIncompatibility 4 ∅ ∧ normalizedIncompatibility 4 ∅ ≤ 1) := by
  intro S
  refine ⟨normalizedIncompatibility_pos_and_le_one 4 S (by omega) ?_,
    normalizedIncompatibility_pos_and_le_one 4 ∅ (by omega) (by simp)⟩
  intro A hA
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA with rfl | rfl
  · exact ⟨⟨0, by simp⟩, ⟨2, by decide⟩⟩
  · exact ⟨⟨0, by simp⟩, ⟨1, by decide⟩⟩

/-- Negative boundary test 1: at $n = 3, m = 1$ (dropping only $n = 2 \lor 4 \le n$ while
keeping $n = 2m + 1$), the formula $\lceil \binom{3}{1}/2 \rceil = 2$ fails since $U(3) = 1$. -/
example : universalIncompatibility 3 ≠ ⌈((3 : ℕ).choose 1 : ℝ) / 2⌉₊ := by
  rw [universalIncompatibility_eq.2]
  have hceil : ⌈((3 : ℕ).choose 1 : ℝ) / 2⌉₊ = 2 := by
    have hc : Nat.choose 3 1 = 3 := by decide
    rw [hc, Nat.ceil_eq_iff (by norm_num)]
    norm_num
  omega

/-- Negative boundary test 2: at $n = 2$ with the improper split system $S = \{\emptyset\}$
(dropping only `∀ A ∈ S, A.Nonempty ∧ Aᶜ.Nonempty`), `normalizedIncompatibility 2 {∅} = 0`,
so the strict positivity bound $0 < \mathrm{Norm}(S)$ genuinely fails. -/
example : ¬ (0 < normalizedIncompatibility 2 {∅}) := by
  have hempty : {k : ℕ | 1 ≤ k ∧ ∃ trees : Fin k →
      MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree (Fin 2),
      ∀ A ∈ ({∅} : Finset (Finset (Fin 2))),
        ∃ i, A ∈ Cslib.Bioinformatics.Phylogenetics.Splits.edgeSplits (trees i) ∨
          Aᶜ ∈ Cslib.Bioinformatics.Phylogenetics.Splits.edgeSplits (trees i)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ trees htrees
    obtain ⟨i, hi⟩ := htrees ∅ (Finset.mem_singleton_self _)
    -- Every edge split of an unrooted binary tree is nonempty and proper
    have hsplit := Cslib.Bioinformatics.Phylogenetics.Splits.splitSet_eq_edgeSplits (trees i) 0
    rw [← hsplit] at hi
    rcases hi with h1 | h2
    · rw [Cslib.Bioinformatics.Phylogenetics.Splits.splitSet, Finset.mem_union,
        Finset.mem_image] at h1
      rcases h1 with h1 | ⟨B, hB, hBcompl⟩
      · have := MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.isBinaryHierarchy_clusterSet
          (trees i) (0 : Fin 2)
        exact absurd (this.2.1 ∅ h1).1 (by simp)
      · have hB0 := Cslib.Bioinformatics.Phylogenetics.Splits.notMem_of_mem_clusterSet
          (trees i) (0 : Fin 2) hB
        have hmem : (0 : Fin 2) ∈ Bᶜ := Finset.mem_compl.mpr hB0
        rw [hBcompl] at hmem
        exact Finset.notMem_empty 0 hmem
    · rw [Cslib.Bioinformatics.Phylogenetics.Splits.splitSet, Finset.mem_union,
        Finset.mem_image] at h2
      rcases h2 with h2 | ⟨B, hB, hBcompl⟩
      · have h0 := Cslib.Bioinformatics.Phylogenetics.Splits.notMem_of_mem_clusterSet
          (trees i) (0 : Fin 2) h2
        exact h0 (by simp)
      · have hBemp : B = ∅ := by
          have := congrArg (·ᶜ) hBcompl
          simpa using this
        have := MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.isBinaryHierarchy_clusterSet
          (trees i) (0 : Fin 2)
        exact absurd (hBemp ▸ (this.2.1 B hB).1) (by simp)
  have hmin0 : minTreesForSplitSystem 2 {∅} = 0 := by
    unfold minTreesForSplitSystem
    rw [hempty]
    simp
  simp [normalizedIncompatibility, hmin0]

end WantedExt.Biology.UniversalTreeSetWanted.Test
