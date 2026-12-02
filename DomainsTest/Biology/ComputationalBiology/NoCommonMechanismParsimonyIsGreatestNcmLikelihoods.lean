/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestNcmLikelihoods
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Tests for the joint maximum under no common mechanism

The examples cover a three-taxon unrooted star tree with two distinct two-state characters of
length one each, single-character cases with two-state and three-state characters, and the
supremum corollary of the joint maximum.
-/

public section

namespace DomainsTest.Biology.ComputationalBiology
namespace NoCommonMechanismParsimonyIsGreatestNcmLikelihoods

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

private def star : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel star.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0)))

private def starLabels (x : Fin 3) : Fin 4 := ⟨x.val + 1, by omega⟩

private theorem star_isTree : star.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨SimpleGraph.Connected.of_isUniversal (v := 0) ?_, ?_⟩
  · intro v hv
    exact ⟨hv, Or.inl rfl⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

private def starTree : UnrootedPhyloTree (Fin 3) where
  V := Fin 4
  G := star
  isTree := star_isTree
  label := starLabels
  label_injective := by
    intro x y h
    apply Fin.ext
    have he := congrArg Fin.val h
    dsimp [starLabels] at he
    omega
  degree_eq_one_iff := by
    intro v
    fin_cases v
    · have hdeg : star.degree 0 ≠ 1 := by decide
      have hmem : (0 : Fin 4) ∉ Set.range starLabels := by
        rintro ⟨x, hx⟩
        fin_cases x <;> revert hx <;> decide
      exact iff_of_false hdeg hmem
    · exact iff_of_true (by decide) ⟨0, rfl⟩
    · exact iff_of_true (by decide) ⟨1, rfl⟩
    · exact iff_of_true (by decide) ⟨2, rfl⟩
  three_le_degree := by
    intro v hv
    fin_cases v
    · decide
    · exact (hv ⟨0, rfl⟩).elim
    · exact (hv ⟨1, rfl⟩).elim
    · exact (hv ⟨2, rfl⟩).elim

private theorem star_edges (edges : Fintype star.edgeSet) :
    @SimpleGraph.edgeFinset (Fin 4) star edges = {s(0, 1), s(0, 2), s(0, 3)} := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

private def charA (x : Fin 3) : Bool := x ≠ 0

private def charB (x : Fin 3) : Bool := x ≠ 1

private theorem lengthA : charLength starTree.G starTree.label charA = 1 := by
  classical
  change charLength star starLabels charA = 1
  let σ : Fin 4 → Bool := fun v => v ≠ 1
  have hσ : IsExtension starLabels charA σ := by
    intro x
    fin_cases x <;> decide
  have hn : changeNumber starTree.G σ = 1 := by
    change changeNumber star σ = 1
    unfold changeNumber
    rw [@star_edges]
    simp [Finset.filter_insert, Finset.filter_singleton, Changed, σ]
  unfold charLength
  refine le_antisymm (csInf_le' ⟨σ, hσ, hn⟩) (le_csInf ⟨1, σ, hσ, hn⟩ ?_)
  rintro n ⟨τ, hτ, rfl⟩
  have h1 : τ 1 = false := hτ 0
  have h2 : τ 2 = true := hτ 1
  have hchange : τ 0 ≠ τ 1 ∨ τ 0 ≠ τ 2 := by
    by_contra h
    simp only [not_or, not_not] at h
    have he := h.1.symm.trans h.2
    simp [h1, h2] at he
  unfold changeNumber
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  rcases hchange with h | h
  · exact ⟨s(0, 1), Finset.mem_filter.mpr ⟨by rw [@star_edges]; simp, h⟩⟩
  · exact ⟨s(0, 2), Finset.mem_filter.mpr ⟨by rw [@star_edges]; simp, h⟩⟩

private theorem lengthB : charLength starTree.G starTree.label charB = 1 := by
  classical
  change charLength star starLabels charB = 1
  let σ : Fin 4 → Bool := fun v => v ≠ 2
  have hσ : IsExtension starLabels charB σ := by
    intro x
    fin_cases x <;> decide
  have hn : changeNumber starTree.G σ = 1 := by
    change changeNumber star σ = 1
    unfold changeNumber
    rw [@star_edges]
    simp [Finset.filter_insert, Finset.filter_singleton, Changed, σ]
  unfold charLength
  refine le_antisymm (csInf_le' ⟨σ, hσ, hn⟩) (le_csInf ⟨1, σ, hσ, hn⟩ ?_)
  rintro n ⟨τ, hτ, rfl⟩
  have h1 : τ 1 = true := hτ 0
  have h2 : τ 2 = false := hτ 1
  have hchange : τ 0 ≠ τ 1 ∨ τ 0 ≠ τ 2 := by
    by_contra h
    simp only [not_or, not_not] at h
    have he := h.1.symm.trans h.2
    simp [h1, h2] at he
  unfold changeNumber
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  rcases hchange with h | h
  · exact ⟨s(0, 1), Finset.mem_filter.mpr ⟨by rw [@star_edges]; simp, h⟩⟩
  · exact ⟨s(0, 2), Finset.mem_filter.mpr ⟨by rw [@star_edges]; simp, h⟩⟩

private theorem star_three_state_length :
    charLength starTree.G starTree.label (id : Fin 3 → Fin 3) = 2 := by
  classical
  change charLength star starLabels (id : Fin 3 → Fin 3) = 2
  let σ : Fin 4 → Fin 3 := fun v => if v = 2 then 1 else if v = 3 then 2 else 0
  have hσ : IsExtension starLabels id σ := by
    intro x
    fin_cases x <;> decide
  have hn : changeNumber starTree.G σ = 2 := by
    change changeNumber star σ = 2
    unfold changeNumber
    rw [@star_edges]
    simp only [Finset.filter_insert, Finset.filter_singleton]
    simp [Changed, σ]
  unfold charLength
  refine le_antisymm (csInf_le' ⟨σ, hσ, hn⟩) (le_csInf ⟨2, σ, hσ, hn⟩ ?_)
  rintro n ⟨τ, hτ, rfl⟩
  have h1 : τ 1 = 0 := hτ 0
  have h2 : τ 2 = 1 := hτ 1
  have h3 : τ 3 = 2 := hτ 2
  unfold changeNumber
  rw [@star_edges]
  generalize h0 : τ 0 = c
  simp only [Finset.filter_insert, Finset.filter_singleton]
  fin_cases c <;> simp [Changed, h0, h1, h2, h3]

private def twoChars : Fin 2 → Fin 3 → Bool := fun i => if i = 0 then charA else charB

private theorem twoChars_total : totalLength starTree twoChars = 2 := by
  unfold totalLength
  rw [Fin.sum_univ_two]
  have h0 : twoChars 0 = charA := by simp [twoChars]
  have h1 : twoChars 1 = charB := by simp [twoChars, show (1 : Fin 2) ≠ 0 by decide]
  rw [h0, h1, lengthA, lengthB]

private def oneChar : Fin 1 → Fin 3 → Bool := fun _ => charA

private theorem oneChar_total : totalLength starTree oneChar = 1 := by
  unfold totalLength
  rw [Fin.sum_univ_one]
  exact lengthA

private def oneChar3 : Fin 1 → Fin 3 → Fin 3 := fun _ => id

private theorem oneChar3_total : totalLength starTree oneChar3 = 2 := by
  unfold totalLength
  rw [Fin.sum_univ_one]
  exact star_three_state_length

example : IsGreatest (ncmLikelihoods starTree twoChars) (1 / 16 : ℝ) := by
  have h := isGreatest_ncmLikelihoods (S := Bool) (by decide) starTree twoChars
  convert h using 1
  norm_num [twoChars_total]

example : IsGreatest (ncmLikelihoods starTree oneChar) (1 / 4 : ℝ) := by
  have h := isGreatest_ncmLikelihoods (S := Bool) (by decide) starTree oneChar
  convert h using 1
  norm_num [oneChar_total]

example : IsGreatest (ncmLikelihoods starTree oneChar3) (1 / 27 : ℝ) := by
  have h := isGreatest_ncmLikelihoods (S := Fin 3) (by decide) starTree oneChar3
  convert h using 1
  norm_num [oneChar3_total]

example : sSup (ncmLikelihoods starTree twoChars) = 1 / 16 := by
  have h := isGreatest_ncmLikelihoods (S := Bool) (by decide) starTree twoChars
  rw [h.isLUB.csSup_eq ⟨_, h.1⟩]
  norm_num [twoChars_total]

end NoCommonMechanismParsimonyIsGreatestNcmLikelihoods
end DomainsTest.Biology.ComputationalBiology
