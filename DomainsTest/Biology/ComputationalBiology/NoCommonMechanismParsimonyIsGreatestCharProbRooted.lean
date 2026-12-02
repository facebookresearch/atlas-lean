/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbRooted
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tests for maximum character probability on rooted trees

The examples cover an unlabelled degree-two root and a labelled leaf root, with constant and
nonconstant two-state characters, and a three-state character of length two.
-/

public section

namespace DomainsTest.Biology.ComputationalBiology
namespace NoCommonMechanismParsimonyIsGreatestCharProbRooted

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

private def pathLabels (x : Fin 2) : Fin 3 := if x = 0 then 0 else 2

private def pathTree : RootedPhyloTree (Fin 2) where
  V := Fin 3
  G := SimpleGraph.pathGraph 3
  isTree := SimpleGraph.isTree_pathGraph_add_one 2
  label := pathLabels
  root := 1
  label_injective := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [pathLabels]
  degree_label := by
    intro x
    fin_cases x <;> decide
  three_le_degree := by
    intro v hv hroot
    fin_cases v
    · exact (hv ⟨0, rfl⟩).elim
    · exact (hroot rfl).elim
    · exact (hv ⟨1, rfl⟩).elim
  two_le_degree_root := by
    intro _
    decide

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

private def starTree : RootedPhyloTree (Fin 3) where
  V := Fin 4
  G := star
  isTree := star_isTree
  label := starLabels
  root := 1
  label_injective := by
    intro x y h
    apply Fin.ext
    have he := congrArg Fin.val h
    dsimp [starLabels] at he
    omega
  degree_label := by
    intro x
    fin_cases x <;> decide
  three_le_degree := by
    intro v hv _
    fin_cases v
    · decide
    · exact (hv ⟨0, rfl⟩).elim
    · exact (hv ⟨1, rfl⟩).elim
    · exact (hv ⟨2, rfl⟩).elim
  two_le_degree_root := by
    intro h
    exact (h ⟨0, rfl⟩).elim

private theorem path_edges (edges : Fintype (SimpleGraph.pathGraph 3).edgeSet) :
    @SimpleGraph.edgeFinset (Fin 3) (SimpleGraph.pathGraph 3) edges =
    {s(0, 1), s(1, 2)} := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

private theorem star_edges (edges : Fintype star.edgeSet) :
    @SimpleGraph.edgeFinset (Fin 4) star edges = {s(0, 1), s(0, 2), s(0, 3)} := by
  classical
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

private def pathCharacter (x : Fin 2) : Bool := x ≠ 0

private def starCharacter (x : Fin 3) : Bool := x ≠ 0

private theorem path_length : charLength pathTree.G pathTree.label pathCharacter = 1 := by
  classical
  change charLength (SimpleGraph.pathGraph 3) pathLabels pathCharacter = 1
  let σ : Fin 3 → Bool := fun v => v = 2
  have hσ : IsExtension pathLabels pathCharacter σ := by
    intro x
    fin_cases x <;> decide
  have hn : changeNumber pathTree.G σ = 1 := by
    change changeNumber (SimpleGraph.pathGraph 3) σ = 1
    unfold changeNumber
    rw [@path_edges]
    simp [Finset.filter_insert, Finset.filter_singleton, Changed, σ]
  unfold charLength
  refine le_antisymm (csInf_le' ⟨σ, hσ, hn⟩) (le_csInf ⟨1, σ, hσ, hn⟩ ?_)
  rintro n ⟨τ, hτ, rfl⟩
  have h0 : τ 0 = false := hτ 0
  have h2 : τ 2 = true := hτ 1
  have hchange : τ 0 ≠ τ 1 ∨ τ 1 ≠ τ 2 := by
    by_contra h
    simp only [not_or, not_not] at h
    have he := h.1.trans h.2
    simp [h0, h2] at he
  unfold changeNumber
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  rcases hchange with h | h
  · exact ⟨s(0, 1), Finset.mem_filter.mpr ⟨by rw [@path_edges]; simp, h⟩⟩
  · exact ⟨s(1, 2), Finset.mem_filter.mpr ⟨by rw [@path_edges]; simp, h⟩⟩

private theorem star_length : charLength starTree.G starTree.label starCharacter = 1 := by
  classical
  change charLength star starLabels starCharacter = 1
  let σ : Fin 4 → Bool := fun v => v ≠ 1
  have hσ : IsExtension starLabels starCharacter σ := by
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

private theorem constant_length {X V : Type} [Fintype V]
    (G : SimpleGraph V) (ℓ : X → V) : charLength G ℓ (fun _ => false) = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  apply csInf_le'
  refine ⟨fun _ => false, fun _ => rfl, ?_⟩
  unfold changeNumber
  have hchange : ∀ e : Sym2 V, ¬Changed (fun _ : V => false) e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v => exact not_not.mpr rfl
  have hf : G.edgeFinset.filter (Changed (fun _ : V => false)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun e _ => hchange e)
  rw [hf]
  rfl

example : IsGreatest
    {P | ∃ p, InBox (S := Bool) pathTree.G p ∧
      P = charProb pathTree.G pathTree.label p pathCharacter} (1 / 4 : ℝ) := by
  have h := isGreatest_charProb_rooted (S := Bool) (by decide) pathTree pathCharacter
  convert h using 1
  norm_num [path_length]

example : IsGreatest
    {P | ∃ p, InBox (S := Bool) starTree.G p ∧
      P = charProb starTree.G starTree.label p starCharacter} (1 / 4 : ℝ) := by
  have h := isGreatest_charProb_rooted (S := Bool) (by decide) starTree starCharacter
  convert h using 1
  norm_num [star_length]

example : IsGreatest
    {P | ∃ p, InBox (S := Bool) pathTree.G p ∧
      P = charProb pathTree.G pathTree.label p (fun _ => false)} (1 / 2 : ℝ) := by
  have h := isGreatest_charProb_rooted (S := Bool) (by decide) pathTree (fun _ => false)
  convert h using 1
  norm_num [constant_length]

example : IsGreatest
    {P | ∃ p, InBox (S := Bool) starTree.G p ∧
      P = charProb starTree.G starTree.label p (fun _ => false)} (1 / 2 : ℝ) := by
  have h := isGreatest_charProb_rooted (S := Bool) (by decide) starTree (fun _ => false)
  convert h using 1
  norm_num [constant_length]

example : IsGreatest
    {P | ∃ p, InBox (S := Fin 3) starTree.G p ∧
      P = charProb starTree.G starTree.label p (id : Fin 3 → Fin 3)} (1 / 27 : ℝ) := by
  have h := isGreatest_charProb_rooted (S := Fin 3) (by decide) starTree id
  convert h using 1
  norm_num [star_three_state_length]

end NoCommonMechanismParsimonyIsGreatestCharProbRooted
end DomainsTest.Biology.ComputationalBiology
