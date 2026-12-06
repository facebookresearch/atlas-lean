/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Tests for maximum character probability on unrooted trees

The examples cover a two-taxon edge and a three-leaf star, with constant and nonconstant
two-state characters, and a three-state character of length two.
-/

public section

namespace DomainsTest.Biology.ComputationalBiology
namespace NoCommonMechanismParsimonyIsGreatestCharProbUnrooted

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

private def edgeTree : UnrootedPhyloTree (Fin 2) where
  V := Fin 2
  G := SimpleGraph.pathGraph 2
  isTree := SimpleGraph.isTree_pathGraph_add_one 1
  label := id
  label_injective := Function.injective_id
  degree_eq_one_iff := fun v =>
    ⟨fun _ => ⟨v, rfl⟩, fun _ => by fin_cases v <;> decide⟩
  three_le_degree := fun v hv => (hv ⟨v, rfl⟩).elim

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
    · constructor
      · intro h
        exact ((by decide : star.degree 0 ≠ 1) h).elim
      · rintro ⟨x, hx⟩
        have hval := congrArg Fin.val hx
        dsimp [starLabels] at hval
        omega
    · constructor
      · intro _
        exact ⟨0, rfl⟩
      · intro _
        decide
    · constructor
      · intro _
        exact ⟨1, rfl⟩
      · intro _
        decide
    · constructor
      · intro _
        exact ⟨2, rfl⟩
      · intro _
        decide
  three_le_degree := by
    intro v hv
    fin_cases v
    · decide
    · exact (hv ⟨0, rfl⟩).elim
    · exact (hv ⟨1, rfl⟩).elim
    · exact (hv ⟨2, rfl⟩).elim

private theorem edge_edges (edges : Fintype (SimpleGraph.pathGraph 2).edgeSet) :
    @SimpleGraph.edgeFinset (Fin 2) (SimpleGraph.pathGraph 2) edges = {s(0, 1)} := by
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

private def edgeCharacter (x : Fin 2) : Bool := x ≠ 0

private def starCharacter (x : Fin 3) : Bool := x ≠ 0

private theorem edge_length : charLength edgeTree.G edgeTree.label edgeCharacter = 1 := by
  classical
  change charLength (SimpleGraph.pathGraph 2) id edgeCharacter = 1
  let σ : Fin 2 → Bool := fun v => v ≠ 0
  have hσ : IsExtension id edgeCharacter σ := by
    intro x
    fin_cases x <;> decide
  have hn : changeNumber edgeTree.G σ = 1 := by
    change changeNumber (SimpleGraph.pathGraph 2) σ = 1
    unfold changeNumber
    rw [@edge_edges]
    simp [Finset.filter_singleton, Changed, σ]
  unfold charLength
  refine le_antisymm (csInf_le' ⟨σ, hσ, hn⟩) (le_csInf ⟨1, σ, hσ, hn⟩ ?_)
  rintro n ⟨τ, hτ, rfl⟩
  have h0 : τ 0 = false := hτ 0
  have h1 : τ 1 = true := hτ 1
  have hchange : τ 0 ≠ τ 1 := by
    rw [h0, h1]
    decide
  unfold changeNumber
  apply Nat.succ_le_of_lt
  apply Finset.card_pos.mpr
  exact ⟨s(0, 1), Finset.mem_filter.mpr ⟨by rw [@edge_edges]; simp, hchange⟩⟩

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
    {P | ∃ p, InBox (S := Bool) edgeTree.G p ∧
      P = charProb edgeTree.G edgeTree.label p edgeCharacter} (1 / 4 : ℝ) := by
  have h := isGreatest_charProb_unrooted (S := Bool) (by decide) edgeTree edgeCharacter
  convert h using 1
  norm_num [edge_length]

example : IsGreatest
    {P | ∃ p, InBox (S := Bool) starTree.G p ∧
      P = charProb starTree.G starTree.label p starCharacter} (1 / 4 : ℝ) := by
  have h := isGreatest_charProb_unrooted (S := Bool) (by decide) starTree starCharacter
  convert h using 1
  norm_num [star_length]

example : IsGreatest
    {P | ∃ p, InBox (S := Bool) edgeTree.G p ∧
      P = charProb edgeTree.G edgeTree.label p (fun _ => false)} (1 / 2 : ℝ) := by
  have h := isGreatest_charProb_unrooted (S := Bool) (by decide) edgeTree (fun _ => false)
  convert h using 1
  norm_num [constant_length]

example : IsGreatest
    {P | ∃ p, InBox (S := Bool) starTree.G p ∧
      P = charProb starTree.G starTree.label p (fun _ => false)} (1 / 2 : ℝ) := by
  have h := isGreatest_charProb_unrooted (S := Bool) (by decide) starTree (fun _ => false)
  convert h using 1
  norm_num [constant_length]

example : IsGreatest
    {P | ∃ p, InBox (S := Fin 3) starTree.G p ∧
      P = charProb starTree.G starTree.label p (id : Fin 3 → Fin 3)} (1 / 27 : ℝ) := by
  have h := isGreatest_charProb_unrooted (S := Fin 3) (by decide) starTree id
  convert h using 1
  norm_num [star_three_state_length]

end NoCommonMechanismParsimonyIsGreatestCharProbUnrooted
end DomainsTest.Biology.ComputationalBiology
