/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.CopheneticVectors
import Mathlib.Order.Fin.Basic

/-! # Cophenetic coordinates on a stem, a nested taxon, and a two-leaf cherry -/

@[expose] public section

namespace Phylogenetics.WeightedTree.Tests

-- The root is unlabelled and elementary. Changing the single edge weight is invisible to
-- the empty off-diagonal vector, but changes the diagonal and the isomorphism class.
private noncomputable def stem (w : ℝ) (hw : 0 < w) : WeightedTree 1 Bool where
  finite_vertices := inferInstance
  ancestors _ _ := le_total _ _
  depth v := if v then w else 0
  depth_root := rfl
  depth_strictMono := by
    intro a b h
    cases a <;> cases b
    · exact (lt_irrefl _ h).elim
    · exact hw
    · exact ((by decide : ¬ true < false) h).elim
    · exact (lt_irrefl _ h).elim
  label := ⟨fun _ => true, fun _ _ _ => Subsingleton.elim ..⟩
  leaf_label := by
    intro v hv
    cases v
    · exact False.elim ((by decide : ¬ true ≤ false) (hv (show false ≤ true by decide)))
    · exact ⟨0, rfl⟩
  branch := by
    intro v hn hl
    cases v
    · exact (hn rfl).elim
    · exact (hl 0 rfl).elim

example (w : ℝ) (hw : 0 < w) : (stem w hw).copheneticValue 0 0 = w := rfl

example : ¬ (stem 1 zero_lt_one).Isomorphic (stem 2 zero_lt_two) := by
  intro h
  have hv := ((stem 1 zero_lt_one).copheneticVector_eq_iff_isomorphic _).mpr h
  have he := congrFun hv ⟨(0, 0), le_rfl⟩
  exact (by norm_num : (1 : ℝ) ≠ 2) he

example (i j : Fin 1) : ¬ i < j := by rw [Subsingleton.elim i j]; exact lt_irrefl _

-- Every vertex is labelled: taxon 0 is the root and an ancestor of taxon 1.
private noncomputable def nested : WeightedTree 2 (Fin 2) where
  finite_vertices := inferInstance
  ancestors _ _ := le_total _ _
  depth i := i.val
  depth_root := Nat.cast_zero
  depth_strictMono := fun _ _ h => Nat.cast_lt.mpr h
  label := Function.Embedding.refl _
  leaf_label v _ := ⟨v, rfl⟩
  branch v _ hl := (hl v rfl).elim

example : nested.copheneticValue 0 1 = 0 := Nat.cast_zero
example : nested.copheneticValue 1 1 = 1 := Nat.cast_one
example : copheneticDist ⟨0, Or.inl rfl⟩ nested nested = 0 := by simp [copheneticDist]

-- A cherry has incomparable tips. The meet is intersection in the three-element down-set
-- of the Boolean square obtained by removing its top.
private abbrev Fork := {v : Bool × Bool // v ≤ (true, false) ∨ v ≤ (false, true)}

private instance forkInf : SemilatticeInf Fork := Subtype.semilatticeInf fun _ _ hx _ =>
  hx.elim (fun h => Or.inl (inf_le_left.trans h)) (fun h => Or.inr (inf_le_left.trans h))

private instance forkBot : OrderBot Fork := Subtype.orderBot (Or.inl bot_le)

private instance forkDecidableLT (a b : Fork) : Decidable (a < b) :=
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

private def tip (i : Fin 2) : Fork :=
  if i = 0 then ⟨(true, false), Or.inl le_rfl⟩ else ⟨(false, true), Or.inr le_rfl⟩

private def level (v : Fork) : ℕ := if v.val = (false, false) then 0 else 1

private noncomputable def cherry : WeightedTree 2 Fork where
  finite_vertices := inferInstance
  ancestors := by decide
  depth v := level v
  depth_root := Nat.cast_zero
  depth_strictMono := by
    have hm : ∀ a b : Fork, a < b → level a < level b := by decide
    exact fun a b h => Nat.cast_lt.mpr (hm a b h)
  label := ⟨tip, by unfold Function.Injective; decide⟩
  leaf_label := by unfold IsMax; decide
  branch := by
    intro v hroot hl
    have casesFork : ∀ x : Fork, x = ⊥ ∨ tip 0 = x ∨ tip 1 = x := by decide
    rcases casesFork v with h | h | h
    · exact (hroot h).elim
    · exact (hl 0 h).elim
    · exact (hl 1 h).elim

example : cherry.copheneticValue 0 1 = 0 := Nat.cast_zero
example : cherry.copheneticValue 0 0 = 1 := Nat.cast_one

example : IsGreatest {r | ∃ j ≠ (0 : Fin 2), cherry.copheneticValue 0 j = r} 0 := by
  have hu : ∀ a b : Fork, a ⋖ b → level b = level a + 1 := by unfold CovBy; decide
  have hl : ∀ i : Fin 2, IsMax (tip i) := by unfold IsMax; decide
  have hg := cherry.isGreatest_offDiagonal (by decide)
    (fun {a b} h => by
      change (level b : ℝ) = (level a : ℝ) + 1
      exact_mod_cast hu a b h) hl 0
  have hd : cherry.depth (cherry.label 0) = 1 := Nat.cast_one
  simpa only [hd, sub_self] using hg

end Phylogenetics.WeightedTree.Tests
