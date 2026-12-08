/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.Ring.InfinitesimalTupleFilteredColimit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Prod
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
Two distinct quadratic mixed words in a tuple vanish at different stages: one reduction
kills the first factor of an earlier product, and the next kills the second factor of
another product. The terminal-stage lift retains all three coordinates.
-/

noncomputable section

open CategoryTheory Limits

namespace InfinitesimalTupleStaggeredVanishingTest

private abbrev A := ZMod 8 × ZMod 8 × ZMod 8
private abbrev B := ZMod 4 × ZMod 8 × ZMod 8
private abbrev C := ZMod 4 × ZMod 4 × ZMod 8
private abbrev reduce : ZMod 8 →+* ZMod 4 := ZMod.castHom (by decide : 4 ∣ 8) _
private abbrev firstMap : CommRingCat.of A ⟶ CommRingCat.of B :=
  CommRingCat.ofHom (reduce.prodMap (RingHom.id (ZMod 8 × ZMod 8)))
private abbrev secondMap : CommRingCat.of B ⟶ CommRingCat.of C :=
  CommRingCat.ofHom ((RingHom.id (ZMod 4)).prodMap (reduce.prodMap (RingHom.id (ZMod 8))))
private abbrev diagram : Fin 3 ⥤ CommRingCat := ComposableArrows.mk₂ firstMap secondMap
private abbrev last := Fin.isTerminalLast 2
private abbrev cocone := coconeOfDiagramTerminal last diagram
private abbrev isColimit := colimitOfDiagramTerminal last diagram

private def early : Fin 3 → A := ![(2, 2, 4), (2, 0, 4), (0, 2, 4)]
private def middle : Fin 3 → B := ![(2, 2, 4), (2, 4, 4), (0, 2, 4)]
private def late : Fin 3 → C := ![(2, 2, 4), (2, 0, 4), (0, 2, 4)]
private abbrev step₀₁ : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)
private abbrev step₁₂ : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)

/-- Word `01` first vanishes in the middle, whereas word `02` first vanishes at the end. -/
example : early 0 * early 1 = ((4, 0, 0) : A) ∧
    early 0 * early 2 = ((0, 4, 0) : A) ∧
    diagram.map step₀₁ (early 0 * early 1) = (0 : B) ∧
    diagram.map step₀₁ (early 0 * early 2) = ((0, 4, 0) : B) ∧
    diagram.map step₁₂ (diagram.map step₀₁ (early 0 * early 2)) = (0 : C) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem early_read (i : Fin 3) : cocone.ι.app 0 (early i) = late i := by
  fin_cases i <;> rfl

private theorem middle_read (i : Fin 3) : cocone.ι.app 1 (middle i) = late i := by
  fin_cases i <;> rfl

private theorem all_words (w : Fin 2 → Fin 3) : (∏ j, late (w j)) = 0 := by
  rw [Fin.prod_univ_two]
  exact (by decide : ∀ i j, late i * late j = 0) (w 0) (w 1)

private theorem mixed_value (a b : ZMod 8) (ha : reduce a = 2) (hb : reduce b = 2) : a * b = 4 :=
  (by decide : ∀ a b : ZMod 8, reduce a = 2 → reduce b = 2 → a * b = 4) a b ha hb

private theorem last_leg : cocone.ι.app (2 : Fin 3) = 𝟙 (diagram.obj (2 : Fin 3)) := by
  change diagram.map (last.from (2 : Fin 3)) = 𝟙 _
  rw [Subsingleton.elim (last.from (2 : Fin 3)) (𝟙 _), diagram.map_id]

/-- The actual lift cannot be at either earlier stage, even with different representatives. -/
example : ∃ y : Fin 3 → diagram.obj (2 : Fin 3), (∀ w : Fin 2 → Fin 3, (∏ j, y (w j)) = 0) ∧
    y 0 = ((2, 2, 4) : C) ∧ y 1 = ((2, 0, 4) : C) ∧ y 2 = ((0, 2, 4) : C) := by
  obtain ⟨j, y, hy, words⟩ :=
    CommRingCat.FilteredColimit.exists_stage_wordVanishingTuple isColimit 1 3 late all_words
  have hj : j = 2 := by
    have hm := words (![0, 2] : Fin 2 → Fin 3)
    rw [Fin.prod_univ_two] at hm
    change y 0 * y 2 = 0 at hm
    have h₀ := congrArg (fun x : C ↦ x.2.1) (hy 0)
    have h₂ := congrArg (fun x : C ↦ x.2.1) (hy 2)
    have four_ne_zero : (4 : ZMod 8) ≠ 0 := by decide
    fin_cases j
    · change reduce ((y 0 : A).2.1) = 2 at h₀
      change reduce ((y 2 : A).2.1) = 2 at h₂
      exact (four_ne_zero ((mixed_value _ _ h₀ h₂).symm.trans
        (congrArg (fun x : A ↦ x.2.1) hm))).elim
    · change reduce ((y 0 : B).2.1) = 2 at h₀
      change reduce ((y 2 : B).2.1) = 2 at h₂
      exact (four_ne_zero ((mixed_value _ _ h₀ h₂).symm.trans
        (congrArg (fun x : B ↦ x.2.1) hm))).elim
    · rfl
  subst j
  have read (i : Fin 3) : y i = late i := by
    simpa only [last_leg, CommRingCat.id_apply] using hy i
  exact ⟨y, words, read 0, read 1, read 2⟩

/-- The two supplied tuples need a common refinement later than the middle stage. -/
example : ∃ (f : (0 : Fin 3) ⟶ 2) (g : (1 : Fin 3) ⟶ 2),
    (∀ i, diagram.map f (early i) = diagram.map g (middle i)) ∧
      diagram.map f (early 0) = ((2, 2, 4) : C) ∧
      diagram.map g (middle 1) = ((2, 0, 4) : C) := by
  obtain ⟨j, f, g, h⟩ :=
    (CommRingCat.FilteredColimit.stage_tuple_eq_iff_exists_refinement isColimit
      (i := (0 : Fin 3)) (j := (1 : Fin 3)) early middle).mp
      (fun i ↦ (early_read i).trans (middle_read i).symm)
  have hj : j = 2 := by
    fin_cases j
    · exact ((by decide : ¬ (1 : Fin 3) ≤ 0) (leOfHom g)).elim
    · have hf : f = step₀₁ := Subsingleton.elim _ _
      have hg : g = 𝟙 (1 : Fin 3) := Subsingleton.elim _ _
      have hbad := h 1
      rw [hf, hg, diagram.map_id] at hbad
      have hread : (0 : ZMod 8) = 4 := congrArg (fun x : B ↦ x.2.1) hbad
      exact ((by decide : (0 : ZMod 8) ≠ 4) hread).elim
    · rfl
  subst j
  have hf := congrArg diagram.map (Subsingleton.elim f (last.from (0 : Fin 3)))
  have hg := congrArg diagram.map (Subsingleton.elim g (last.from (1 : Fin 3)))
  exact ⟨f, g, h, (congrArg (fun q : diagram.obj 0 ⟶ diagram.obj 2 ↦ q (early 0)) hf).trans
    (early_read 0), (congrArg (fun q : diagram.obj 1 ⟶ diagram.obj 2 ↦ q (middle 1)) hg).trans
    (middle_read 1)⟩

end InfinitesimalTupleStaggeredVanishingTest
