/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.Ring.InfinitesimalTupleFilteredColimit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Infinitesimal tuples in a three-stage diagram

In the filtered chain `ℤ[X] ⟶ ℤ[X] ⟶ ℤ[ε]`, the first map substitutes `2X` for `X`
and the second substitutes `ε` for `X`. A nonzero infinitesimal tuple must be represented
at the last stage. Two displayed earlier tuples have equal colimit images but disagree
at the middle stage by a nonzero quadratic polynomial.
-/

noncomputable section

open CategoryTheory Limits Polynomial
open scoped Polynomial DualNumber

namespace InfinitesimalTupleFilteredColimitTests

private abbrev poly := CommRingCat.of ℤ[X]
private abbrev dual := CommRingCat.of ℤ[ε]

private def scalePoly : ℤ[X] →+* ℤ[X] :=
  Polynomial.eval₂RingHom Polynomial.C (2 * Polynomial.X)

private def evaluatePoly : ℤ[X] →+* ℤ[ε] :=
  Polynomial.eval₂RingHom (Int.castRingHom ℤ[ε]) ε

private abbrev scale : poly ⟶ poly := CommRingCat.ofHom scalePoly
private abbrev evaluate : poly ⟶ dual := CommRingCat.ofHom evaluatePoly

private abbrev diagram : Fin 3 ⥤ CommRingCat := ComposableArrows.mk₂ scale evaluate
private abbrev terminalStage := Fin.isTerminalLast 2
private abbrev terminalCocone := coconeOfDiagramTerminal terminalStage diagram
private abbrev terminalIsColimit := colimitOfDiagramTerminal terminalStage diagram

private abbrev earliest : Fin 2 → diagram.obj 0 := ![Polynomial.X, 3 * Polynomial.X]
private abbrev middle : Fin 2 → diagram.obj 1 :=
  ![2 * Polynomial.X + Polynomial.X ^ 2, 6 * Polynomial.X]
private abbrev target : Fin 2 → terminalCocone.pt :=
  ![TrivSqZeroExt.inr 2, TrivSqZeroExt.inr 6]

private theorem scale_X : scalePoly Polynomial.X = 2 * Polynomial.X :=
  Polynomial.eval₂_X _ _

private theorem evaluate_X : evaluatePoly Polynomial.X = ε :=
  Polynomial.eval₂_X _ _

private theorem earliest_read (i : Fin 2) : terminalCocone.ι.app 0 (earliest i) = target i := by
  fin_cases i
  · change evaluatePoly (scalePoly Polynomial.X) = (TrivSqZeroExt.inr 2 : ℤ[ε])
    rw [scale_X, map_mul, map_ofNat, evaluate_X]; rfl
  · change evaluatePoly (scalePoly (3 * Polynomial.X)) = (TrivSqZeroExt.inr 6 : ℤ[ε])
    rw [map_mul, map_ofNat, scale_X, map_mul, map_ofNat, map_mul, map_ofNat, evaluate_X]; rfl

private theorem middle_read (i : Fin 2) : terminalCocone.ι.app 1 (middle i) = target i := by
  fin_cases i
  · change evaluatePoly (2 * Polynomial.X + Polynomial.X ^ 2) =
      (TrivSqZeroExt.inr 2 : ℤ[ε])
    simp only [map_add, map_mul, map_ofNat, map_pow, evaluate_X,
      DualNumber.eps_pow_two, add_zero]
    rfl
  · change evaluatePoly (6 * Polynomial.X) = (TrivSqZeroExt.inr 6 : ℤ[ε])
    rw [map_mul, map_ofNat, evaluate_X]; rfl

private theorem target_words (word : Fin 2 → Fin 2) : (∏ i, target (word i)) = 0 := by
  have hzero (i : Fin 2) : (target i : ℤ[ε]).fst = 0 := by
    fin_cases i <;> rfl
  rw [Fin.prod_univ_two]
  change (target (word 0) : ℤ[ε]) * (target (word 1) : ℤ[ε]) = 0
  apply TrivSqZeroExt.ext <;> simp [hzero]

private theorem target_nonzero : target 0 ≠ 0 := by
  intro h
  have h' := congrArg (fun z : ℤ[ε] ↦ z.snd) h
  change (2 : ℤ) = 0 at h'
  omega

private theorem polynomial_mul_self_eq_zero {x : ℤ[X]} (h : x * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).elim id id

/-- The returned word-vanishing representative must be at the last stage. Its mixed
product vanishes and its two actual nilpotent coordinates have coefficients two and six. -/
example : ∃ y : Fin 2 → diagram.obj (2 : Fin 3),
    y 0 * y 1 = 0 ∧ (y 0 : ℤ[ε]).snd = 2 ∧ (y 1 : ℤ[ε]).snd = 6 := by
  obtain ⟨j, y, hy, hwords⟩ :=
    CommRingCat.FilteredColimit.exists_stage_wordVanishingTuple terminalIsColimit
      1 2 target target_words
  have hn : y 0 ≠ 0 := by
    intro hzero
    apply target_nonzero
    exact (hy 0).symm.trans
      ((congrArg (fun t : diagram.obj j ↦ terminalCocone.ι.app j t) hzero).trans
        (map_zero (terminalCocone.ι.app j).hom))
  have hfinal : j = (2 : Fin 3) := by
    have hsquare := hwords (fun _ ↦ 0)
    rw [Fin.prod_univ_two] at hsquare
    fin_cases j
    · exact False.elim (hn (polynomial_mul_self_eq_zero hsquare))
    · exact False.elim (hn (polynomial_mul_self_eq_zero hsquare))
    · rfl
  subst j
  have hid : terminalCocone.ι.app (2 : Fin 3) = 𝟙 (diagram.obj (2 : Fin 3)) := by
    change diagram.map (terminalStage.from (2 : Fin 3)) = 𝟙 _
    rw [Subsingleton.elim (terminalStage.from (2 : Fin 3)) (𝟙 _), diagram.map_id]
  have hvalue (i : Fin 2) : y i = target i := by
    have h := hy i
    rw [hid] at h
    exact h
  refine ⟨y, ?_, ?_, ?_⟩
  · have hprod : (∏ i : Fin 2, y i) = 0 := hwords id
    exact (Fin.prod_univ_two y).symm.trans hprod
  · exact congrArg (fun z : ℤ[ε] ↦ z.snd) (hvalue 0)
  · exact congrArg (fun z : ℤ[ε] ↦ z.snd) (hvalue 1)

private abbrev step01 : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)

private theorem middle_distinguishes : diagram.map step01 (earliest 0) ≠ middle 0 := by
  change scalePoly Polynomial.X ≠ (2 * Polynomial.X + Polynomial.X ^ 2 : ℤ[X])
  rw [scale_X]
  intro h
  let ev := Polynomial.evalRingHom (1 : ℤ)
  have hX : ev Polynomial.X = 1 := Polynomial.eval_X
  have hv := congrArg (fun q : ℤ[X] ↦ ev q) h
  change ev (2 * Polynomial.X) = ev (2 * Polynomial.X + Polynomial.X ^ 2) at hv
  simp only [map_add, map_mul, map_ofNat, map_pow, hX] at hv
  norm_num at hv

/-- The common refinement of the two earlier representatives cannot be the middle stage.
The actual projections of the two returned maps at the last stage retain nonzero values. -/
example : ∃ (f : (0 : Fin 3) ⟶ 2) (g : (1 : Fin 3) ⟶ 2),
    (diagram.map f (earliest 0) : ℤ[ε]).snd = 2 ∧
    (diagram.map g (middle 1) : ℤ[ε]).snd = 6 := by
  obtain ⟨j, f, g, h⟩ :=
    (CommRingCat.FilteredColimit.stage_tuple_eq_iff_exists_refinement terminalIsColimit
      earliest middle).mp (fun i ↦ (earliest_read i).trans (middle_read i).symm)
  have hfinal : j = (2 : Fin 3) := by
    fin_cases j
    · exact False.elim ((by decide : ¬ (1 : Fin 3) ≤ 0) g.le)
    · exfalso
      apply middle_distinguishes
      have hf : f = step01 := Subsingleton.elim _ _
      have hg : g = 𝟙 (1 : Fin 3) := Subsingleton.elim _ _
      simpa only [hf, hg, diagram.map_id, CommRingCat.id_apply] using h 0
    · rfl
  subst j
  have hf : diagram.map f = terminalCocone.ι.app 0 :=
    congrArg diagram.map (Subsingleton.elim f (terminalStage.from 0))
  have hg : diagram.map g = terminalCocone.ι.app 1 :=
    congrArg diagram.map (Subsingleton.elim g (terminalStage.from 1))
  refine ⟨f, g, ?_, ?_⟩
  · rw [hf]
    exact congrArg (fun z : ℤ[ε] ↦ z.snd) (earliest_read 0)
  · rw [hg]
    exact congrArg (fun z : ℤ[ε] ↦ z.snd) (middle_read 1)

end InfinitesimalTupleFilteredColimitTests
