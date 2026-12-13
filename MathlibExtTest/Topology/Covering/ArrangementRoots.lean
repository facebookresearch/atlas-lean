/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.ArrangementRoots
import Mathlib.Tactic

noncomputable section

open ArrangementRoots Function Set Complex

namespace ArrangementRootsTest

private abbrev X := (ContinuousLinearMap.fst ℂ ℂ ℂ).toContinuousAffineMap
private abbrev Y := (ContinuousLinearMap.snd ℂ ℂ ℂ).toContinuousAffineMap
private abbrev form : Fin 3 → (ℂ × ℂ) →ᴬ[ℂ] ℂ := ![X, Y, X - Y]
private abbrev clean : Fin 3 → ℂ × ℂ := ![(0, 1), (1, 0), (1, 1)]
private lemma zero_at (i j : Fin 3) : form j (clean i) = 0 ↔ j = i := by
  fin_cases i <;> fin_cases j <;> norm_num [form, clean, X, Y]

-- Three distinct lines in complex dimension two. They all meet at the origin and their
-- three defining forms are linearly dependent.
private def lines : Arrangement (Fin 3) (ℂ × ℂ) where
  form := form
  onto i := by
    intro t; fin_cases i
    · exact ⟨(t, 0), rfl⟩
    · exact ⟨(0, t), rfl⟩
    · exact ⟨(t, 0), sub_zero _⟩
  distinct := by
    intro i j h
    apply Eq.symm; apply (zero_at i j).mp
    have e : clean i ∈ form i ⁻¹' {0} := (zero_at i i).mpr rfl
    change form i ⁻¹' {0} = form j ⁻¹' {0} at h
    rw [h] at e; exact e

private abbrev a : Fin 3 → ℤ := ![2, 4, 6]
private def x : lines.Complement := ⟨(1, -1), by
  intro i; fin_cases i <;> norm_num [lines, form, X, Y]⟩
private lemma gcd_six : Arrangement.divisor 6 a = 2 := by decide

example : ∃ γ : FundamentalGroup lines.Complement x,
    (lines.winding x γ 0).toAdd = -3 ∧ (lines.winding x γ 1).toAdd = 2 ∧
    (lines.winding x γ 2).toAdd = -1 ∧ lines.totalWinding a γ = -4 := by
  obtain ⟨γ, h⟩ := lines.winding_surjective x
    (fun i ↦ Multiplicative.ofAdd ((![(-3), 2, -1] : Fin 3 → ℤ) i))
  refine ⟨γ, ?_⟩; simp [Arrangement.totalWinding, h, Fin.sum_univ_three, a]

example (η : rootsOfUnity (Arrangement.divisor 6 a) ℂ) :
    Nat.card (ZerothHomotopy (lines.Root 6 a)) = 2 ∧ Nat.card (lines.projection η ⁻¹' {x}) = 3 := by
  rw [lines.component_count, lines.sector_degree, gcd_six]; decide

private lemma weighted_value : (lines.product a x : ℂ) = 64 := by
  rw [lines.product_value, Fin.prod_univ_three]; norm_num [lines, form, X, Y, a, x]
private def root (y : ℂˣ) (h : (y : ℂ) ^ 6 = 64) : lines.Root 6 a :=
  ⟨(x, y), Units.ext (weighted_value.trans h.symm)⟩
private abbrev two : ℂˣ := Units.mk0 2 (by norm_num)
private abbrev plus := root two (by change (2 : ℂ) ^ 6 = 64; norm_num)
private abbrev minus := root (-two) (by change (-2 : ℂ) ^ 6 = 64; norm_num)

private lemma reduced_value :
    (lines.product (fun i ↦ a i / (2 : ℤ)) x : ℂ) = 8 := by
  rw [lines.product_value, Fin.prod_univ_three]; norm_num [form, lines, X, Y, a, x]

example : ((lines.tag plus).val : ℂ) = 1 ∧ ((lines.tag minus).val : ℂ) = -1 := by
  constructor <;> rw [lines.tag_value, gcd_six] <;>
    simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]
  · change (2 : ℂ) ^ (6 / 2 : ℕ) / (lines.product (fun i ↦ a i / (2 : ℤ)) x : ℂ) = 1
    rw [reduced_value]; norm_num
  · change (-2 : ℂ) ^ (6 / 2 : ℕ) / (lines.product (fun i ↦ a i / (2 : ℤ)) x : ℂ) = -1
    rw [reduced_value]; norm_num

-- The opposite roots above (1,-1) lie in different path components, not just different
-- points of one fibre. The label reads the cube of the actual root divided by 8.
example : ¬ Joined plus minus := by
  rw [lines.tag_joined_iff]; intro h
  have e := congrArg (fun η : rootsOfUnity (Arrangement.divisor 6 a) ℂ ↦ (η.val : ℂˣ)) h
  rw [lines.tag_value, lines.tag_value, gcd_six] at e
  have h' : two ^ 3 = (-two) ^ 3 := by
    exact div_left_inj.mp e
  have c := congrArg Units.val h'; change (2 : ℂ) ^ 3 = (-2 : ℂ) ^ 3 at c; norm_num at c

example : ¬ (∃ f : C(lines.Complement, ℂˣ), ∀ z, f z ^ 6 = lines.product a z) := by
  rw [lines.global_root_iff]; intro h; have := h (0 : Fin 3); norm_num [a] at this

example : ∃ f : C(lines.Complement, ℂˣ),
    ∀ z, f z ^ 6 = lines.product (![6, 0, -12] : Fin 3 → ℤ) z := by
  rw [lines.global_root_iff]; intro i; fin_cases i <;> norm_num

-- With no forms the product is one. All d roots are global constant sheets.
example (empty : Arrangement (Fin 0) ℂ) (d : ℕ) [NeZero d] (a : Fin 0 → ℤ) :
    Nat.card (ZerothHomotopy (empty.Root d a)) = d := by
  rw [empty.component_count]; simp [Arrangement.divisor]

end ArrangementRootsTest
