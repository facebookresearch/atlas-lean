/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.QualityRankedGSP
import Mathlib.Tactic

/-! # Unequal qualities, alternative supports and tied equilibrium scores

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.7, p. 286, and Lemma 15.5.3, p. 278. The numerical price vectors, tie-order counterexample, zero-rate case and unilateral rank change below are proved here. -/

open MathlibExt.GameTheory.QualityGSP Function

private noncomputable def rates : Fin 3 → ℝ := ![1, 1 / 2, 0]
private noncomputable def quality : Fin 3 → ℝ := ![1 / 2, 1, 1 / 4]
private def vals : Fin 3 → ℝ := ![16, 6, 8]
private def offers : Fin 3 → ℝ := ![16, 4, 8]
private def w : Fin 3 → ℝ := ![8, 6, 2]

private lemma evalScore {k : ℕ} (c w : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    score c w i = if h : i = 0 then w 0 else
      let j := (i.pred h).castSucc
      if c j = 0 then w i else charge c w j / c j := by
  refine Fin.cases ?_ (fun a => ?_) i <;> simp [score]

private lemma evalClick {k : ℕ} (q b : Fin (k + 1) → ℝ) (σ : Equiv.Perm (Fin (k + 1)))
    (i : Fin (k + 1)) : perClick q b σ i = if h : i.val < k then
      let j : Fin (k + 1) := ⟨i.val + 1, by omega⟩
      q (σ j) * b (σ j) / q (σ i) else 0 := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · simp [perClick]
  · simp [perClick]; rfl

-- Currency bids 16,4,8 do not go in descending order, but scores 8,4,2 do. The top
-- winner pays 8 per click (the next score divided by one half), not the next bid of 4.
example : (∀ i, quality i * vals i = w i ∧ score rates w i / quality i = offers i) ∧
    (∀ i, perClick quality offers (Equiv.refl _) i = ![8, 2, 0] i ∧
      charge rates w i = ![4, 1, 0] i) := by
  constructor <;> intro i <;> fin_cases i <;>
    norm_num [evalScore, rates, quality, vals, offers, w, charge, evalClick, Fin.sum_univ_two,
      Fin.pred]

-- At these same values, (5,2,0) is a different support. The adjacent inequalities certify
-- envy-freeness and a nonnegative equilibrium implements it, not just the minimal (4,1,0).
example : let P : Fin 3 → ℝ := ![5, 2, 0]
    (∀ i j, rates j * w i - P j ≤ rates i * w i - P i) ∧
      (∀ i, charge rates w i ≤ P i) := by
  intro P
  have hc : Antitone rates := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [rates] at *
  have hw : Antitone w := by intro i j h; fin_cases i <;> fin_cases j <;> norm_num [w] at *
  have env := (envy_free_iff rates w P hc hw).mpr (by
    intro a; fin_cases a <;> norm_num [rates, w, P])
  exact ⟨env, (supporting_prices rates w hc hw (by norm_num [rates])).2.1 P rfl env⟩

-- An upward deviator now pays the *displaced* bidder's score, not necessarily the old
-- slot price. Quality-one bidder 1 raises its bid to nine and obtains the top slot at eight.
example : let d := update offers 1 9
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    Antitone ((fun i => quality i * d i) ∘ σ) ∧ perClick quality d σ 0 = 8 ∧
      quality 1 * rates 0 * (vals 1 - perClick quality d σ 0) = -2 := by
  intro d σ; refine ⟨?_, ?_, ?_⟩
  · intro i j h; fin_cases i <;> fin_cases j <;>
      norm_num [Function.comp, d, σ, quality, offers, Equiv.swap_apply_def] at *
  all_goals norm_num [d, σ, quality, offers, vals, rates, evalClick, Equiv.swap_apply_def]

-- The supporting order at the initial tie matters. At scores (9,4,4,2) an adverse tie
-- gives the bidder of quality 1/2 and value 16 rank two instead of rank one (zero-based).
-- That bidder can profit by raising its bid alone. Both rankings are compatible with bids.
example : let c : Fin 4 → ℝ := ![1, 1, 1 / 2, 0]
    let q : Fin 4 → ℝ := ![1, 1 / 2, 1, 1]
    let b : Fin 4 → ℝ := ![9, 8, 4, 2]
    let v : Fin 4 → ℝ := ![9, 16, 6, 2]
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let d := update b 1 10
    (∀ i, score c (fun j => q j * v j) i = q i * b i) ∧
    Antitone ((fun i => q i * b i) ∘ σ) ∧ Antitone (fun i => q i * d i) ∧
    q 1 * c 2 * (v 1 - perClick q b σ 2) = 3 ∧
      q 1 * c 1 * (v 1 - perClick q d (Equiv.refl _) 1) = 4 := by
  intro c q b v σ d; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [evalScore, charge, c, q, v, b, Fin.sum_univ_three, Fin.pred]
  · intro i j h; fin_cases i <;> fin_cases j <;>
      norm_num [Function.comp, σ, q, b, Equiv.swap_apply_def] at *
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [q, d, b] at *
  all_goals norm_num [evalClick, q, c, v, b, σ, d,
    Equiv.swap_apply_def]

-- With an additional zero-rate rank, the fallback score is finite and the impression
-- charge there is zero even if the next quality-adjusted bid is nonzero.
example : let c : Fin 3 → ℝ := ![1, 0, 0]
    charge c w 1 = 0 ∧ score c w 2 = 2 := by
  norm_num [charge, evalScore, w, Fin.sum_univ_two, Fin.pred]

-- Additional support at (5,2,0) gives click prices ten and four respectively.
-- Although this is a normalized envy-free support, its losing bid sixteen exceeds value eight.
example : let alt : Fin 3 → ℝ := ![16, 5, 16]
    (∀ i, perClick quality alt (Equiv.refl _) i = ![10, 4, 0] i ∧
      quality i * rates i * perClick quality alt (Equiv.refl _) i = ![5, 2, 0] i) ∧
    vals 2 < alt 2 := by
  intro alt; refine ⟨?_, by norm_num [alt, vals]⟩
  intro i; fin_cases i <;> norm_num [quality, rates, alt, evalClick]

-- In the presence of adverse priority a quality-one-quarter bidder facing score two has
-- infimum eight but no least strictly winning report.
example : IsGLB {x : ℝ | 0 ≤ x ∧ 2 < 1 / 4 * x} 8 ∧
    ¬ ∃ x, IsLeast {y : ℝ | 0 ≤ y ∧ 2 < 1 / 4 * y} x := by
  have h := retention_boundary (q := 1 / 4) (s := 2) (by norm_num) (by norm_num)
  exact ⟨by convert h.2.1 using 1; norm_num, h.2.2.1⟩
