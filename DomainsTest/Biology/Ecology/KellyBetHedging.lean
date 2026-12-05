/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.KellyBetHedging
import Mathlib.Tactic.NormNum

/-!
# Tests for the Kelly bet-hedging model

The lineage size along a short environment path, the growth rate of proportional betting, the
Kelly fraction of the source's Fig. 5 parameters and of a diagonal fitness matrix, and the
boundaries of the bet-hedging region, computed from the definitions.

Source: O. Tal and T. D. Tran, "Adaptive bet-hedging revisited: considerations of risk and time
horizon", Bulletin of Mathematical Biology 82 (2020), Article 50, Fig. 5 and Appendix A.
-/

namespace DomainsTest.Biology.Ecology.KellyBetHedging

open Domains.Biology.Ecology.KellyBetHedging Matrix Finset

/-- The fitness matrix of the source's Fig. 5: `o₁₁ = 3`, `o₁₂ = 0.2`, `o₂₁ = 0.1`, `o₂₂ = 1.8`,
indexed from `0`. -/
private noncomputable def fig5 : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1 / 5; 1 / 10, 9 / 5]

/-- At horizon `0` the lineage has its initial size `1`. -/
example (o : Matrix (Fin 2) (Fin 2) ℝ) (f : Fin 2 → ℝ) (x : ℕ → Fin 2) :
    lineageSize o f x 0 = 1 := by
  simp [lineageSize]

/-- Along the path `0, 1`, the lineage betting `1 / 2` on each phenotype multiplies by
`ō₀ = (3 + 1 / 5) / 2` and then by `ō₁ = (1 / 10 + 9 / 5) / 2`. -/
example : lineageSize fig5 ![1 / 2, 1 / 2] (fun t => if t = 0 then 0 else 1) 2 =
    8 / 5 * (19 / 20) := by
  simp [lineageSize, fig5, Finset.prod_range_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- The lineage size counts the environments: `ō₀ ^ 2 * ō₁` after the path `0, 1, 0`. -/
example (f : Fin 2 → ℝ) :
    lineageSize fig5 f (fun t => if t = 1 then 1 else 0) 3 =
      (fig5 *ᵥ f) 0 ^ 2 * (fig5 *ᵥ f) 1 := by
  rw [lineageSize_eq_prod_pow, Fin.prod_univ_two]
  have h0 : #{t ∈ Finset.range 3 | (if t = 1 then (1 : Fin 2) else 0) = 0} = 2 := by decide
  have h1 : #{t ∈ Finset.range 3 | (if t = 1 then (1 : Fin 2) else 0) = 1} = 1 := by decide
  rw [h0, h1, pow_one]

/-- With the diagonal fitness matrix `diag(2, 2)`, proportional betting on fair environments keeps
the growth rate at `1`. -/
example : growthRate !![2, 0; 0, 2] ![1 / 2, 1 / 2] ![1 / 2, 1 / 2] = 1 := by
  simp [growthRate, Fin.prod_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For a diagonal fitness matrix the Kelly fraction is proportional betting, `f_Kelly(p) = p`. -/
example (a b p : ℝ) (hb : 0 < b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    kellyFraction !![a, 0; 0, b] p = p := by
  have hl : kellyLinear !![a, 0; 0, b] p = p := by
    simp only [kellyLinear, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    simp
  rw [kellyFraction, hl, min_eq_right hp1, max_eq_right hp0]

/-- The Kelly fraction of the source's Fig. 5, at `p = 0.594`, is `71393 / 119000 ≈ 0.60`. -/
example : kellyFraction fig5 (297 / 500) = 71393 / 119000 := by
  norm_num [kellyFraction, kellyLinear, fig5]

/-- The bet-hedging region of Fig. 5 is `[17 / 269, 255 / 269]`: the linear expression vanishes
at `p₋ = o₁₂ (o₂₂ - o₂₁) / Δ` and equals `1` at `p₊ = o₁₁ (o₂₂ - o₂₁) / Δ`, with
`Δ = o₁₁ o₂₂ - o₁₂ o₂₁`. -/
example : kellyLinear fig5 (17 / 269) = 0 ∧ kellyLinear fig5 (255 / 269) = 1 := by
  norm_num [kellyLinear, fig5]

/-- Outside the bet-hedging region the Kelly strategy is pure. -/
example : kellyFraction fig5 (1 / 100) = 0 ∧ kellyFraction fig5 (99 / 100) = 1 := by
  norm_num [kellyFraction, kellyLinear, fig5]

/-- The game gives player `0` the payoff `M_n(σ 0, σ 1)` and player `1` the payoff
`M_n(σ 1, σ 0)`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (o : Matrix (Fin 2) (Fin 2) ℝ) (X : ℕ → Ω → Fin 2) (W₀ V₀ : Ω → ℝ) (n : ℕ)
    (σ : Fin 2 → Set.Icc (0 : ℝ) 1) :
    (competitiveGame P o X W₀ V₀ n).payoff 0 σ =
        competitivePayoff P o X W₀ V₀ n ![(σ 0 : ℝ), 1 - σ 0] ![(σ 1 : ℝ), 1 - σ 1] ∧
      (competitiveGame P o X W₀ V₀ n).payoff 1 σ =
        competitivePayoff P o X W₀ V₀ n ![(σ 1 : ℝ), 1 - σ 1] ![(σ 0 : ℝ), 1 - σ 0] :=
  ⟨rfl, rfl⟩

/-- Fig. 5's Kelly strategy is the unique maximizer of the growth rate over the simplex: the
maximizers are the strategies whose coordinate `0` is the Kelly fraction. -/
example (f : Convexity.StdSimplex ℝ (Fin 2)) :
    (∀ g : Convexity.StdSimplex ℝ (Fin 2),
        growthRate fig5 ![297 / 500, 1 - 297 / 500] g.weights ≤
          growthRate fig5 ![297 / 500, 1 - 297 / 500] f.weights) ↔
      f.weights 0 = 71393 / 119000 := by
  have h := forall_growthRate_two_le_iff (o := fig5) (p := 297 / 500)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [fig5])
    (by norm_num [fig5]) (by norm_num [fig5]) (by norm_num) (by norm_num) f
  rw [h]
  norm_num [kellyFraction, kellyLinear, fig5]

end DomainsTest.Biology.Ecology.KellyBetHedging
