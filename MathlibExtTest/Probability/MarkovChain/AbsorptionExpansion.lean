/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.AbsorptionExpansion
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Poisson equations and second-order expansions of absorption probabilities

* The fair gambler's ruin on `{0, 1, 2}`, where `0` and `2` absorb and from `1` the chain moves to
  `0` or `2` with probability `1/2` each. The expected absorption time `(0, 1, 0)` is the only
  solution of the Poisson equations `M = 1 + P M` outside `{0, 2}` that vanishes on `{0, 2}`.
* The chain on `{0, 1, 2}` where `0` and `2` absorb and from `1` the chain moves to `2` with
  probability `t²` and to `0` with probability `1 - t²`. From `1` it is absorbed at `2` with
  probability `t²`, and `Matrix.isBigO_limUnder_pow_apply_sub_sub` gives the expansion
  `t² = 1/4 + (t - 1/2) + O((t - 1/2)²)` at `t = 1/2`, with the coefficient `h' = (0, 1, 0)`.
-/

namespace MathlibExtTest.Probability.MarkovChain.AbsorptionExpansion

open Filter Topology Matrix _root_.Asymptotics

/-! ### The fair gambler's ruin -/

private noncomputable def fairRuin : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 / 2, 0, 1 / 2; 0, 0, 1]

private theorem fairRuin_mem : fairRuin ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [fairRuin]
  · fin_cases i <;> norm_num [fairRuin, Fin.sum_univ_three]

private theorem fairRuin_reach : ∀ x ∉ ({0, 2} : Set (Fin 3)),
    ∃ n, ∃ b ∈ ({0, 2} : Set (Fin 3)), 0 < (fairRuin ^ n) x b := by
  intro x hx
  have hx1 : x = 1 := by
    fin_cases x <;> simp_all
  subst hx1
  exact ⟨1, 2, by simp, by norm_num [fairRuin]⟩

-- The expected absorption time `(0, 1, 0)` is the only solution of the Poisson equations.
example {M : Fin 3 → ℝ} (hM : (∀ x ∉ ({0, 2} : Set (Fin 3)), M x = 1 + ∑ y, fairRuin x y * M y) ∧
    ∀ b ∈ ({0, 2} : Set (Fin 3)), M b = 0) : M = ![0, 1, 0] := by
  refine (existsUnique_poisson fairRuin_mem fairRuin_reach (fun _ => 1) (fun _ => 0)).unique hM
    ⟨fun x hx => ?_, fun b hb => ?_⟩
  · have hx1 : x = 1 := by
      fin_cases x <;> simp_all
    subst hx1
    norm_num [fairRuin, Fin.sum_univ_three]
  · rcases hb with rfl | rfl <;> rfl

/-! ### A chain with a quadratic transition probability -/

private noncomputable def quadRuin (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 1 - t ^ 2, 0, t ^ 2; 0, 0, 1]

private noncomputable def quadRuinDeriv : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; -1, 0, 1; 0, 0, 0]

private theorem quadRuin_good {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    quadRuin t ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ b ∈ ({0, 2} : Set (Fin 3)), quadRuin t b b = 1) ∧
      ∀ x ∉ ({0, 2} : Set (Fin 3)), ∃ n, ∃ b ∈ ({0, 2} : Set (Fin 3)),
        0 < (quadRuin t ^ n) x b := by
  have ht2 : t ^ 2 < 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [quadRuin, abs_of_pos ht0] <;> nlinarith
    · fin_cases i <;> norm_num [quadRuin, Fin.sum_univ_three]
  · rintro b (rfl | rfl) <;> norm_num [quadRuin]
  · intro x hx
    have hx1 : x = 1 := by
      fin_cases x <;> simp_all
    subst hx1
    exact ⟨1, 2, by simp, by simpa [quadRuin] using pow_pos ht0 2⟩

-- The probability `t²` of absorption at `2` from `1` has the expansion
-- `1/4 + (t - 1/2) + O((t - 1/2)²)` at `t = 1/2`.
example : (fun t => (limUnder atTop fun n => (quadRuin t ^ n) 1 2) -
    (limUnder atTop fun n => (quadRuin (1 / 2) ^ n) 1 2) - (t - 1 / 2) * 1) =O[𝓝 (1 / 2)]
    fun t => (t - 1 / 2) ^ 2 := by
  have hev : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), quadRuin t ∈ rowStochastic ℝ (Fin 3) ∧
      (∀ b ∈ ({0, 2} : Set (Fin 3)), quadRuin t b b = 1) ∧
      ∀ x ∉ ({0, 2} : Set (Fin 3)), ∃ n, ∃ b ∈ ({0, 2} : Set (Fin 3)),
        0 < (quadRuin t ^ n) x b := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with t ht
    exact quadRuin_good ht.1 ht.2
  have hP' : ∀ x y, (fun t => quadRuin t x y - quadRuin (1 / 2) x y - (t - 1 / 2) *
      quadRuinDeriv x y) =O[𝓝 (1 / 2)] fun t => (t - 1 / 2) ^ 2 := by
    intro x y
    have h : ∀ t, quadRuinDeriv x y * (t - 1 / 2) ^ 2 =
        quadRuin t x y - quadRuin (1 / 2) x y - (t - 1 / 2) * quadRuinDeriv x y := by
      intro t
      fin_cases x <;> fin_cases y <;> simp [quadRuin, quadRuinDeriv] <;> ring
    exact ((isBigO_refl (fun t : ℝ => (t - 1 / 2) ^ 2) _).const_mul_left
      (quadRuinDeriv x y)).congr_left h
  have hgood := quadRuin_good (t := 1 / 2) (by norm_num) (by norm_num)
  have h0 : (limUnder atTop fun n => (quadRuin (1 / 2) ^ n) 0 2) = 0 :=
    limUnder_pow_apply_eq_zero_of_absorbing hgood.1 (by norm_num [quadRuin]) (by decide)
  have h2 : (limUnder atTop fun n => (quadRuin (1 / 2) ^ n) 2 2) = 1 :=
    limUnder_pow_apply_self_of_absorbing hgood.1 (by norm_num [quadRuin])
  have := isBigO_limUnder_pow_apply_sub_sub (z := 2) (by simp) hev hP' (h' := ![0, 1, 0])
    (fun b hb => by rcases hb with rfl | rfl <;> rfl) (fun x hx => by
      have hx1 : x = 1 := by
        fin_cases x <;> simp_all
      subst hx1
      rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h2]
      norm_num [quadRuin, quadRuinDeriv]) 1
  simpa using this

end MathlibExtTest.Probability.MarkovChain.AbsorptionExpansion
