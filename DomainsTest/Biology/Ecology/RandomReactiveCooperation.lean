/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RandomReactiveCooperation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the mean cooperation of random reactive strategies

Check that the hypothesis on `C` can be met, the long-run cooperation probabilities of
unconditional and generous strategies, and that Tit-for-Tat against itself has none, as the limit
depends on the first outcome. Check the population average for two players and for one, and that
the update with mutation probability `0` is the imitation step. Finally apply the main theorem to
two coordinates of a population drawn from the product of uniform laws.
-/

namespace DomainsTest.Biology.Ecology.RandomReactiveCooperation

open Filter Matrix MeasureTheory ProbabilityTheory Topology unitInterval
open Domains.Biology.Ecology.RandomReactiveCooperation
  Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
  WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

-- Some function meets the hypothesis on `C`: take the long-run probability where it exists.
example : ∃ C : I × I → I × I → ℝ, ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c := by
  classical
  refine ⟨fun s₁ s₂ => if h : ∃ c, HasLongRunCooperation s₁ s₂ c then h.choose else 0, ?_⟩
  intro s₁ s₂ c hc
  have h : ∃ c, HasLongRunCooperation s₁ s₂ c := ⟨c, hc⟩
  dsimp only
  rw [dite_eq_left h]
  exact h.choose_spec.unique hc

-- ALLD `(0, 0)` never cooperates in the long run, whatever the co-player does.
example (s : I × I) : HasLongRunCooperation (0, 0) s 0 := by
  have h := hasLongRunCooperation_of_abs_mul_lt_one (s₁ := (0, 0)) (s₂ := s) (by simp)
  simpa using h

-- ALLC `(1, 1)` always cooperates in the long run.
example (s : I × I) : HasLongRunCooperation (1, 1) s 1 := by
  have h := hasLongRunCooperation_of_abs_mul_lt_one (s₁ := (1, 1)) (s₂ := s) (by simp)
  simpa using h

-- Generous Tit-for-Tat `(1, 1/2)` against ALLD cooperates half the time in the long run.
example : HasLongRunCooperation (1, ⟨1 / 2, by norm_num, by norm_num⟩) (0, 0) (1 / 2) := by
  have h := hasLongRunCooperation_of_abs_mul_lt_one
    (s₁ := (1, ⟨1 / 2, by norm_num, by norm_num⟩)) (s₂ := (0, 0)) (by simp)
  norm_num at h
  exact h

-- Tit-for-Tat `(1, 0)` against itself has no long-run cooperation probability: from `CC` both
-- players cooperate forever, from `DD` both defect forever.
example : ¬ ∃ c, HasLongRunCooperation (1, 0) (1, 0) c := by
  rintro ⟨c, hc⟩
  let M := markovMatrix ![((1 : I) : ℝ), ((0 : I) : ℝ), ((1 : I) : ℝ), ((0 : I) : ℝ)]
    ![((1 : I) : ℝ), ((0 : I) : ℝ), ((1 : I) : ℝ), ((0 : I) : ℝ)]
  let w (k : Fin 4) : Fin 4 → ℝ :=
    (Convexity.StdSimplex.single k : Convexity.StdSimplex ℝ _).weights
  have hfix (k : Fin 4) (hk : k = 0 ∨ k = 3) (t : ℕ) : w k ᵥ* M ^ t = w k := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ, ← vecMul_vecMul, ih]
      ext j
      rcases hk with rfl | rfl <;> fin_cases j <;>
        simp [w, M, vecMul, dotProduct, markovMatrix_apply, Finsupp.single_apply]
  have hCC : Tendsto (fun t => (w 0 ᵥ* M ^ t) 0 + (w 0 ᵥ* M ^ t) 1) atTop (𝓝 c) := hc _
  have hDD : Tendsto (fun t => (w 3 ᵥ* M ^ t) 0 + (w 3 ᵥ* M ^ t) 1) atTop (𝓝 c) := hc _
  simp only [hfix 0 (Or.inl rfl), hfix 3 (Or.inr rfl)] at hCC hDD
  have h1 := tendsto_const_nhds_iff.1 hCC
  have h0 := tendsto_const_nhds_iff.1 hDD
  simp [w] at h1 h0
  linarith

-- For two players, the population average is the mean of the two cooperation rates.
example (C : I × I → I × I → ℝ) (x : Fin 2 → I × I) :
    populationCooperation C x = (C (x 0) (x 1) + C (x 1) (x 0)) / 2 := by
  have hoff : (Finset.univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
  rw [populationCooperation, hoff, Finset.sum_pair (by decide), Finset.card_pair (by decide)]
  norm_num

-- A single player has no co-player, and the average is `0` by convention.
example (C : I × I → I × I → ℝ) (x : Fin 1 → I × I) : populationCooperation C x = 0 := by
  simp [populationCooperation]

-- With mutation probability `0`, the update is the imitation step.
example (N : ℕ) (κ : Kernel (Fin N → I × I) (Fin N → I × I)) (ν : Measure (Fin N → I × I)) :
    populationUpdate 0 κ ν = ν.bind κ := by
  simp [populationUpdate]

-- Two coordinates of a population drawn from the product of uniform laws are independent and
-- uniform, so the main theorem applies to them.
example {C : I × I → I × I → ℝ} (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c) :
    ∫ x : Fin 2 → I × I, C (x 0) (x 1) ∂(Measure.pi fun _ => volume) = 1 / 2 := by
  have hind : iIndepFun (fun k (x : Fin 2 → I × I) => x k)
      (Measure.pi fun _ => (volume : Measure (I × I))) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  exact (random_reactive_cooperation_eq_half hC).1 _ _ _ _
    (measurePreserving_eval (fun _ => (volume : Measure (I × I))) 0).hasLaw
    (measurePreserving_eval (fun _ => (volume : Measure (I × I))) 1).hasLaw
    (hind.indepFun (by decide))

-- For three players, the population average has mean `1/2` under the product of uniform laws,
-- which is the only stationary law of the update with mutation probability `1`.
example {C : I × I → I × I → ℝ} (hC : ∀ s₁ s₂ c, HasLongRunCooperation s₁ s₂ c → C s₁ s₂ = c)
    (κ : Kernel (Fin 3 → I × I) (Fin 3 → I × I)) :
    populationUpdate 1 κ (Measure.pi fun _ => volume) = (Measure.pi fun _ => volume) ∧
      ∫ x, populationCooperation C x ∂(Measure.pi fun _ : Fin 3 => (volume : Measure (I × I))) =
        1 / 2 := by
  obtain ⟨hstat, hmean⟩ := (random_reactive_cooperation_eq_half.{0} hC).2 3 (by norm_num) κ
  exact ⟨(hstat _ inferInstance).2 rfl, hmean⟩

end DomainsTest.Biology.Ecology.RandomReactiveCooperation
