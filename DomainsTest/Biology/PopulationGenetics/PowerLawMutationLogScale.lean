/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.PowerLawMutationLogScale

/-!
# Tests for the power-law mutation model

One trait with a self-loop in the graph, `b = 2`, `d = 1`, `c = 1` and the mutation law `δ`:

* the model satisfies the conditions of `Model`;
* the graph distance from the trait to itself is `0`, and the initial exponent of the set
  `{trait}` is `1`;
* `n = 1` is a nonnegative equilibrium of the Lotka–Volterra system of `{trait}` with the
  invasion fitness `0` of the resident, and the point `1` is a fixed point of its field.

Two traits, a resident `0` (`b = 2`, `d = 1`) and an invader `1` (`b = 3`, `d = 1`) at distance
`1`, both with self-competition `1` and the mutation law `δ₁`, with `α = 5/2`: in the first phase
from the exponents `(1, 3/5)` and the resident equilibrium `(1, 0)`, the arrival times are all `0`
(both traits are present), and the phase exponent of the invader is `3/5 + t` (its invasion
fitness is `1`, the attenuated exponent of the resident is `3/5`).
-/

open Set
open scoped ENNReal
open Domains.Biology.PopulationGenetics.PowerLawMutationLogScale

namespace DomainsTest.Biology.PopulationGenetics.PowerLawMutationLogScale

/-- The model with one trait and a self-loop. -/
noncomputable def model : Model Unit where
  E _ _ := True
  b _ := 2
  d _ := 1
  c _ _ := 1
  m _ _ := 1
  b_nonneg _ := by norm_num
  d_nonneg _ := by norm_num
  c_nonneg _ _ := by norm_num
  c_diag_pos _ := by norm_num
  m_nonneg _ _ := by norm_num
  m_sum _ := by simp
  m_pos_iff _ _ := by simp

/-- The distance from the trait to itself is `0`. -/
theorem graphDist_self : graphDist model () () = 0 := by
  have h : Reach model 0 () () := rfl
  unfold graphDist
  exact le_zero_iff.1 (iInf_le_of_le 0 (iInf_le_of_le h (by simp)))

/-- The initial exponent of the set `{trait}` is `1`. -/
example (α : ℝ) : initialExponent model α {()} () = 1 := by
  have h : graphDistSet model {()} () = 0 := by
    simp [graphDistSet, graphDist_self]
  simp [initialExponent, h]

/-- `n = 1` is a nonnegative equilibrium of the Lotka–Volterra system of `{trait}`. -/
example : IsLVEquilibrium model {()} (fun _ => 1) := by
  refine ⟨?_, fun w hw => absurd (by simp) hw, fun _ => zero_le_one⟩
  funext w
  simp [lvField, model]
  norm_num

/-- The resident has the invasion fitness `0` at the equilibrium. -/
example : invasionFitness model (fun _ => 1) () = 0 := by
  simp [invasionFitness, model]
  norm_num

/-! ### The first phase of two traits -/

/-- The model with a resident `0` and an invader `1`; every trait mutates into the invader. -/
noncomputable def model2 : Model (Fin 2) where
  E _ w := w = 1
  b := ![2, 3]
  d := ![1, 1]
  c _ _ := 1
  m _ w := if w = 1 then 1 else 0
  b_nonneg i := by fin_cases i <;> norm_num
  d_nonneg i := by fin_cases i <;> norm_num
  c_nonneg _ _ := by norm_num
  c_diag_pos _ := by norm_num
  m_nonneg _ w := by split_ifs <;> norm_num
  m_sum v := by simp
  m_pos_iff _ w := by split_ifs with h <;> simp [h]

/-- The distance from the invader to itself is `0`. -/
theorem graphDist_model2_one_one : graphDist model2 1 1 = 0 := by
  have h : Reach model2 0 (1 : Fin 2) 1 := rfl
  unfold graphDist
  exact le_zero_iff.1 (iInf_le_of_le 0 (iInf_le_of_le h (by simp)))

/-- The distance from the resident to the invader is `1`. -/
theorem graphDist_model2_zero_one : graphDist model2 0 1 = 1 := by
  have h : Reach model2 1 (0 : Fin 2) 1 := ⟨1, rfl, rfl⟩
  unfold graphDist
  refine le_antisymm (iInf_le_of_le 1 (iInf_le_of_le h (by simp)))
    (le_iInf fun n => le_iInf fun hn => ?_)
  cases n with
  | zero =>
    have h01 : (0 : Fin 2) = 1 := hn
    exact absurd h01 (by decide)
  | succ n => simp

/-- Both traits are present at the start of the phase: the arrival times are `0`. -/
example : IsArrivalTimes model2 (5 / 2) ![1, 3 / 5] ![1, 0] 0 (fun _ => 0) := by
  intro w
  fin_cases w <;> simp

/-- The invasion fitness of the invader against the resident equilibrium `(1, 0)` is `1`. -/
theorem invasionFitness_model2_one : invasionFitness model2 ![1, 0] 1 = 1 := by
  simp [invasionFitness, model2, Fin.sum_univ_two]
  norm_num

/-- The invasion fitness of the resident against its own equilibrium is `0`. -/
theorem invasionFitness_model2_zero : invasionFitness model2 ![1, 0] 0 = 0 := by
  simp [invasionFitness, model2, Fin.sum_univ_two]
  norm_num

/-- The phase exponent of the invader at the time `1/5` is `4/5 = 3/5 + 1/5`. -/
example : phaseExponent model2 (5 / 2) ![1, 3 / 5] ![1, 0] (fun _ => 0) 1 (1 / 5) = 4 / 5 := by
  have h1 : graphDist model2 1 1 ≠ ⊤ := by rw [graphDist_model2_one_one]; simp
  unfold phaseExponent
  have : Nonempty {u : Fin 2 // graphDist model2 u 1 ≠ ⊤} := ⟨⟨1, h1⟩⟩
  refine le_antisymm (max_le (ciSup_le ?_) (by norm_num))
    (le_max_of_le_left (le_ciSup_of_le (Set.finite_range _).bddAbove ⟨1, h1⟩ ?_))
  · rintro ⟨u, hu⟩
    fin_cases u
    · simp [invasionFitness_model2_zero, graphDist_model2_zero_one]
      norm_num
    · simp [invasionFitness_model2_one, graphDist_model2_one_one]
      norm_num
  · simp [invasionFitness_model2_one, graphDist_model2_one_one]
    norm_num

/-! ### A trait that never arises -/

/-- Three traits in a chain `0 → 1 → 2 → 2`: a resident `0`, a trait `1` with the negative invasion
fitness `-1`, and a trait `2` that can arise only from `1`. -/
noncomputable def model3 : Model (Fin 3) where
  E v w := (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 2)
  b := ![2, 1, 1]
  d := ![1, 1, 1]
  c _ _ := 1
  m v w := if (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 2) then 1 else 0
  b_nonneg i := by fin_cases i <;> norm_num
  d_nonneg i := by fin_cases i <;> norm_num
  c_nonneg _ _ := by norm_num
  c_diag_pos _ := by norm_num
  m_nonneg _ _ := by split_ifs <;> norm_num
  m_sum v := by fin_cases v <;> simp
  m_pos_iff _ _ := by split_ifs with h <;> simp [h]

/-- No walk leaves the trait `2`. -/
theorem not_reach_model3 (n : ℕ) : ¬ Reach model3 n (2 : Fin 3) 1 := by
  induction n with
  | zero =>
    intro h
    have h21 : (2 : Fin 3) = 1 := h
    exact absurd h21 (by decide)
  | succ n ih =>
    rintro ⟨u, hE, hR⟩
    have hu : u = 2 := by
      rcases hE with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
    subst hu
    exact ih hR

/-- The trait `1` is not reachable from the trait `2`. -/
theorem graphDist_model3_two_one : graphDist model3 2 1 = ⊤ := by
  unfold graphDist
  exact iInf_eq_top.2 fun n => iInf_eq_top.2 fun h => absurd h (not_reach_model3 n)

/-- The distance from the resident `0` to the trait `2` is at least `2`. -/
theorem two_le_graphDist_model3_zero_two : 2 ≤ graphDist model3 0 2 := by
  unfold graphDist
  refine le_iInf fun n => le_iInf fun h => ?_
  rcases n with _ | _ | n
  · have h02 : (0 : Fin 3) = 2 := h
    exact absurd h02 (by decide)
  · obtain ⟨u, hE, hR⟩ := h
    have hu : u = 2 := hR
    subst hu
    rcases hE with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · exact_mod_cast (by omega : 2 ≤ n + 1 + 1)

/-- The distance from the trait `2` to itself is `0`. -/
theorem graphDist_model3_two_two : graphDist model3 2 2 = 0 := by
  have h : Reach model3 0 (2 : Fin 3) 2 := rfl
  unfold graphDist
  exact le_zero_iff.1 (iInf_le_of_le 0 (iInf_le_of_le h (by simp)))

/-- The distance from the resident `0` to the trait `1` is `1`. -/
theorem graphDist_model3_zero_one : graphDist model3 0 1 = 1 := by
  have h : Reach model3 1 (0 : Fin 3) 1 := ⟨1, Or.inl ⟨rfl, rfl⟩, rfl⟩
  unfold graphDist
  refine le_antisymm (iInf_le_of_le 1 (iInf_le_of_le h (by simp)))
    (le_iInf fun n => le_iInf fun hn => ?_)
  cases n with
  | zero =>
    have h01 : (0 : Fin 3) = 1 := hn
    exact absurd h01 (by decide)
  | succ n => simp

/-- The distance from the trait `1` to itself is `0`. -/
theorem graphDist_model3_one_one : graphDist model3 1 1 = 0 := by
  have h : Reach model3 0 (1 : Fin 3) 1 := rfl
  unfold graphDist
  exact le_zero_iff.1 (iInf_le_of_le 0 (iInf_le_of_le h (by simp)))

/-- The invasion fitness of the resident `0` against its equilibrium `(1, 0, 0)` is `0`. -/
theorem invasionFitness_model3_zero : invasionFitness model3 ![1, 0, 0] 0 = 0 := by
  simp [invasionFitness, model3, Fin.sum_univ_three]
  norm_num

/-- The invasion fitness of the trait `1` against the resident `0` is `-1`. -/
theorem invasionFitness_model3_one : invasionFitness model3 ![1, 0, 0] 1 = -1 := by
  simp [invasionFitness, model3, Fin.sum_univ_three]

/-- The trait `2`, absent at the start of the first phase, never arises: the exponent of its only
in-neighbour `1` is `1/3` for all `t ≥ 0`, below `1 / α = 2/3`. Extrapolated backwards, the
formula `1/3 - t` would reach `2/3` at `t = -1/3`, and `ofReal (-1/3) = 0 ≥ σ`: the condition
`0 ≤ t` of `IsArrivalTimes` excludes this spurious arrival at time `0`. -/
theorem arrival_model3_two {τ : Fin 3 → ℝ≥0∞}
    (h : IsArrivalTimes model3 (3 / 2) ![1, 1 / 3, 0] ![1, 0, 0] 0 τ) : τ 2 = ⊤ := by
  have h1 : τ 1 = 0 := by
    have h1' := h 1
    simpa using h1'
  have hF : ∀ t : ℝ, 0 ≤ t →
      phaseExponent model3 (3 / 2) ![1, 1 / 3, 0] ![1, 0, 0] τ 1 t = 1 / 3 := by
    intro t ht
    have h0 : graphDist model3 0 1 ≠ ⊤ := by rw [graphDist_model3_zero_one]; simp
    have h1' : graphDist model3 1 1 ≠ ⊤ := by rw [graphDist_model3_one_one]; simp
    unfold phaseExponent
    have : Nonempty {u : Fin 3 // graphDist model3 u 1 ≠ ⊤} := ⟨⟨0, h0⟩⟩
    refine le_antisymm (max_le (ciSup_le ?_) (by norm_num))
      (le_max_of_le_left (le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, h0⟩ ?_))
    · rintro ⟨u, hu⟩
      fin_cases u
      · simp [invasionFitness_model3_zero, graphDist_model3_zero_one]
        norm_num
      · simp [invasionFitness_model3_one, graphDist_model3_one_one, h1]
        linarith
      · exact absurd graphDist_model3_two_one hu
    · simp [invasionFitness_model3_zero, graphDist_model3_zero_one]
      norm_num
  have h2 := h 2
  have hr : (![1, 1 / 3, 0] : Fin 3 → ℝ) 2 = 0 := by simp
  simp only [hr, ↓reduceIte] at h2
  rw [h2]
  refine iInf_eq_top.2 fun t => iInf_eq_top.2 fun hP => ?_
  obtain ⟨ht, _, u, hu, hpe⟩ := hP
  have hu1 : u = 1 := by
    fin_cases u
    · have hu0 : graphDist model3 0 2 = 1 := hu
      have h2le := two_le_graphDist_model3_zero_two
      rw [hu0] at h2le
      norm_num at h2le
    · rfl
    · have hu2 : graphDist model3 2 2 = 1 := hu
      rw [graphDist_model3_two_two] at hu2
      norm_num at hu2
  subst hu1
  rw [hF t ht] at hpe
  norm_num at hpe

end DomainsTest.Biology.PopulationGenetics.PowerLawMutationLogScale
