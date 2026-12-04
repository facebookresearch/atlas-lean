/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RecurrentTumourClones
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the recurrence model of resistant tumour clones

Concrete values of the deterministic quantities at `r₀ = 0`, `d₀ = 1`, `r₁ = 1`, `d₁ = 0`,
`α = 1 / 2` (so `λ₀ = -1`, `λ₁ = 1` and `Φ₁¹(t) = sinh t`), values of the Simpson index, a
marginal of the noise law, and the random quantities of the model at explicit noises: with one
sensitive cell (`n = 1`), one noise without mutations, one with a single clone that lives on
`[1, 4)`, and one with a single clone that never goes extinct; with four sensitive cells
(`n = 4`, per-cell mutation rate `1 / 2`), noises where four or two founders mutate.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.RecurrentTumourClones

open MeasureTheory Real Domains.Biology.CancerGenomics
open Domains.Biology.CancerGenomics.RecurrentTumourClones
open scoped unitInterval

/-! ### Parameters and deterministic quantities -/

/-- The test parameters `r₀ = 0`, `d₀ = 1`, `r₁ = 1`, `d₁ = 0`, `α = 1 / 2`. -/
private noncomputable def P₁ : Params := ⟨0, 1, 1, 0, 1 / 2⟩

example : P₁.netRate₀ = -1 := by norm_num [P₁, Params.netRate₀]
example : P₁.netRate₀ ≠ 0 := by norm_num [P₁, Params.netRate₀]
example : P₁.netRate₁ = 1 := by norm_num [P₁, Params.netRate₁]
example : P₁.netRate₁ ≠ -1 := by norm_num [P₁, Params.netRate₁]

private lemma meanResistant_P₁ (t : ℝ) : meanResistant P₁ 1 t = sinh t := by
  rw [meanResistant_eq_sub, sinh_eq]
  norm_num [P₁, Params.netRate₀, Params.netRate₁]

example : meanResistant P₁ 1 0 = 0 := meanResistant_zero P₁ 1
example : meanResistant P₁ 1 (arsinh 1) = 1 := by rw [meanResistant_P₁, sinh_arsinh]
example : meanResistant P₁ 1 1 ≠ 0 := by
  rw [meanResistant_P₁]
  exact (sinh_pos_iff.2 one_pos).ne'

private lemma recurrenceScale_P₁ : recurrenceScale P₁ 1 = arsinh 1 := by
  obtain ⟨-, -, huniq⟩ := recurrenceScale_spec (P := P₁) le_rfl
    (by norm_num [P₁, Params.netRate₀]) (by norm_num [P₁, Params.netRate₁])
  exact (huniq (arsinh 1) (by rw [meanResistant_P₁, sinh_arsinh]; norm_num)).symm

example : recurrenceScale P₁ 1 = arsinh 1 := recurrenceScale_P₁
example : recurrenceScale P₁ 1 ≠ 0 := by
  rw [recurrenceScale_P₁]
  exact (arsinh_pos_iff.2 one_pos).ne'

example : cloneNumberLimit P₁ = 1 := by
  norm_num [cloneNumberLimit, P₁, Params.netRate₀, Params.netRate₁]
example : cloneNumberLimit P₁ ≠ 2 := by
  norm_num [cloneNumberLimit, P₁, Params.netRate₀, Params.netRate₁]
example : simpsonLimit P₁ = 8 / 3 := by
  norm_num [simpsonLimit, P₁, Params.netRate₀, Params.netRate₁]
example : simpsonLimit P₁ ≠ 1 := by
  norm_num [simpsonLimit, P₁, Params.netRate₀, Params.netRate₁]

/-! ### The Simpson index -/

example : simpsonIndex ![1, 1] = 1 / 2 := by
  simp only [simpsonIndex, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  norm_num
example : simpsonIndex ![1, 1] ≠ 1 := by
  simp only [simpsonIndex, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  norm_num
example : simpsonIndex ![1, 2] = 5 / 9 := by
  simp only [simpsonIndex, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  norm_num
example : simpsonIndex ![3, 0] = 1 := by
  simp only [simpsonIndex, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  norm_num
example : simpsonIndex (fun _ : Fin 3 => 0) = 0 := by
  simp [simpsonIndex]
example : simpsonIndex ![3, 0] = 1 :=
  (simpsonIndex_eq_one_iff ![3, 0] (by decide)).2 ⟨0, by decide⟩
example : simpsonIndex ![1, 2] ≠ 1 := fun h => by
  obtain ⟨i, hi⟩ := (simpsonIndex_eq_one_iff ![1, 2] (by decide)).1 h
  fin_cases i <;> simp at hi

example : (relativeSizes ![1, 3] (by decide)).weights 0 = 1 / 4 := by
  rw [relativeSizes_weights, Fin.sum_univ_two]
  norm_num
example : (relativeSizes ![1, 3] (by decide)).weights 1 ≠ 1 / 2 := by
  rw [relativeSizes_weights, Fin.sum_univ_two]
  norm_num

/-! ### The noise law -/

example : noiseLaw Set.univ = 1 := measure_univ
example : noiseLaw ≠ 0 := IsProbabilityMeasure.ne_zero noiseLaw

/-! ### Three explicit noises with one sensitive cell -/

/-- The point `e^(-a)` of `[0, 1]`, for `a ≥ 0`. -/
private noncomputable def expI (a : ℝ) (ha : 0 ≤ a) : I :=
  ⟨exp (-a), (exp_pos _).le, exp_le_one_iff.2 (by linarith)⟩

private lemma log_expI (a : ℝ) (ha : 0 ≤ a) : Real.log (expI a ha : ℝ) = -a :=
  log_exp _

/-- Sensitive cells live `2` time units and never divide. -/
private noncomputable def sens : BirthDeathTumourTree.Noise := fun _ => (expI 2 (by norm_num), 1, 0)

/-- The first mutation gap of every cell is `1`, the later gaps are `5`. -/
private noncomputable def clockOne : BirthDeathTumourTree.Cell → ℕ → I :=
  fun _ k => if k = 0 then expI 1 (by norm_num) else expI 5 (by norm_num)

/-- Every mutation gap is `5`. -/
private noncomputable def clockNone : BirthDeathTumourTree.Cell → ℕ → I :=
  fun _ _ => expI 5 (by norm_num)

/-- Resistant cells live `3` time units and never divide. -/
private noncomputable def resShort : BirthDeathTumourTree.Cell × ℕ → BirthDeathTumourTree.Noise :=
  fun _ _ => (expI 3 (by norm_num), 1, 0)

/-- Resistant cells live `1` time unit and always divide. -/
private noncomputable def resForever :
    BirthDeathTumourTree.Cell × ℕ → BirthDeathTumourTree.Noise :=
  fun _ _ => (expI 1 (by norm_num), 0, 0)

private noncomputable def ω₀ : Noise := (sens, clockNone, resShort)
private noncomputable def ω₁ : Noise := (sens, clockOne, resShort)
private noncomputable def ω₂ : Noise := (sens, clockOne, resForever)

/-- The only mutant clone of `ω₁` and `ω₂`. -/
private def q₀ : BirthDeathTumourTree.Cell × ℕ := ((0, []), 0)

theorem isBorn_iff_of_not_divides {N : ℕ} {b d : ℝ} {ω : BirthDeathTumourTree.Noise}
    (h : ∀ c, ¬ BirthDeathTumourTree.Divides b d ω c) (i : ℕ) (p : List Bool) :
    BirthDeathTumourTree.IsBorn N b d ω i p ↔ i < N ∧ p = [] := by
  cases p with
  | nil => simp [BirthDeathTumourTree.IsBorn]
  | cons x p => simp [BirthDeathTumourTree.IsBorn, h]

theorem isAlive_iff_of_not_divides {b d : ℝ} {ω : BirthDeathTumourTree.Noise}
    (h : ∀ c, ¬ BirthDeathTumourTree.Divides b d ω c) (t : ℝ) (c : BirthDeathTumourTree.Cell) :
    BirthDeathTumourTree.IsAlive 1 b d ω t c ↔
      c = (0, []) ∧ 0 ≤ t ∧ t < BirthDeathTumourTree.lifetime b d ω (0, []) := by
  obtain ⟨i, p⟩ := c
  constructor
  · rintro ⟨⟨hb, h0⟩, h1⟩
    obtain ⟨hi, rfl⟩ := (isBorn_iff_of_not_divides h i p).1 hb
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact ⟨rfl, by simpa [BirthDeathTumourTree.birthTime] using h0,
      by simpa [BirthDeathTumourTree.birthTime] using h1⟩
  · rintro ⟨hc, h0, h1⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    exact ⟨⟨(isBorn_iff_of_not_divides h 0 []).2 ⟨Nat.one_pos, rfl⟩,
      by simpa [BirthDeathTumourTree.birthTime] using h0⟩,
      by simpa [BirthDeathTumourTree.birthTime] using h1⟩

theorem popSize_of_not_divides {b d : ℝ} {ω : BirthDeathTumourTree.Noise}
    (h : ∀ c, ¬ BirthDeathTumourTree.Divides b d ω c) (t : ℝ) :
    BirthDeathTumourTree.popSize 1 b d t ω =
      if 0 ≤ t ∧ t < BirthDeathTumourTree.lifetime b d ω (0, []) then 1 else 0 := by
  unfold BirthDeathTumourTree.popSize
  split_ifs with ht
  · have hS : {c | BirthDeathTumourTree.IsAlive 1 b d ω t c} =
        {((0, []) : BirthDeathTumourTree.Cell)} := by
      ext c
      simp [isAlive_iff_of_not_divides h, ht]
    rw [hS, Set.ncard_singleton]
  · have hS : {c | BirthDeathTumourTree.IsAlive 1 b d ω t c} = ∅ :=
      Set.subset_empty_iff.1 fun c hc => ht ((isAlive_iff_of_not_divides h t c).1 hc).2
    rw [hS, Set.ncard_empty]

theorem survives_iff_of_not_divides {b d : ℝ} {ω : BirthDeathTumourTree.Noise}
    (h : ∀ c, ¬ BirthDeathTumourTree.Divides b d ω c) (t : ℝ) :
    ω ∈ BirthDeathTumourTree.Survives 1 b d t ↔
      0 ≤ t ∧ t < BirthDeathTumourTree.lifetime b d ω (0, []) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ((isAlive_iff_of_not_divides h t c).1 hc).2
  · intro ht
    exact ⟨(0, []), (isAlive_iff_of_not_divides h t _).2 ⟨rfl, ht⟩⟩

private lemma sens_not_divides (c : BirthDeathTumourTree.Cell) :
    ¬ BirthDeathTumourTree.Divides P₁.r₀ P₁.d₀ sens c := by
  simp [BirthDeathTumourTree.Divides, sens, P₁]

private lemma sens_lifetime (c : BirthDeathTumourTree.Cell) :
    BirthDeathTumourTree.lifetime P₁.r₀ P₁.d₀ sens c = 2 := by
  simp only [BirthDeathTumourTree.lifetime, sens, log_expI]
  norm_num [P₁]

private lemma resShort_not_divides (q : BirthDeathTumourTree.Cell × ℕ)
    (c : BirthDeathTumourTree.Cell) :
    ¬ BirthDeathTumourTree.Divides P₁.r₁ P₁.d₁ (resShort q) c := by
  simp [BirthDeathTumourTree.Divides, resShort, P₁]

private lemma resShort_lifetime (q : BirthDeathTumourTree.Cell × ℕ)
    (c : BirthDeathTumourTree.Cell) :
    BirthDeathTumourTree.lifetime P₁.r₁ P₁.d₁ (resShort q) c = 3 := by
  simp only [BirthDeathTumourTree.lifetime, resShort, log_expI]
  norm_num [P₁]

private lemma sum_gaps {clock : BirthDeathTumourTree.Cell → ℕ → I} {g₀ g : ℝ}
    {c : BirthDeathTumourTree.Cell} (h₀ : -Real.log (clock c 0 : ℝ) = g₀)
    (h : ∀ j, -Real.log (clock c (j + 1) : ℝ) = g) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), -Real.log (clock c j : ℝ) / ((1 : ℕ) : ℝ) ^ (-P₁.α) =
      g₀ + k * g := by
  simp only [Nat.cast_one, one_rpow, div_one]
  rw [Finset.sum_range_succ', h₀]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

private lemma mutationTime_eq {ω : Noise} (h₁ : ω.1 = sens) {g₀ g : ℝ}
    (h₀ : -Real.log (ω.2.1 (0, []) 0 : ℝ) = g₀)
    (h : ∀ j, -Real.log (ω.2.1 (0, []) (j + 1) : ℝ) = g) (k : ℕ) :
    mutationTime P₁ 1 ω (0, []) k = g₀ + k * g := by
  rw [mutationTime, sum_gaps h₀ h k, h₁]
  simp [BirthDeathTumourTree.birthTime]

private lemma clockOne_zero : -Real.log (clockOne (0, []) 0 : ℝ) = 1 := by
  simp [clockOne, log_expI]

private lemma clockOne_succ (j : ℕ) : -Real.log (clockOne (0, []) (j + 1) : ℝ) = 5 := by
  simp [clockOne, log_expI]

private lemma clockNone_log (j : ℕ) : -Real.log (clockNone (0, []) j : ℝ) = 5 := by
  simp [clockNone, log_expI]

private lemma isMutant_iff_of_clockOne {ω : Noise} (h₁ : ω.1 = sens) (h₂ : ω.2.1 = clockOne)
    (q : BirthDeathTumourTree.Cell × ℕ) : IsMutant P₁ 1 ω q ↔ q = q₀ := by
  obtain ⟨⟨i, p⟩, k⟩ := q
  have hm := mutationTime_eq h₁ (h₂ ▸ clockOne_zero) (fun j => h₂ ▸ clockOne_succ j) k
  simp only [IsMutant, h₁, isBorn_iff_of_not_divides sens_not_divides, Nat.lt_one_iff, q₀,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, hk⟩
    rw [hm, sens_lifetime] at hk
    simp only [BirthDeathTumourTree.birthTime, zero_add] at hk
    have : (k : ℝ) < 1 := by linarith
    exact ⟨⟨rfl, rfl⟩, by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)⟩
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    rw [hm, sens_lifetime]
    simp only [BirthDeathTumourTree.birthTime]
    norm_num

private lemma not_isMutant_ω₀ (q : BirthDeathTumourTree.Cell × ℕ) : ¬ IsMutant P₁ 1 ω₀ q := by
  obtain ⟨⟨i, p⟩, k⟩ := q
  have h1 : ω₀.1 = sens := rfl
  simp only [IsMutant, h1, isBorn_iff_of_not_divides sens_not_divides, Nat.lt_one_iff, not_and]
  rintro ⟨rfl, rfl⟩
  have hm := mutationTime_eq (ω := ω₀) rfl (clockNone_log 0) (fun j => clockNone_log (j + 1)) k
  rw [hm]
  change ¬ (5 + (k : ℝ) * 5 < BirthDeathTumourTree.birthTime P₁.r₀ P₁.d₀ sens 0 [] +
    BirthDeathTumourTree.lifetime P₁.r₀ P₁.d₀ sens (0, []))
  rw [sens_lifetime]
  simp only [BirthDeathTumourTree.birthTime, not_lt]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma cloneSize_ω₁ (t : ℝ) (q : BirthDeathTumourTree.Cell × ℕ) :
    cloneSize P₁ 1 t ω₁ q = if q = q₀ ∧ 0 ≤ t - 1 ∧ t - 1 < 3 then 1 else 0 := by
  by_cases hq : q = q₀
  · subst hq
    have hm : mutationTime P₁ 1 ω₁ (0, []) 0 = 1 := by
      rw [mutationTime_eq (ω := ω₁) rfl clockOne_zero clockOne_succ 0]
      norm_num
    have hq : IsMutant P₁ 1 ω₁ ((0, []), 0) := (isMutant_iff_of_clockOne rfl rfl _).2 rfl
    simp only [cloneSize, hq, ↓reduceIte, q₀, hm, true_and]
    rw [show ω₁.2.2 ((0, []), 0) = resShort ((0, []), 0) from rfl,
      popSize_of_not_divides (resShort_not_divides _), resShort_lifetime]
  · have hq' : ¬ IsMutant P₁ 1 ω₁ q := fun h => hq ((isMutant_iff_of_clockOne rfl rfl q).1 h)
    simp [cloneSize, hq', hq]

private lemma resistantSize_ω₁ (t : ℝ) :
    resistantSize P₁ 1 t ω₁ = if 0 ≤ t - 1 ∧ t - 1 < 3 then 1 else 0 := by
  rw [resistantSize, finsum_eq_single _ q₀ fun q hq => by simp [cloneSize_ω₁, hq]]
  simp [cloneSize_ω₁]

private lemma cloneSize_ω₀ (t : ℝ) (q : BirthDeathTumourTree.Cell × ℕ) :
    cloneSize P₁ 1 t ω₀ q = 0 := by
  simp [cloneSize, not_isMutant_ω₀ q]

private lemma resistantSize_ω₀ (t : ℝ) : resistantSize P₁ 1 t ω₀ = 0 := by
  simp [resistantSize, cloneSize_ω₀]

private lemma mutationTime_q₀ {ω : Noise} (h₁ : ω.1 = sens) (h₂ : ω.2.1 = clockOne) :
    mutationTime P₁ 1 ω q₀.1 q₀.2 = 1 := by
  change mutationTime P₁ 1 ω (0, []) 0 = 1
  rw [mutationTime_eq h₁ (h₂ ▸ clockOne_zero) (fun j => h₂ ▸ clockOne_succ j)]
  norm_num [q₀]

private lemma isAlive_resForever (m : ℕ) (s : ℝ) (hs : (m : ℝ) ≤ s) (hs' : s < m + 1) :
    BirthDeathTumourTree.IsAlive 1 P₁.r₁ P₁.d₁ (resForever q₀) s (0, List.replicate m false) := by
  have hl : ∀ c, BirthDeathTumourTree.lifetime P₁.r₁ P₁.d₁ (resForever q₀) c = 1 := fun c => by
    simp only [BirthDeathTumourTree.lifetime, resForever, log_expI]
    norm_num [P₁]
  have hdiv : ∀ c, BirthDeathTumourTree.Divides P₁.r₁ P₁.d₁ (resForever q₀) c := fun c => by
    simp [BirthDeathTumourTree.Divides, resForever, P₁]
  have hborn : ∀ k : ℕ, BirthDeathTumourTree.IsBorn 1 P₁.r₁ P₁.d₁ (resForever q₀) 0
      (List.replicate k false) := fun k => by
    induction k with
    | zero => simp [BirthDeathTumourTree.IsBorn]
    | succ k ih => exact ⟨ih, hdiv _⟩
  have htime : ∀ k : ℕ, BirthDeathTumourTree.birthTime P₁.r₁ P₁.d₁ (resForever q₀) 0
      (List.replicate k false) = k := fun k => by
    induction k with
    | zero => simp [BirthDeathTumourTree.birthTime]
    | succ k ih =>
      rw [List.replicate_succ, BirthDeathTumourTree.birthTime, ih, hl]
      push_cast
      ring
  refine ⟨⟨hborn m, ?_⟩, ?_⟩
  · rw [htime]
    exact hs
  · rw [htime, hl]
    exact hs'

private lemma neverExtinct_ω₂ : NeverExtinct P₁ ω₂ q₀ := fun s hs =>
  ⟨_, isAlive_resForever ⌊s⌋₊ s (Nat.floor_le hs) (Nat.lt_floor_add_one s)⟩

private lemma not_neverExtinct_ω₁ : ¬ NeverExtinct P₁ ω₁ q₀ := fun h => by
  have h3 := h 3 (by norm_num)
  rw [show ω₁.2.2 q₀ = resShort q₀ from rfl,
    survives_iff_of_not_divides (resShort_not_divides q₀), resShort_lifetime] at h3
  exact lt_irrefl _ h3.2

/-! ### Tests of the model -/

example : sensitiveSize P₁ 1 1 ω₁ = 1 := by
  rw [sensitiveSize, show ω₁.1 = sens from rfl, popSize_of_not_divides sens_not_divides,
    sens_lifetime]
  norm_num
example : sensitiveSize P₁ 1 3 ω₁ = 0 := by
  rw [sensitiveSize, show ω₁.1 = sens from rfl, popSize_of_not_divides sens_not_divides,
    sens_lifetime]
  norm_num

example : mutationTime P₁ 1 ω₁ (0, []) 0 = 1 := mutationTime_q₀ rfl rfl
example : mutationTime P₁ 1 ω₁ (0, []) 1 = 6 := by
  rw [mutationTime_eq (ω := ω₁) rfl clockOne_zero clockOne_succ 1]
  norm_num

example : IsMutant P₁ 1 ω₁ q₀ := (isMutant_iff_of_clockOne rfl rfl q₀).2 rfl
example : ¬ IsMutant P₁ 1 ω₁ ((0, []), 1) := fun h => by
  have := (isMutant_iff_of_clockOne rfl rfl _).1 h
  simp [q₀] at this
example : ¬ IsMutant P₁ 1 ω₀ q₀ := not_isMutant_ω₀ q₀

example : cloneSize P₁ 1 2 ω₁ q₀ = 1 := by
  rw [cloneSize_ω₁]
  norm_num
example : cloneSize P₁ 1 5 ω₁ q₀ = 0 := by
  rw [cloneSize_ω₁]
  norm_num
example : cloneSize P₁ 1 2 ω₀ q₀ = 0 := cloneSize_ω₀ 2 q₀

example : resistantSize P₁ 1 2 ω₁ = 1 := by
  rw [resistantSize_ω₁]
  norm_num
example : resistantSize P₁ 1 0 ω₁ = 0 := by
  rw [resistantSize_ω₁]
  norm_num
example : resistantSize P₁ 1 1 ω₀ = 0 := resistantSize_ω₀ 1

example : NeverExtinct P₁ ω₂ q₀ := neverExtinct_ω₂
example : ¬ NeverExtinct P₁ ω₁ q₀ := not_neverExtinct_ω₁

example : cloneCount P₁ 1 2 ω₂ = 1 := by
  rw [cloneCount, Set.ncard_eq_one]
  refine ⟨q₀, Set.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · obtain ⟨hm, -, -⟩ := hq
    exact (isMutant_iff_of_clockOne rfl rfl q).1 hm
  · rw [Set.mem_singleton_iff] at hq
    subst hq
    refine ⟨(isMutant_iff_of_clockOne rfl rfl q₀).2 rfl, ?_, neverExtinct_ω₂⟩
    rw [mutationTime_q₀ rfl rfl]
    norm_num
example : cloneCount P₁ 1 2 ω₁ = 0 := by
  have hS : {q | IsMutant P₁ 1 ω₁ q ∧ mutationTime P₁ 1 ω₁ q.1 q.2 < 2 ∧
      NeverExtinct P₁ ω₁ q} = ∅ :=
    Set.subset_empty_iff.1 fun q hq => by
      obtain ⟨hm, -, hn⟩ := hq
      rw [(isMutant_iff_of_clockOne rfl rfl q).1 hm] at hn
      exact not_neverExtinct_ω₁ hn
  rw [cloneCount, hS, Set.ncard_empty]

private lemma aliveCloneCount_ω₁ (t : ℝ) :
    aliveCloneCount P₁ 1 t ω₁ = if 1 < t ∧ t < 4 then 1 else 0 := by
  rw [aliveCloneCount]
  have hq : ∀ q : BirthDeathTumourTree.Cell × ℕ, (IsMutant P₁ 1 ω₁ q ∧
      mutationTime P₁ 1 ω₁ q.1 q.2 < t ∧ ω₁.2.2 q ∈ BirthDeathTumourTree.Survives 1 P₁.r₁ P₁.d₁
        (t - mutationTime P₁ 1 ω₁ q.1 q.2)) ↔ q = q₀ ∧ 1 < t ∧ t < 4 := fun q => by
    rw [isMutant_iff_of_clockOne rfl rfl q]
    constructor
    · rintro ⟨rfl, ht, hs⟩
      rw [mutationTime_q₀ rfl rfl] at ht hs
      rw [show ω₁.2.2 q₀ = resShort q₀ from rfl,
        survives_iff_of_not_divides (resShort_not_divides q₀), resShort_lifetime] at hs
      exact ⟨rfl, ht, by linarith [hs.2]⟩
    · rintro ⟨rfl, ht, ht'⟩
      rw [mutationTime_q₀ rfl rfl, show ω₁.2.2 q₀ = resShort q₀ from rfl,
        survives_iff_of_not_divides (resShort_not_divides q₀), resShort_lifetime]
      exact ⟨rfl, ht, by linarith, by linarith⟩
  split_ifs with ht
  · rw [Set.ncard_eq_one]
    exact ⟨q₀, Set.ext fun q => (hq q).trans (by simp [ht])⟩
  · convert Set.ncard_empty (BirthDeathTumourTree.Cell × ℕ) using 2
    exact Set.subset_empty_iff.1 fun q h => ht ((hq q).1 h).2

example : aliveCloneCount P₁ 1 2 ω₁ = 1 := by
  rw [aliveCloneCount_ω₁]
  norm_num
example : aliveCloneCount P₁ 1 5 ω₁ = 0 := by
  rw [aliveCloneCount_ω₁]
  norm_num

example : simpsonAt P₁ 1 2 ω₁ = 1 := by
  have hs : ∑ᶠ j, (cloneSize P₁ 1 2 ω₁ j : ℝ) = 1 := by
    rw [finsum_eq_single _ q₀ fun q hq => by simp [cloneSize_ω₁, hq]]
    norm_num [cloneSize_ω₁]
  rw [simpsonAt, simpsonIndex, hs, finsum_eq_single _ q₀ fun q hq => by simp [cloneSize_ω₁, hq]]
  norm_num [cloneSize_ω₁]
example : simpsonAt P₁ 1 2 ω₀ = 0 := by
  simp [simpsonAt, simpsonIndex, cloneSize_ω₀]

example : Recurs P₁ 1 ω₁ := ⟨1, by norm_num, by rw [resistantSize_ω₁]; norm_num⟩
example : ¬ Recurs P₁ 1 ω₀ := by
  rintro ⟨t, -, ht⟩
  rw [resistantSize_ω₀] at ht
  exact absurd ht (by norm_num)

example : recurrenceTime P₁ 1 ω₁ = 1 := by
  have hset : {t : ℝ | 0 ≤ t ∧ 1 ≤ resistantSize P₁ 1 t ω₁} = Set.Ico 1 4 := by
    ext t
    rw [Set.mem_Ico]
    constructor
    · rintro ⟨-, ht⟩
      rw [resistantSize_ω₁] at ht
      split_ifs at ht with h
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact absurd ht (by norm_num)
    · rintro ⟨h1, h4⟩
      refine ⟨by linarith, ?_⟩
      have h : 0 ≤ t - 1 ∧ t - 1 < 3 := ⟨by linarith, by linarith⟩
      rw [resistantSize_ω₁]
      simp [h]
  rw [recurrenceTime, hset, csInf_Ico (by norm_num)]
example : recurrenceTime P₁ 1 ω₀ = 0 := by
  refine recurrenceTime_of_not_recurs ?_
  rintro ⟨t, -, ht⟩
  rw [resistantSize_ω₀] at ht
  exact absurd ht (by norm_num)

/-! ### Marginal of the noise law -/

/-- The point `1 / 2` of `[0, 1]`. -/
private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma noiseLaw_clock_le_half (c : BirthDeathTumourTree.Cell) (k : ℕ) :
    noiseLaw {ω | (ω.2.1 c k : ℝ) ≤ 1 / 2} = ENNReal.ofReal (1 / 2) := by
  have hT : {x : I | (x : ℝ) ≤ 1 / 2} = Set.Iic half := Set.ext fun _ => Iff.rfl
  have hm : MeasurableSet (Function.eval k ⁻¹' Set.Iic half : Set (ℕ → I)) :=
    measurable_pi_apply k measurableSet_Iic
  have hset : {ω : Noise | (ω.2.1 c k : ℝ) ≤ 1 / 2} =
      Set.univ ×ˢ ((Function.eval c ⁻¹' (Function.eval k ⁻¹' Set.Iic half)) ×ˢ Set.univ) := by
    ext ω
    simp only [Set.mem_prod, Set.mem_univ, Set.mem_preimage, Function.eval, true_and, and_true]
    exact Iff.rfl
  rw [hset, noiseLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul,
    mul_one,
    (measurePreserving_eval_infinitePi (fun _ : BirthDeathTumourTree.Cell =>
      Measure.infinitePi fun _ : ℕ => (volume : Measure I)) c).measure_preimage
      hm.nullMeasurableSet,
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) k).measure_preimage
      measurableSet_Iic.nullMeasurableSet,
    unitInterval.volume_Iic]
  rfl

example : noiseLaw {ω | (ω.2.1 (0, []) 0 : ℝ) ≤ 1 / 2} = ENNReal.ofReal (1 / 2) :=
  noiseLaw_clock_le_half _ _
example : noiseLaw {ω | (ω.2.1 (0, []) 0 : ℝ) ≤ 1 / 2} ≠ 1 := by
  rw [noiseLaw_clock_le_half, Ne, ENNReal.ofReal_eq_one]
  norm_num

/-! ### Four sensitive cells -/

private lemma four_rpow : ((4 : ℕ) : ℝ) ^ (-P₁.α) = 1 / 2 := by
  have h : ((4 : ℕ) : ℝ) = 2 ^ (2 : ℝ) := by
    rw [rpow_two]
    norm_num
  rw [h, ← rpow_mul (by norm_num), show (2 : ℝ) * -P₁.α = -1 by norm_num [P₁], rpow_neg_one]
  norm_num

theorem isAlive_iff_founders_of_not_divides {N : ℕ} {b d : ℝ} {ω : BirthDeathTumourTree.Noise}
    (h : ∀ c, ¬ BirthDeathTumourTree.Divides b d ω c) (t : ℝ) (c : BirthDeathTumourTree.Cell) :
    BirthDeathTumourTree.IsAlive N b d ω t c ↔
      c.1 < N ∧ c.2 = [] ∧ 0 ≤ t ∧ t < BirthDeathTumourTree.lifetime b d ω c := by
  obtain ⟨i, p⟩ := c
  constructor
  · rintro ⟨⟨hb, h0⟩, h1⟩
    obtain ⟨hi, rfl⟩ := (isBorn_iff_of_not_divides h i p).1 hb
    exact ⟨hi, rfl, by simpa [BirthDeathTumourTree.birthTime] using h0,
      by simpa [BirthDeathTumourTree.birthTime] using h1⟩
  · rintro ⟨hi, hp, h0, h1⟩
    obtain rfl : p = [] := hp
    exact ⟨⟨(isBorn_iff_of_not_divides h i []).2 ⟨hi, rfl⟩,
      by simpa [BirthDeathTumourTree.birthTime] using h0⟩,
      by simpa [BirthDeathTumourTree.birthTime] using h1⟩

private lemma mutationTime_eq_div {n : ℕ} {a : ℝ} (ha : ((n : ℕ) : ℝ) ^ (-P₁.α) = a)
    {ω : Noise} (h₁ : ω.1 = sens) {c : BirthDeathTumourTree.Cell} (hc : c.2 = []) {g₀ g : ℝ}
    (h₀ : -Real.log (ω.2.1 c 0 : ℝ) = g₀) (h : ∀ j, -Real.log (ω.2.1 c (j + 1) : ℝ) = g)
    (k : ℕ) : mutationTime P₁ n ω c k = (g₀ + k * g) / a := by
  obtain ⟨i, p⟩ := c
  obtain rfl : p = [] := hc
  rw [mutationTime, ha, ← Finset.sum_div, Finset.sum_range_succ', h₀, h₁]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    BirthDeathTumourTree.birthTime, zero_add]
  ring

/-- The first mutation gap is `1 / 4` (in units of `-ln U`) for the first `m` founders and `5`
otherwise; later gaps are `5`. -/
private noncomputable def clockFirst (m : ℕ) : BirthDeathTumourTree.Cell → ℕ → I :=
  fun c k => if k = 0 ∧ c.1 < m then expI (1 / 4) (by norm_num) else expI 5 (by norm_num)

private noncomputable def ωm (m : ℕ) : Noise := (sens, clockFirst m, resShort)

private lemma clockFirst_zero (m i : ℕ) :
    -Real.log (clockFirst m (i, []) 0 : ℝ) = if i < m then 1 / 4 else 5 := by
  by_cases hi : i < m <;> simp [clockFirst, hi, log_expI]

private lemma clockFirst_succ (m : ℕ) (c : BirthDeathTumourTree.Cell) (j : ℕ) :
    -Real.log (clockFirst m c (j + 1) : ℝ) = 5 := by
  simp [clockFirst, log_expI]

private lemma mutationTime_ωm (m i k : ℕ) :
    mutationTime P₁ 4 (ωm m) (i, []) k = ((if i < m then 1 / 4 else 5) + k * 5) / (1 / 2) :=
  mutationTime_eq_div (ω := ωm m) (c := (i, [])) four_rpow rfl rfl (clockFirst_zero m i)
    (fun j => clockFirst_succ m (i, []) j) k

private lemma isMutant_ωm_iff (m : ℕ) (q : BirthDeathTumourTree.Cell × ℕ) :
    IsMutant P₁ 4 (ωm m) q ↔ q.1.2 = [] ∧ q.1.1 < min m 4 ∧ q.2 = 0 := by
  obtain ⟨⟨i, p⟩, k⟩ := q
  have h1 : (ωm m).1 = sens := rfl
  simp only [IsMutant, h1, isBorn_iff_of_not_divides sens_not_divides, lt_min_iff]
  constructor
  · rintro ⟨⟨hi, rfl⟩, hk⟩
    rw [mutationTime_ωm, sens_lifetime] at hk
    simp only [BirthDeathTumourTree.birthTime, zero_add] at hk
    rw [div_lt_iff₀ (by norm_num)] at hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    by_cases him : i < m
    · simp only [him, ↓reduceIte] at hk
      have : (k : ℝ) < 1 := by linarith
      exact ⟨rfl, ⟨him, hi⟩, by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast this)⟩
    · simp only [him, ↓reduceIte] at hk
      linarith
  · rintro ⟨rfl, ⟨him, hi⟩, rfl⟩
    refine ⟨⟨hi, rfl⟩, ?_⟩
    rw [mutationTime_ωm, sens_lifetime]
    simp only [him, ↓reduceIte, BirthDeathTumourTree.birthTime]
    norm_num

private lemma cloneSize_ωm (m : ℕ) (t : ℝ) (q : BirthDeathTumourTree.Cell × ℕ) :
    cloneSize P₁ 4 t (ωm m) q =
      if (q.1.2 = [] ∧ q.1.1 < min m 4 ∧ q.2 = 0) ∧ 0 ≤ t - 1 / 2 ∧ t - 1 / 2 < 3 then 1
      else 0 := by
  by_cases hq : q.1.2 = [] ∧ q.1.1 < min m 4 ∧ q.2 = 0
  · obtain ⟨⟨i, p⟩, k⟩ := q
    obtain ⟨hp, him, hk⟩ := hq
    obtain rfl : p = [] := hp
    obtain rfl : k = 0 := hk
    have him' : i < m := (lt_min_iff.1 him).1
    have hmut : IsMutant P₁ 4 (ωm m) ((i, []), 0) := (isMutant_ωm_iff m _).2 ⟨rfl, him, rfl⟩
    have ht : mutationTime P₁ 4 (ωm m) (i, []) 0 = 1 / 2 := by
      rw [mutationTime_ωm]
      norm_num [him']
    simp only [cloneSize, hmut, ↓reduceIte, ht]
    rw [show (ωm m).2.2 ((i, []), 0) = resShort ((i, []), 0) from rfl,
      popSize_of_not_divides (resShort_not_divides _), resShort_lifetime]
    simp [him]
  · have hmut : ¬ IsMutant P₁ 4 (ωm m) q := fun h => hq ((isMutant_ωm_iff m q).1 h)
    simp only [cloneSize, hmut, ↓reduceIte]
    exact (ite_eq_right_iff.2 fun h => absurd h.1 hq).symm

private lemma resistantSize_ωm {m : ℕ} (hm : m ≤ 4) (t : ℝ) :
    resistantSize P₁ 4 t (ωm m) = if 0 ≤ t - 1 / 2 ∧ t - 1 / 2 < 3 then m else 0 := by
  have hmin : min m 4 = m := min_eq_left hm
  rw [resistantSize, finsum_eq_sum_of_support_subset (s := (Finset.range m).image
    fun i => ((i, ([] : List Bool)), 0)) _ ?_]
  · rw [Finset.sum_image fun a _ b _ h => by simpa using h]
    have hterm : ∀ i ∈ Finset.range m, cloneSize P₁ 4 t (ωm m) ((i, []), 0) =
        if 0 ≤ t - 1 / 2 ∧ t - 1 / 2 < 3 then 1 else 0 := fun i hi => by
      rw [cloneSize_ωm, hmin]
      simp [Finset.mem_range.1 hi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    split_ifs <;> simp
  · rintro ⟨⟨i, p⟩, k⟩ hq
    rw [Function.mem_support, cloneSize_ωm, hmin] at hq
    split_ifs at hq with h
    · obtain ⟨⟨hp, him, hk⟩, -⟩ := h
      obtain rfl : p = [] := hp
      obtain rfl : k = 0 := hk
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 him, rfl⟩)
    · exact absurd rfl hq

example : sensitiveSize P₁ 4 1 ω₁ = 4 := by
  have hS : {c | BirthDeathTumourTree.IsAlive 4 P₁.r₀ P₁.d₀ sens 1 c} =
      ↑((Finset.range 4).image fun i => ((i, []) : BirthDeathTumourTree.Cell)) := by
    ext ⟨i, p⟩
    norm_num [isAlive_iff_founders_of_not_divides sens_not_divides, sens_lifetime]
  rw [sensitiveSize, show ω₁.1 = sens from rfl, BirthDeathTumourTree.popSize, hS,
    Set.ncard_coe_finset, Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1]
  simp
example : sensitiveSize P₁ 4 3 ω₁ = 0 := by
  have hS : {c | BirthDeathTumourTree.IsAlive 4 P₁.r₀ P₁.d₀ sens 3 c} = ∅ :=
    Set.subset_empty_iff.1 fun c hc => by
      have h := ((isAlive_iff_founders_of_not_divides sens_not_divides 3 c).1 hc).2.2.2
      rw [sens_lifetime] at h
      norm_num at h
  rw [sensitiveSize, show ω₁.1 = sens from rfl, BirthDeathTumourTree.popSize, hS, Set.ncard_empty]

example : ¬ IsMutant P₁ 4 ω₁ ((0, []), 0) := by
  rintro ⟨-, h⟩
  change mutationTime P₁ 4 ω₁ (0, []) 0 < BirthDeathTumourTree.birthTime P₁.r₀ P₁.d₀ sens 0 [] +
    BirthDeathTumourTree.lifetime P₁.r₀ P₁.d₀ sens (0, []) at h
  rw [mutationTime_eq_div (ω := ω₁) (c := (0, [])) four_rpow rfl rfl clockOne_zero clockOne_succ 0,
    sens_lifetime] at h
  simp only [BirthDeathTumourTree.birthTime] at h
  norm_num at h
example : IsMutant P₁ 4 (ωm 4) ((3, []), 0) := (isMutant_ωm_iff 4 _).2 ⟨rfl, by norm_num, rfl⟩
example : ¬ IsMutant P₁ 4 (ωm 2) ((3, []), 0) := fun h => by
  have := ((isMutant_ωm_iff 2 _).1 h).2.1
  norm_num at this

example : resistantSize P₁ 4 1 (ωm 4) = 4 := by
  rw [resistantSize_ωm le_rfl]
  norm_num
example : resistantSize P₁ 4 1 (ωm 2) = 2 := by
  rw [resistantSize_ωm (by norm_num)]
  norm_num

example : Recurs P₁ 4 (ωm 4) := ⟨1, by norm_num, by rw [resistantSize_ωm le_rfl]; norm_num⟩
example : ¬ Recurs P₁ 4 (ωm 2) := by
  rintro ⟨t, -, ht⟩
  rw [resistantSize_ωm (by norm_num)] at ht
  split_ifs at ht <;> omega

example : recurrenceTime P₁ 4 (ωm 4) = 1 / 2 := by
  have hset : {t : ℝ | 0 ≤ t ∧ 4 ≤ resistantSize P₁ 4 t (ωm 4)} = Set.Ico (1 / 2) (7 / 2) := by
    ext t
    rw [Set.mem_Ico]
    constructor
    · rintro ⟨-, ht⟩
      rw [resistantSize_ωm le_rfl] at ht
      split_ifs at ht with h
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact absurd ht (by norm_num)
    · rintro ⟨h1, h4⟩
      have h : 0 ≤ t - 1 / 2 ∧ t - 1 / 2 < 3 := ⟨by linarith, by linarith⟩
      refine ⟨by linarith, ?_⟩
      rw [resistantSize_ωm le_rfl]
      split_ifs
      exact le_rfl
  rw [recurrenceTime, hset, csInf_Ico (by norm_num)]

end DomainsTest.Biology.CancerGenomics.RecurrentTumourClones
