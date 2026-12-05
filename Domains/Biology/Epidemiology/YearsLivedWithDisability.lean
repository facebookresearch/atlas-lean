/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.LifeTable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Severity-weighted years lived with disability

The non-fatal burden of a cause in the Global Burden of Disease (GBD) Study, following GBD 2021
Osteoarthritis Collaborators, *Global, regional, and national burden of osteoarthritis, 1990–2020
and projections to 2050: a systematic analysis for the Global Burden of Disease Study 2021*, The
Lancet Rheumatology 5 (2023), e508–e522, Methods, and its appendix, pp 7–8.

## Model

Fix a location, a year and an age-sex stratum of population size `N`. A cause has severity levels
`s : σ`, a finite type, with prevalences `P s`, the numbers of people of the stratum with the cause
at that level, and disability weights `w s`, where `0` is full health and `1` a state equivalent to
death. The source multiplies the prevalence at each severity level by the disability weight of its
health state: the cause's unadjusted years lived with disability (YLD) are

`yld P w = ∑ s, P s * w s`,

reported as the rate `100000 * yld P w / N` per `100000` population. Over the strata `a : α` of a
population, such as its age groups, with prevalences `P a s` and sizes `N a`, the age-standardized
rate is the directly standardized rate
`directlyStandardizedRate S (fun a => 100000 * yld (P a) w / N a)` of the stratum rates under a
reference population with sizes `S a`.

For the comorbidity adjustment, the health states of all causes form the type `Σ k, σ k`: the state
`⟨k, s⟩` is severity level `s` of cause `k`, with weight `w k s`. An individual of the stratum
carries a random finite set `C ω` of health states, where `ω` follows a probability measure `μ`
under which the individual carries `⟨k, s⟩` with probability `P k s / N`, its prevalence over `N`.
The source simulates the health states of each stratum at the severity level, assuming
independence. For weights `w : ι → ℝ` of any type of states `ι`:

* the combined disability of a finite set `C` of states is
  `combinedDisability w C = 1 - ∏ i ∈ C, (1 - w i)`, which is `0` for the empty set;
* the share of it charged to a state `i` of `C` is
  `apportionedDisability w C i = w i * (combinedDisability w C / ∑ j ∈ C, w j)`, its apportionment
  in proportion to the weights; with `x / 0 = 0` it is `0` when every weight in `C` is `0`.

The comorbidity-adjusted YLD of cause `k` is `N` times the expected amount charged to the states
of cause `k`: with `w' ⟨k, s⟩ = w k s` the weights of the states,
`comorbidityAdjustedYLD μ N C w k = N * ∫ ω, A ω ∂μ`, where
`A ω = ∑ i ∈ C ω with i.1 = k, apportionedDisability w' (C ω) i`.

## Main definitions

* `yld`: the unadjusted years lived with disability `∑ s, P s * w s` of a cause.
* `combinedDisability`, `apportionedDisability`, `comorbidityAdjustedYLD`: the combined disability
  of a set of states, its apportionment among them, and the comorbidity-adjusted YLD of a cause.

## Main results

* `directlyStandardizedRate_yld`: the age-standardized YLD rate is
  `100000 * (∑ a, S a * (yld (P a) w / N a)) / ∑ a, S a`.
* `combinedDisability_bounds`: for weights in `[0, 1]`, every weight in `C` is at most
  `combinedDisability w C`, which is at least `0` and at most `min 1 (∑ i ∈ C, w i)`; it equals
  `∑ i ∈ C, w i` exactly when at most one weight in `C` is positive, and `min 1 (∑ i ∈ C, w i)`
  exactly when some weight in `C` is `1` or at most one is positive.
* `apportionedDisability_bounds`: the shares lie in `[0, w i]` and sum to the combined disability.
* `comorbidityAdjustedYLD_le_yld`: the comorbidity-adjusted YLD of a cause is at most its
  unadjusted YLD, with equality exactly when, almost surely, no positive-weight state of the cause
  occurs together with another positive-weight state.
* `integral_combinedDisability_of_iIndepFun`: when the states are drawn independently across causes
  and an individual has at most one severity level of each cause, the expected combined disability
  is `1 - ∏ k, (1 - yld (P k) (w k) / N)`, and the comorbidity-adjusted YLDs of all causes sum to
  `N` times it.

## Implementation notes

The definitions read their formulas for all real inputs, with `x / 0 = 0`; the results state the
hypotheses they use. `comorbidityAdjustedYLD` is defined for every joint law of the health states,
and `comorbidityAdjustedYLD_le_yld` holds for each law under which a state's probability is its
prevalence over `N`; independence across causes is used only by
`integral_combinedDisability_of_iIndepFun`. The source estimates the expectation by simulating the
joint distribution of the health states; the simulation is not modelled.

## References

* GBD 2021 Osteoarthritis Collaborators, *Global, regional, and national burden of osteoarthritis,
  1990–2020 and projections to 2050: a systematic analysis for the Global Burden of Disease Study
  2021*, The Lancet Rheumatology 5 (2023), e508–e522, Methods (severity distribution, disability
  weights, comorbidity-adjusted YLDs, rates and age standardisation), and appendix, pp 7–8.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.YearsLivedWithDisability

open Finset MeasureTheory ProbabilityTheory MathlibExt.Biology.Demography.LifeTable

/-! ### Unadjusted years lived with disability -/

section Unadjusted

variable {σ : Type*} [Fintype σ]

/-- **Severity-weighted years lived with disability.** In a stratum (a location, a year and an
age-sex group), let a cause have severity levels `s : σ`, a finite type, with prevalences `P s`,
the numbers of people of the stratum with the cause at level `s`, and disability weights `w s`,
where `0` is full health and `1` is a state equivalent to death. The cause's unadjusted years lived
with disability in the stratum are

`yld P w = ∑ s, P s * w s`,

the prevalence at each severity level multiplied by its disability weight and summed over the
levels. The definition reads the formula for all real `P` and `w`; in the model, prevalences are
nonnegative and weights lie in `[0, 1]`.

GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522, Methods, and
appendix, pp 7–8. -/
def yld (P w : σ → ℝ) : ℝ :=
  ∑ s, P s * w s

theorem yld_nonneg {P w : σ → ℝ} (hP : ∀ s, 0 ≤ P s) (hw : ∀ s, 0 ≤ w s) : 0 ≤ yld P w :=
  sum_nonneg fun s _ => mul_nonneg (hP s) (hw s)

theorem yld_le_sum {P w : σ → ℝ} (hP : ∀ s, 0 ≤ P s) (hw : ∀ s, w s ≤ 1) :
    yld P w ≤ ∑ s, P s :=
  sum_le_sum fun s _ => mul_le_of_le_one_right (hP s) (hw s)

/-- **The age-standardized rate of years lived with disability.** Let the strata `a : α` of a
population, a finite type such as its age groups, have sizes `N a` and, for a cause with severity
levels `s : σ` and disability weights `w s`, prevalences `P a s`, so that the stratum's unadjusted
years lived with disability are `yld (P a) w = ∑ s, P a s * w s` and its rate per `100000` is
`100000 * yld (P a) w / N a`. Under a reference population with sizes `S a`, the age-standardized
rate is the directly standardized rate of the stratum rates `T a`: the crude rate
`directlyStandardizedRate S T = (∑ a, T a * S a) / ∑ a, S a` of a population with the reference
sizes and the stratum rates. It is

`directlyStandardizedRate S (fun a => 100000 * yld (P a) w / N a) =
  100000 * (∑ a, S a * (yld (P a) w / N a)) / ∑ a, S a`,

the rate per `100000` of the reference population if each of its strata had the years lived with
disability per person of the matching stratum. This holds for all real inputs, with `x / 0 = 0`: a
stratum with `N a = 0` has rate `0`, and both sides are `0` when `∑ a, S a = 0`.

GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522, Methods
(rates per 100 000 and age standardisation with the GBD standard population). -/
theorem directlyStandardizedRate_yld {α : Type*} [Fintype α] (S N : α → ℝ) (P : α → σ → ℝ)
    (w : σ → ℝ) :
    directlyStandardizedRate S (fun a => 100000 * yld (P a) w / N a) =
      100000 * (∑ a, S a * (yld (P a) w / N a)) / ∑ a, S a := by
  rw [directlyStandardizedRate_eq_crudeRate, crudeRate_eq_sum_mul_div, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  ring

end Unadjusted

/-! ### Combined disability and its apportionment -/

section Combination

variable {ι : Type*} {w : ι → ℝ} {C D : Finset ι}

-- The combined disability `1 - ∏ i ∈ C, (1 - w i)` of a finite set `C` of co-occurring health
-- states with disability weights `w`: disabilities compose on the remaining-health scale. It has
-- no docstring, and so no page of its own: the docstrings of the theorems that use it state it.
@[nolint docBlame]
def combinedDisability (w : ι → ℝ) (C : Finset ι) : ℝ :=
  1 - ∏ i ∈ C, (1 - w i)

-- The share `w i * (combinedDisability w C / ∑ j ∈ C, w j)` of the combined disability of `C`
-- charged to the state `i`, its apportionment in proportion to the weights; with `x / 0 = 0` it
-- is `0` when `∑ j ∈ C, w j = 0`. As for `combinedDisability`, the docstrings of the theorems
-- that use it state it.
@[nolint docBlame]
noncomputable def apportionedDisability (w : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  w i * (combinedDisability w C / ∑ j ∈ C, w j)

@[simp]
theorem combinedDisability_empty (w : ι → ℝ) : combinedDisability w ∅ = 0 := by
  simp [combinedDisability]

theorem combinedDisability_insert [DecidableEq ι] {a : ι} (ha : a ∉ C) :
    combinedDisability w (insert a C) = w a + (1 - w a) * combinedDisability w C := by
  simp only [combinedDisability, prod_insert ha]
  ring

theorem combinedDisability_eq_of_mem [DecidableEq ι] {i : ι} (hi : i ∈ C) :
    combinedDisability w C = w i + (1 - w i) * combinedDisability w (C.erase i) := by
  conv_lhs => rw [← insert_erase hi]
  exact combinedDisability_insert (notMem_erase i C)

theorem combinedDisability_eq_zero (h : ∀ i ∈ C, w i = 0) : combinedDisability w C = 0 := by
  rw [combinedDisability, prod_congr rfl fun i hi => by rw [h i hi, sub_zero], prod_const_one,
    sub_self]

theorem combinedDisability_nonneg (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ combinedDisability w C := by
  rw [combinedDisability, sub_nonneg]
  exact prod_le_one₀ (fun i hi => sub_nonneg.2 (hw i hi).2)
    (fun i hi => by linarith [(hw i hi).1])

theorem combinedDisability_le_one (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) :
    combinedDisability w C ≤ 1 := by
  rw [combinedDisability, sub_le_self_iff]
  exact prod_nonneg fun i hi => sub_nonneg.2 (hw i hi).2

theorem le_combinedDisability (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) {i : ι} (hi : i ∈ C) :
    w i ≤ combinedDisability w C := by
  classical
  rw [combinedDisability_eq_of_mem hi]
  have h0 := combinedDisability_nonneg (C := C.erase i) fun j hj => hw j (mem_of_mem_erase hj)
  have h1 := (hw i hi).2
  nlinarith

theorem combinedDisability_le_sum (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) :
    combinedDisability w C ≤ ∑ i ∈ C, w i := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert a C ha ih =>
    have hC : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1 := fun i hi => hw i (mem_insert_of_mem hi)
    rw [combinedDisability_insert ha, sum_insert ha]
    have := ih hC
    have h0 := combinedDisability_nonneg hC
    have ha0 := (hw a (mem_insert_self a C)).1
    nlinarith

theorem combinedDisability_mono (hw : ∀ i ∈ D, w i ∈ Set.Icc (0 : ℝ) 1) (h : C ⊆ D) :
    combinedDisability w C ≤ combinedDisability w D := by
  classical
  rw [combinedDisability, combinedDisability, sub_le_sub_iff_left, ← prod_sdiff h]
  have h0 : 0 ≤ ∏ i ∈ C, (1 - w i) := prod_nonneg fun i hi => sub_nonneg.2 (hw i (h hi)).2
  have h1 : ∏ i ∈ D \ C, (1 - w i) ≤ 1 := prod_le_one₀
    (fun i hi => sub_nonneg.2 (hw i (sdiff_subset hi)).2)
    (fun i hi => by linarith [(hw i (sdiff_subset hi)).1])
  nlinarith

theorem combinedDisability_lt_one_iff (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) :
    combinedDisability w C < 1 ↔ ∀ i ∈ C, w i ≠ 1 := by
  rw [combinedDisability, sub_lt_self_iff]
  constructor
  · intro h i hi hwi
    have : ∏ j ∈ C, (1 - w j) = 0 := prod_eq_zero hi (by rw [hwi, sub_self])
    linarith
  · intro h
    exact prod_pos fun i hi => sub_pos.2 (lt_of_le_of_ne (hw i hi).2 (h i hi))

theorem combinedDisability_eq_sum_iff (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) :
    combinedDisability w C = ∑ i ∈ C, w i ↔ #{i ∈ C | 0 < w i} ≤ 1 := by
  classical
  constructor
  · intro h
    by_contra hcard
    push Not at hcard
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 hcard
    rw [mem_filter] at hi hj
    have hjC : j ∈ C.erase i := mem_erase.2 ⟨Ne.symm hij, hj.1⟩
    have hrest : ∀ l ∈ C.erase i, w l ∈ Set.Icc (0 : ℝ) 1 := fun l hl =>
      hw l (mem_of_mem_erase hl)
    have hpos : 0 < combinedDisability w (C.erase i) :=
      lt_of_lt_of_le hj.2 (le_combinedDisability hrest hjC)
    have hle := combinedDisability_le_sum hrest
    rw [combinedDisability_eq_of_mem hi.1, ← add_sum_erase C w hi.1] at h
    nlinarith [hi.2]
  · intro hcard
    rw [card_le_one] at hcard
    have hzero : ∀ j ∈ C, ∀ i ∈ C, 0 < w i → j ≠ i → w j = 0 := fun j hj i hi hpos hji =>
      le_antisymm (not_lt.1 fun hj' => hji (hcard j (mem_filter.2 ⟨hj, hj'⟩) i
        (mem_filter.2 ⟨hi, hpos⟩))) (hw j hj).1
    by_cases hex : ∃ i ∈ C, 0 < w i
    · obtain ⟨i, hi, hpos⟩ := hex
      have hrest : ∀ j ∈ C.erase i, w j = 0 := fun j hj =>
        hzero j (mem_of_mem_erase hj) i hi hpos (ne_of_mem_erase hj)
      rw [combinedDisability_eq_of_mem hi, combinedDisability_eq_zero hrest,
        ← add_sum_erase C w hi, sum_eq_zero hrest]
      ring
    · push Not at hex
      have hall : ∀ i ∈ C, w i = 0 := fun i hi => le_antisymm (hex i hi) (hw i hi).1
      rw [combinedDisability_eq_zero hall, sum_eq_zero hall]

theorem combinedDisability_eq_min_iff (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) :
    combinedDisability w C = min 1 (∑ i ∈ C, w i) ↔
      (∃ i ∈ C, w i = 1) ∨ #{i ∈ C | 0 < w i} ≤ 1 := by
  have hle1 := combinedDisability_le_one hw
  have hleS := combinedDisability_le_sum hw
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨hne, hcard⟩ := hcon
    have hlt1 := (combinedDisability_lt_one_iff hw).2 hne
    have hltS : combinedDisability w C < ∑ i ∈ C, w i :=
      lt_of_le_of_ne hleS fun h' => (not_le.2 hcard) ((combinedDisability_eq_sum_iff hw).1 h')
    rcases min_choice 1 (∑ i ∈ C, w i) with hm | hm <;> rw [hm] at h <;> linarith
  · rintro (⟨i, hi, hwi⟩ | hcard)
    · have h1 : combinedDisability w C = 1 := by
        rw [combinedDisability, prod_eq_zero hi (by rw [hwi, sub_self]), sub_zero]
      have hS : 1 ≤ ∑ i ∈ C, w i := hwi ▸ single_le_sum (fun j hj => (hw j hj).1) hi
      rw [h1, min_eq_left hS]
    · have hS := (combinedDisability_eq_sum_iff hw).2 hcard
      rw [min_eq_right (hS ▸ hle1), hS]

/-- **Bounds on the combined disability of co-occurring health states.** Let `C` be a finite set
of health states with disability weights `w i ∈ [0, 1]`, and
`combinedDisability w C = 1 - ∏ i ∈ C, (1 - w i)` their combined disability, which is `0` for the
empty set. Then

* `0 ≤ combinedDisability w C`, and every weight in `C`, hence the largest, is at most it:
  `w i ≤ combinedDisability w C` for `i ∈ C`;
* `combinedDisability w C ≤ min 1 (∑ i ∈ C, w i)`;
* `combinedDisability w C = ∑ i ∈ C, w i` exactly when at most one weight in `C` is positive;
* the bound `combinedDisability w C ≤ min 1 (∑ i ∈ C, w i)` is strict when no weight in `C` is `1`
  and at least two weights in `C` are positive;
* it is an equality exactly in the other cases, when some weight in `C` is `1` or at most one
  weight in `C` is positive; for the weights `1`, `1 / 2` and `1 / 2`, say,
  `combinedDisability w C = 1 = min 1 2`.

The rule composes disabilities on the remaining-health scale: a state of weight `w` leaves the
fraction `1 - w` of full health. GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5
(2023), e508–e522, adjust their YLDs for comorbidity by simulating the co-occurring health states
(Methods) and reducing the YLDs of each co-occurring condition proportionally (appendix,
pp 7–8). -/
theorem combinedDisability_bounds (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ combinedDisability w C ∧ (∀ i ∈ C, w i ≤ combinedDisability w C) ∧
      combinedDisability w C ≤ min 1 (∑ i ∈ C, w i) ∧
      (combinedDisability w C = ∑ i ∈ C, w i ↔ #{i ∈ C | 0 < w i} ≤ 1) ∧
      ((∀ i ∈ C, w i ≠ 1) → 1 < #{i ∈ C | 0 < w i} →
        combinedDisability w C < min 1 (∑ i ∈ C, w i)) ∧
      (combinedDisability w C = min 1 (∑ i ∈ C, w i) ↔
        (∃ i ∈ C, w i = 1) ∨ #{i ∈ C | 0 < w i} ≤ 1) := by
  have hle : combinedDisability w C ≤ min 1 (∑ i ∈ C, w i) :=
    le_min (combinedDisability_le_one hw) (combinedDisability_le_sum hw)
  refine ⟨combinedDisability_nonneg hw, fun _ hi => le_combinedDisability hw hi, hle,
    combinedDisability_eq_sum_iff hw, fun hne hcard => ?_, combinedDisability_eq_min_iff hw⟩
  refine lt_of_le_of_ne hle fun h => ?_
  rcases (combinedDisability_eq_min_iff hw).1 h with ⟨i, hi, h1⟩ | h2
  · exact hne i hi h1
  · omega

theorem sum_apportionedDisability (hw : ∀ i ∈ C, 0 ≤ w i) :
    ∑ i ∈ C, apportionedDisability w C i = combinedDisability w C := by
  unfold apportionedDisability
  rw [← sum_mul]
  rcases eq_or_ne (∑ j ∈ C, w j) 0 with h | h
  · rw [h, zero_mul]
    exact (combinedDisability_eq_zero fun i hi => (sum_eq_zero_iff_of_nonneg hw).1 h i hi).symm
  · rw [mul_div_cancel₀ _ h]

theorem apportionedDisability_nonneg (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) {i : ι}
    (hi : 0 ≤ w i) : 0 ≤ apportionedDisability w C i :=
  mul_nonneg hi (div_nonneg (combinedDisability_nonneg hw) (sum_nonneg fun j hj => (hw j hj).1))

theorem apportionedDisability_le (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) {i : ι}
    (hi : 0 ≤ w i) : apportionedDisability w C i ≤ w i := by
  refine mul_le_of_le_one_right hi ?_
  rcases (sum_nonneg fun j hj => (hw j hj).1 : 0 ≤ ∑ j ∈ C, w j).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · exact (div_le_one h).2 (combinedDisability_le_sum hw)

theorem apportionedDisability_eq_self_iff (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) {i : ι}
    (hi : i ∈ C) :
    apportionedDisability w C i = w i ↔ (0 < w i → ∀ j ∈ C, 0 < w j → j = i) := by
  classical
  rcases (hw i hi).1.eq_or_lt with h0 | hpos
  · simp [apportionedDisability, ← h0]
  · have hS : 0 < ∑ j ∈ C, w j :=
      lt_of_lt_of_le hpos (single_le_sum (fun j hj => (hw j hj).1) hi)
    simp only [hpos, true_implies]
    unfold apportionedDisability
    rw [mul_eq_left₀ hpos.ne', div_eq_one_iff_eq hS.ne', combinedDisability_eq_sum_iff hw,
      card_le_one]
    constructor
    · intro h j hj hj'
      exact h j (mem_filter.2 ⟨hj, hj'⟩) i (mem_filter.2 ⟨hi, hpos⟩)
    · intro h a ha b hb
      rw [mem_filter] at ha hb
      rw [h a ha.1 ha.2, h b hb.1 hb.2]

/-- **Apportioning the combined disability among co-occurring health states.** Let `C` be a finite
set of health states with disability weights `w i ∈ [0, 1]`, with combined disability
`combinedDisability w C = 1 - ∏ i ∈ C, (1 - w i)`. Charge the state `i` the share
`apportionedDisability w C i = w i * (combinedDisability w C / ∑ j ∈ C, w j)`, which is `0` when
`∑ j ∈ C, w j = 0`, by `x / 0 = 0`. Then

* every share of a state of `C` lies between `0` and the state's own weight:
  `0 ≤ apportionedDisability w C i ≤ w i`;
* the shares of the states of `C` sum to the combined disability:
  `∑ i ∈ C, apportionedDisability w C i = combinedDisability w C`;
* when every weight in `C` is `0`, the combined disability and every share are `0`, so the
  convention `x / 0 = 0` loses nothing.

Every weight in `C` is scaled by the same factor `combinedDisability w C / ∑ j ∈ C, w j`: the
proportional reduction of the YLDs of each co-occurring condition in the comorbidity adjustment of
GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522, Methods, and
appendix, pp 7–8. -/
theorem apportionedDisability_bounds (hw : ∀ i ∈ C, w i ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i ∈ C, 0 ≤ apportionedDisability w C i ∧ apportionedDisability w C i ≤ w i) ∧
      ∑ i ∈ C, apportionedDisability w C i = combinedDisability w C ∧
      ((∀ i ∈ C, w i = 0) →
        combinedDisability w C = 0 ∧ ∀ i ∈ C, apportionedDisability w C i = 0) :=
  ⟨fun i hi => ⟨apportionedDisability_nonneg hw (hw i hi).1,
      apportionedDisability_le hw (hw i hi).1⟩,
    sum_apportionedDisability fun i hi => (hw i hi).1,
    fun h => ⟨combinedDisability_eq_zero h, fun i hi => by simp [apportionedDisability, h i hi]⟩⟩

end Combination

/-! ### The comorbidity adjustment -/

section Comorbidity

variable {κ : Type*} [DecidableEq κ] {σ : κ → Type*} [∀ k, Fintype (σ k)]
  {Ω : Type*} [MeasurableSpace Ω]

-- The comorbidity-adjusted YLD of cause `k`: `N` times the expected amount
-- `∑ i ∈ C ω with i.1 = k, apportionedDisability w' (C ω) i` of the combined disability charged
-- to the states of cause `k`, for a random set `C` of health states `⟨k, s⟩` with weights
-- `w' ⟨k, s⟩ = w k s`, under the law `μ`. As for `combinedDisability`, the docstrings of the
-- theorems that use it state it.
@[nolint docBlame]
noncomputable def comorbidityAdjustedYLD (μ : Measure Ω) (N : ℝ) (C : Ω → Finset (Σ k, σ k))
    (w : (k : κ) → σ k → ℝ) (k : κ) : ℝ :=
  N * ∫ ω, ∑ i ∈ C ω with i.1 = k, apportionedDisability (fun i => w i.1 i.2) (C ω) i ∂μ

private theorem integrable_comp_finset {α : Type*} [Finite α] {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : Ω → Finset α} (hC : Measurable C) (g : Finset α → ℝ) :
    Integrable (fun ω => g (C ω)) μ :=
  (Integrable.of_finite (μ := μ.map C) (f := g)).comp_measurable hC

private theorem integral_sum_filter_fst [Finite κ] {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : Ω → Finset (Σ k, σ k)}
    (hC : Measurable C) (v : (Σ k, σ k) → ℝ) (k : κ) :
    ∫ ω, ∑ i ∈ C ω with i.1 = k, v i ∂μ =
      ∑ s : σ k, μ.real {ω | (⟨k, s⟩ : Σ k, σ k) ∈ C ω} * v ⟨k, s⟩ := by
  classical
  have := Fintype.ofFinite κ
  have h : (fun ω => ∑ i ∈ C ω with i.1 = k, v i) = fun ω =>
      ∑ s : σ k, {ω | (⟨k, s⟩ : Σ k, σ k) ∈ C ω}.indicator (fun _ => v ⟨k, s⟩) ω := by
    funext ω
    have hD : ∑ i ∈ C ω, (if i.1 = k then v i else 0) =
        ∑ i, if i ∈ C ω then (if i.1 = k then v i else 0) else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [sum_filter, hD, Fintype.sum_sigma, Fintype.sum_eq_single k]
    · refine sum_congr rfl fun s _ => ?_
      simp [Set.indicator_apply]
    · intro k' hk'
      exact sum_eq_zero fun s _ => by simp [hk']
  rw [h, integral_finsetSum]
  · refine sum_congr rfl fun s _ => ?_
    have hs : MeasurableSet {ω | (⟨k, s⟩ : Σ k, σ k) ∈ C ω} := hC (measurableSet_mem_finset _)
    rw [integral_indicator_const _ hs, smul_eq_mul]
  · intro s _
    exact (integrable_const _).indicator (hC (measurableSet_mem_finset _))

/-- **The comorbidity-adjusted YLD of a cause never exceeds its unadjusted YLD.** In a stratum
(a location, a year and an age-sex group) of population size `N > 0`, let the causes `k : κ` and
their severity levels `s : σ k` be finite types, so that the health states are the pairs
`⟨k, s⟩ : Σ k, σ k`, with disability weights `w k s ∈ [0, 1]`. Let an individual of the stratum
carry the random finite set `C ω` of health states, where `ω` follows a probability measure `μ`
and `C` is measurable. Its combined disability
`combinedDisability w' (C ω) = 1 - ∏ i ∈ C ω, (1 - w' i)`, where `w' ⟨k, s⟩ = w k s`, is
apportioned among its states in proportion to their weights,
`apportionedDisability w' (C ω) i = w' i * (combinedDisability w' (C ω) / ∑ j ∈ C ω, w' j)`, and
the comorbidity-adjusted YLD of cause `k` is `N` times the expected amount charged to its states,
`comorbidityAdjustedYLD μ N C w k = N * ∫ ω, A ω ∂μ`, where
`A ω = ∑ i ∈ C ω with i.1 = k, apportionedDisability w' (C ω) i`.
If each health state `⟨k, s⟩` of cause `k` has probability `P k s / N`, its prevalence `P k s` over
`N`, then

* `comorbidityAdjustedYLD μ N C w k ≤ yld (P k) (w k) = ∑ s, P k s * w k s`, the unadjusted YLD;
* equality holds exactly when, almost surely, no positive-weight state of cause `k` in `C`
  occurs together with another positive-weight state: every state `i ∈ C ω` of cause `k` with
  `w' i > 0` is the only state of `C ω` with positive weight.

No independence is needed: this holds for every joint law of the health states with these
probabilities for the states of cause `k`, among them the independent draws with which GBD 2021
Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522, simulate the health
states to compute comorbidity-adjusted YLDs (Methods; appendix, pp 7–8). -/
theorem comorbidityAdjustedYLD_le_yld [Finite κ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Ω → Finset (Σ k, σ k)} (hC : Measurable C) {w : (k : κ) → σ k → ℝ}
    (hw : ∀ k s, w k s ∈ Set.Icc (0 : ℝ) 1) {N : ℝ} (hN : 0 < N) {P : (k : κ) → σ k → ℝ}
    {k : κ} (hP : ∀ s, μ.real {ω | (⟨k, s⟩ : Σ k, σ k) ∈ C ω} = P k s / N) :
    comorbidityAdjustedYLD μ N C w k ≤ yld (P k) (w k) ∧
      (comorbidityAdjustedYLD μ N C w k = yld (P k) (w k) ↔
        ∀ᵐ ω ∂μ, ∀ i ∈ C ω, i.1 = k → 0 < w i.1 i.2 → ∀ j ∈ C ω, 0 < w j.1 j.2 → j = i) := by
  have hv : ∀ i : Σ k, σ k, w i.1 i.2 ∈ Set.Icc (0 : ℝ) 1 := fun i => hw i.1 i.2
  have hAB : ∀ D : Finset (Σ k, σ k), ∑ i ∈ D with i.1 = k,
      apportionedDisability (fun i => w i.1 i.2) D i ≤ ∑ i ∈ D with i.1 = k, w i.1 i.2 :=
    fun D => sum_le_sum fun i _ => apportionedDisability_le (fun j _ => hv j) (hv i).1
  have hA := integrable_comp_finset (μ := μ) hC fun D => ∑ i ∈ D with i.1 = k,
    apportionedDisability (fun i => w i.1 i.2) D i
  have hB := integrable_comp_finset (μ := μ) hC fun D => ∑ i ∈ D with i.1 = k, w i.1 i.2
  have hBint : N * ∫ ω, ∑ i ∈ C ω with i.1 = k, w i.1 i.2 ∂μ = yld (P k) (w k) := by
    rw [integral_sum_filter_fst hC (fun i => w i.1 i.2) k, mul_sum, yld]
    refine sum_congr rfl fun s _ => ?_
    rw [hP s]
    field_simp
  rw [comorbidityAdjustedYLD, ← hBint]
  refine ⟨mul_le_mul_of_nonneg_left (integral_mono hA hB fun ω => hAB _) hN.le, ?_⟩
  rw [mul_right_inj' hN.ne', eq_comm, ← sub_eq_zero, ← integral_sub hB hA,
    integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hAB _)) (hB.sub hA)]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.zero_apply]
  rw [← sum_sub_distrib, sum_eq_zero_iff_of_nonneg fun i _ =>
    sub_nonneg.2 (apportionedDisability_le (fun j _ => hv j) (hv i).1)]
  simp only [mem_filter, sub_eq_zero, and_imp]
  refine forall_congr' fun i => forall_congr' fun hi => imp_congr_right fun _ => ?_
  rw [eq_comm]
  exact apportionedDisability_eq_self_iff (fun j _ => hv j) hi

private theorem prod_one_sub_eq_one_sub_sum {α : Type*} {D : Finset α} (v : α → ℝ) (hD : #D ≤ 1) :
    ∏ i ∈ D, (1 - v i) = 1 - ∑ i ∈ D, v i := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · rw [eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => card_le_one.1 hD b hb a ha⟩]
    simp

/-- **The expected combined disability under independent draws across causes.** In a stratum
(a location, a year and an age-sex group) of population size `N`, let the causes `k : κ` and their
severity levels `s : σ k` be finite types, so that the health states are the pairs
`⟨k, s⟩ : Σ k, σ k`, with disability weights `w k s ≥ 0` and prevalences `P k s`. Let an
individual carry the random finite set `C ω` of health states, where `ω` follows a probability
measure `μ` and `C` is measurable, and suppose that

* each state `⟨k, s⟩` has probability `P k s / N`;
* the parts `{i ∈ C ω | i.1 = k}` of `C` belonging to the different causes `k` are mutually
  independent;
* almost surely an individual has at most one severity level of each cause: two states of `C ω`
  of the same cause are equal.

The individual's combined disability is `combinedDisability w' (C ω) = 1 - ∏ i ∈ C ω, (1 - w' i)`,
where `w' ⟨k, s⟩ = w k s`. It is apportioned among the states of `C ω` in proportion to their
weights, `apportionedDisability w' (C ω) i = w' i * (combinedDisability w' (C ω) / ∑ j ∈ C ω, w' j)`
(`0` when the sum is `0`, by `x / 0 = 0`), and the comorbidity-adjusted YLD of cause `k` is `N`
times the expected amount charged to its states,
`comorbidityAdjustedYLD μ N C w k = N * ∫ ω, A ω ∂μ`, where
`A ω = ∑ i ∈ C ω with i.1 = k, apportionedDisability w' (C ω) i`. With
`yld (P k) (w k) = ∑ s, P k s * w k s` the unadjusted YLD of cause `k`,

* the expected combined disability is
  `∫ ω, combinedDisability w' (C ω) ∂μ = 1 - ∏ k, (1 - yld (P k) (w k) / N)`;
* the comorbidity-adjusted YLDs of all causes sum to `N` times it:
  `∑ k, comorbidityAdjustedYLD μ N C w k = N * (1 - ∏ k, (1 - yld (P k) (w k) / N))`.

With one severity level per cause, the parts are the presences of the single states, drawn
independently. GBD 2021 Osteoarthritis Collaborators, The Lancet Rheumatology 5 (2023), e508–e522,
simulate the health states assuming independence to compute comorbidity-adjusted YLDs (Methods;
appendix, pp 7–8); these two identities are elementary consequences of that model, which the
source does not state. -/
theorem integral_combinedDisability_of_iIndepFun [Fintype κ] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {C : Ω → Finset (Σ k, σ k)} (hC : Measurable C) {w : (k : κ) → σ k → ℝ}
    (hw : ∀ k s, 0 ≤ w k s) {N : ℝ} {P : (k : κ) → σ k → ℝ}
    (hP : ∀ k s, μ.real {ω | (⟨k, s⟩ : Σ k, σ k) ∈ C ω} = P k s / N)
    (hindep : iIndepFun (fun k ω => {i ∈ C ω | i.1 = k}) μ)
    (hexcl : ∀ᵐ ω ∂μ, ∀ i ∈ C ω, ∀ j ∈ C ω, i.1 = j.1 → i = j) :
    ∫ ω, combinedDisability (fun i => w i.1 i.2) (C ω) ∂μ =
        1 - ∏ k, (1 - yld (P k) (w k) / N) ∧
      ∑ k, comorbidityAdjustedYLD μ N C w k = N * (1 - ∏ k, (1 - yld (P k) (w k) / N)) := by
  set F : Finset (Σ k, σ k) → ℝ := fun D => ∏ i ∈ D, (1 - w i.1 i.2)
  have hcause : ∀ k, ∫ ω, F {i ∈ C ω | i.1 = k} ∂μ = 1 - yld (P k) (w k) / N := by
    intro k
    have hae : (fun ω => F {i ∈ C ω | i.1 = k}) =ᵐ[μ]
        fun ω => 1 - ∑ i ∈ C ω with i.1 = k, w i.1 i.2 := by
      filter_upwards [hexcl] with ω hω
      refine prod_one_sub_eq_one_sub_sum _ (card_le_one.2 fun a ha b hb => ?_)
      rw [mem_filter] at ha hb
      exact hω a ha.1 b hb.1 (ha.2.trans hb.2.symm)
    rw [integral_congr_ae hae, integral_sub (integrable_const 1)
      (integrable_comp_finset hC fun D => ∑ i ∈ D with i.1 = k, w i.1 i.2), integral_const,
      integral_sum_filter_fst hC (fun i => w i.1 i.2) k, yld, sum_div]
    simp only [probReal_univ, smul_eq_mul, one_mul, hP]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    ring
  have hprod : ∫ ω, ∏ i ∈ C ω, (1 - w i.1 i.2) ∂μ = ∏ k, (1 - yld (P k) (w k) / N) := by
    have h := hindep.integral_fun_prod_comp (f := fun _ => F)
      (fun k => ((Measurable.of_discrete (f := fun D : Finset (Σ k, σ k) =>
        D.filter fun i : Σ k, σ k => i.1 = k)).comp hC).aemeasurable)
      (fun k => Measurable.of_discrete.aestronglyMeasurable)
    rw [← prod_congr rfl fun k _ => hcause k, ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact (prod_fiberwise (C ω) Sigma.fst fun i => 1 - w i.1 i.2).symm
  have hE : ∫ ω, combinedDisability (fun i => w i.1 i.2) (C ω) ∂μ =
      1 - ∏ k, (1 - yld (P k) (w k) / N) := by
    simp only [combinedDisability]
    rw [integral_sub (integrable_const 1) (integrable_comp_finset hC F), integral_const, hprod]
    simp
  refine ⟨hE, ?_⟩
  have hsum : ∑ k, ∫ ω, ∑ i ∈ C ω with i.1 = k,
      apportionedDisability (fun i => w i.1 i.2) (C ω) i ∂μ =
      ∫ ω, ∑ k, ∑ i ∈ C ω with i.1 = k, apportionedDisability (fun i => w i.1 i.2) (C ω) i ∂μ :=
    (integral_finsetSum _ fun k _ => integrable_comp_finset hC fun D => ∑ i ∈ D with i.1 = k,
      apportionedDisability (fun i => w i.1 i.2) D i).symm
  simp only [comorbidityAdjustedYLD]
  rw [← mul_sum, hsum, ← hE]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact (sum_fiberwise (C ω) Sigma.fst _).trans (sum_apportionedDisability fun i _ => hw i.1 i.2)

end Comorbidity

end Domains.Biology.Epidemiology.YearsLivedWithDisability
