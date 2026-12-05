/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
import Mathlib.Tactic.NormNum

/-!
# Tests for the driver-accumulation Wright–Fisher model

Three parameter sets: `P₁` with `d = k = 1`, `u = 1/2`, `s = 1` (one driver gene, a 100%
advantage), `P₂` with `d = 3`, `k = 2`, `u = 1/2`, `s = 0`, and `P₃` with `d = 3`, `k = 2`,
`u = 1/3`, `s = 0` (asymmetric in `u` and `1 - u`). The tests evaluate the fitness
denominator, relative fitnesses, the top-class probability, child-class probabilities (including
the top class absorbing every cell with at least `k` drivers), the class probabilities `θ_j`
(which differ from the neutral value), frequencies, the multinomial law of the next generation,
its kernel at generations `0` and `1`, the law of generation `1` under `pathLaw`, the waiting time
on explicit paths, and the law of the event `t_k = 1` for two population sizes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher

namespace DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisher

/-- One driver gene, cancer at one driver, `u = 1/2`, `s = 1`. -/
noncomputable abbrev P₁ : Params :=
  ⟨1, 1, 1 / 2, 1, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num⟩

/-- Three driver genes, cancer at two drivers, `u = 1/2`, `s = 0`. -/
noncomputable abbrev P₂ : Params :=
  ⟨3, 2, 1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl⟩

/-- Three driver genes, cancer at two drivers, the asymmetric `u = 1/3`, `s = 0`. -/
noncomputable abbrev P₃ : Params :=
  ⟨3, 2, 1 / 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl⟩

/-- Class `0` of `P₃`. -/
abbrev b0 : Fin (P₃.k + 1) := ⟨0, by norm_num⟩

/-- Class `1` of `P₃`. -/
abbrev b1 : Fin (P₃.k + 1) := ⟨1, by norm_num⟩

/-- Class `0` of `P₂`. -/
abbrev c0 : Fin (P₂.k + 1) := ⟨0, by norm_num⟩

/-- Class `1` of `P₂`. -/
abbrev c1 : Fin (P₂.k + 1) := ⟨1, by norm_num⟩

/-- Class `2` (the top class) of `P₂`. -/
abbrev c2 : Fin (P₂.k + 1) := ⟨2, by norm_num⟩

/-- Class `0` of `P₁`. -/
abbrev a0 : Fin (P₁.k + 1) := ⟨0, by norm_num⟩

/-- Class `1` (the top class) of `P₁`. -/
abbrev a1 : Fin (P₁.k + 1) := ⟨1, by norm_num⟩

/-- Equal frequencies of the two classes of `P₁`. -/
noncomputable abbrev x₁ : Fin (P₁.k + 1) → ℝ := fun _ => 1 / 2

/-! ### Fitness -/

theorem meanAbsoluteFitness_x₁ : meanAbsoluteFitness P₁ x₁ = 3 / 2 := by
  simp [meanAbsoluteFitness, Fin.sum_univ_succ]
  norm_num

theorem meanAbsoluteFitness_x₁_ne_one : meanAbsoluteFitness P₁ x₁ ≠ 1 := by
  rw [meanAbsoluteFitness_x₁]
  norm_num

theorem relFitness_x₁_a0 : relFitness P₁ x₁ a0 = 2 / 3 := by
  rw [relFitness, meanAbsoluteFitness_x₁]
  norm_num

theorem relFitness_x₁_a1 : relFitness P₁ x₁ a1 = 4 / 3 := by
  rw [relFitness, meanAbsoluteFitness_x₁]
  norm_num

/-- The empty frequency vector gives the junk relative fitness `0`. -/
theorem relFitness_zero : relFitness P₁ 0 a1 = 0 := by
  simp [relFitness, meanAbsoluteFitness]

/-! ### Child classes -/

theorem reachTopProb_P₁_a0 : reachTopProb P₁ a0 = 1 / 2 := by
  norm_num [reachTopProb, binomTail]

theorem reachTopProb_P₁_a0_ne_one : reachTopProb P₁ a0 ≠ 1 := by
  rw [reachTopProb_P₁_a0]
  norm_num

/-- A top-class parent: `binomTail 0 0 u = 1`. -/
theorem reachTopProb_P₁_a1 : reachTopProb P₁ a1 = 1 := by
  norm_num [reachTopProb, binomTail_zero]

theorem childClassProb_P₂_c0_c0 : childClassProb P₂ c0 c0 = 1 / 8 := by
  simp [childClassProb]
  norm_num

theorem childClassProb_P₂_c0_c1 : childClassProb P₂ c0 c1 = 3 / 8 := by
  simp [childClassProb]
  norm_num

/-- The top class collects every child with at least two drivers: `Pr[Bin(3, 1/2) ≥ 2] = 1/2`,
not the exact-two mass `3/8`. -/
theorem childClassProb_P₂_c0_c2 : childClassProb P₂ c0 c2 = 1 / 2 := by
  simp only [childClassProb, lt_self_iff_false, ↓reduceIte]
  rw [reachTopProb, binomTail]
  rw [show Finset.Icc (P₂.k - ((c0 : Fin (P₂.k + 1)) : ℕ)) (P₂.d - ((c0 : Fin (P₂.k + 1)) : ℕ))
    = {2, 3} by decide]
  norm_num

theorem childClassProb_P₂_c0_c2_ne : childClassProb P₂ c0 c2 ≠ 3 / 8 := by
  rw [childClassProb_P₂_c0_c2]
  norm_num

/-- No back mutation: a class-`1` parent never has a class-`0` child. -/
theorem childClassProb_P₂_c1_c0 : childClassProb P₂ c1 c0 = 0 := by
  simp [childClassProb]

theorem childClassProb_P₂_c1_c2 : childClassProb P₂ c1 c2 = 3 / 4 := by
  simp only [childClassProb, lt_self_iff_false, ↓reduceIte]
  rw [reachTopProb, binomTail]
  rw [show Finset.Icc (P₂.k - ((c1 : Fin (P₂.k + 1)) : ℕ)) (P₂.d - ((c1 : Fin (P₂.k + 1)) : ℕ))
    = {1, 2} by decide]
  norm_num

/-- With the asymmetric `u = 1/3`, one new mutation among three drivers has probability
`3 · (1/3) · (2/3)^2 = 4/9`. -/
theorem childClassProb_P₃_b0_b1 : childClassProb P₃ b0 b1 = 4 / 9 := by
  simp [childClassProb]
  norm_num

/-- Swapping `u` and `1 - u` would give `3 · (2/3) · (1/3)^2 = 2/9`. -/
theorem childClassProb_P₃_b0_b1_ne_swapped : childClassProb P₃ b0 b1 ≠ 2 / 9 := by
  rw [childClassProb_P₃_b0_b1]
  norm_num

/-! ### Class probabilities -/

theorem classProb_x₁_a0 : classProb P₁ x₁ a0 = 1 / 6 := by
  rw [classProb_of_lt P₁ x₁ (by norm_num)]
  rw [show Finset.Iic a0 = {a0} by decide, Finset.sum_singleton, relFitness_x₁_a0]
  norm_num

theorem classProb_x₁_a1 : classProb P₁ x₁ a1 = 5 / 6 := by
  have h := classProb_last P₁ x₁
  rw [show Fin.last P₁.k = a1 from rfl] at h
  rw [h, Fin.sum_univ_two]
  rw [show (0 : Fin (P₁.k + 1)) = a0 from rfl, show (1 : Fin (P₁.k + 1)) = a1 from rfl,
    relFitness_x₁_a0, relFitness_x₁_a1, reachTopProb_P₁_a0, reachTopProb_P₁_a1]
  norm_num

/-- Selection matters: the neutral top-class probability would be `3/4`. -/
theorem classProb_x₁_a1_ne_neutral : classProb P₁ x₁ a1 ≠ 3 / 4 := by
  rw [classProb_x₁_a1]
  norm_num

/-! ### Frequencies -/

theorem freq_one_one : freq (fun _ : Fin (P₁.k + 1) => 1) = x₁ := by
  funext j
  simp [freq]

theorem freq_one_three : freq (![1, 3] : Fin 2 → ℕ) 1 = 3 / 4 := by
  simp [freq, Fin.sum_univ_two]
  norm_num

theorem freq_zero (j : Fin 2) : freq (0 : Fin 2 → ℕ) j = 0 := by
  simp [freq]

/-! ### The next generation and the path law -/

/-- One cell in each class. -/
abbrev m₁ : Fin (P₁.k + 1) → ℕ := fun _ => 1

/-- A single top-class cell. -/
noncomputable abbrev top₁ : Fin (P₁.k + 1) → ℕ := ![0, 1]

theorem sum_m₁ : ∑ i, m₁ i ≠ 0 := by simp

theorem multinomialReal_top₁ :
    multinomialReal 1 (classProb P₁ x₁) top₁ = 5 / 6 := by
  rw [multinomialReal_eq_factorial_div (by simp [Fin.sum_univ_two])]
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  rw [show (0 : Fin (P₁.k + 1)) = a0 from rfl, show (1 : Fin (P₁.k + 1)) = a1 from rfl,
    classProb_x₁_a1]
  simp

theorem nextGenLaw_m₁_top₁ : nextGenLaw P₁ 1 m₁ top₁ = ENNReal.ofReal (5 / 6) := by
  rw [nextGenLaw_apply P₁ 1 sum_m₁, freq_one_one, multinomialReal_top₁]

/-- Count vectors with the wrong total have probability `0`. -/
theorem nextGenLaw_m₁_wrong_total : nextGenLaw P₁ 1 m₁ m₁ = 0 := by
  rw [nextGenLaw_apply P₁ 1 sum_m₁, multinomialReal_of_sum_ne (by simp), ENNReal.ofReal_zero]

theorem nextGenLaw_empty : nextGenLaw P₁ 3 0 = PMF.pure 0 :=
  nextGenLaw_of_sum_eq_zero P₁ 3 (by simp)

theorem driverKernel_apply (N : ℕ → ℕ) :
    driverKernel P₁ N 0 (fun _ => m₁) = (nextGenLaw P₁ (N 1) m₁).toMeasure := rfl

/-- Under `pathLaw` with one cell per generation, generation `1` is a single top-class cell with
probability `5/6`. -/
theorem pathLaw_eval_one_top₁ :
    (pathLaw P₁ (fun _ => 1) m₁).real {ω | ω 1 = top₁} = 5 / 6 := by
  rw [pathLaw_real_eval_one P₁ _ sum_m₁, freq_one_one, multinomialReal_top₁]

theorem pathLaw_eval_one_top₁_ne_neutral :
    (pathLaw P₁ (fun _ => 1) m₁).real {ω | ω 1 = top₁} ≠ 3 / 4 := by
  rw [pathLaw_eval_one_top₁]
  norm_num

theorem pathLaw_eval_zero :
    (pathLaw P₁ (fun _ => 1) m₁) {ω | ω 0 ≠ m₁} = 0 := by
  have h := ae_eval_zero_pathLaw P₁ (fun _ => 1) m₁
  rwa [ae_iff] at h

/-! ### The waiting time -/

/-- A path whose first top-class cell appears in generation `3`. -/
noncomputable def ω₃ : ℕ → Fin (P₁.k + 1) → ℕ := fun t => if t < 3 then ![1, 0] else ![0, 1]

theorem waitingTime_ω₃ : waitingTime P₁ ω₃ = 3 := by
  have h := (waitingTime_eq_coe_iff P₁ ω₃ 3).2 ⟨by simp [ω₃], fun t ht => by simp [ω₃, ht]⟩
  exact_mod_cast h

theorem waitingTime_ω₃_ne_two : waitingTime P₁ ω₃ ≠ 2 := by
  rw [waitingTime_ω₃]
  decide

theorem waitingTime_never : waitingTime P₁ (fun _ => ![1, 0]) = ⊤ :=
  (waitingTime_eq_top_iff P₁ _).2 fun _ => by simp

/-- A single wild-type cell. -/
noncomputable abbrev wild₁ : Fin (P₁.k + 1) → ℕ := ![1, 0]

theorem freq_wild₁ : freq wild₁ = ![1, 0] := by
  funext j
  fin_cases j <;> simp [freq, Fin.sum_univ_two]

theorem classProb_wild₁_last : classProb P₁ (freq wild₁) (Fin.last P₁.k) = 1 / 2 := by
  rw [classProb_last, freq_wild₁, Fin.sum_univ_two]
  rw [show (0 : Fin (P₁.k + 1)) = a0 from rfl, show (1 : Fin (P₁.k + 1)) = a1 from rfl,
    reachTopProb_P₁_a0]
  simp [relFitness, meanAbsoluteFitness, Fin.sum_univ_two]

/-- From one wild-type cell with one cell per generation, `t_k = 1` with probability `1/2`. -/
theorem waitingTime_eq_one_size_one :
    (pathLaw P₁ (fun _ => 1) wild₁).real {ω | waitingTime P₁ ω = 1} = 1 / 2 := by
  rw [pathLaw_real_waitingTime_eq_one P₁ _ (by simp) (by simp), classProb_wild₁_last]
  norm_num

/-- With two cells in generation `1`, `t_k = 1` with probability `1 - (1/2)^2 = 3/4`. -/
theorem waitingTime_eq_one_size_two :
    (pathLaw P₁ (fun _ => 2) wild₁).real {ω | waitingTime P₁ ω = 1} = 3 / 4 := by
  rw [pathLaw_real_waitingTime_eq_one P₁ _ (by simp) (by simp), classProb_wild₁_last]
  norm_num

/-- A top-class cell in generation `0` gives `t_k = 0` almost surely. -/
theorem waitingTime_eq_zero_of_top :
    ∀ᵐ ω ∂pathLaw P₁ (fun _ => 1) top₁, waitingTime P₁ ω = 0 :=
  ae_waitingTime_eq_zero P₁ _ (by simp)

/-- The kernel of generation `1` reads generation `1` of the history, not generation `0`, and
uses the size `N 2`. -/
theorem driverKernel_one (N : ℕ → ℕ) :
    driverKernel P₁ N 1 (fun i => if (i : ℕ) = 0 then top₁ else wild₁) =
      (nextGenLaw P₁ (N 2) wild₁).toMeasure := rfl

end DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisher
