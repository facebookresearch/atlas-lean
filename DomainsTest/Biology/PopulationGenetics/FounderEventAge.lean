/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.FounderEventAge
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.NormNum

/-! # Tests for the founder event age from the decay of allele sharing

* Non-vacuity: on a product of exponential laws, the counting processes of independent sequences
  of rate-`1` exponential interarrival times are, for every `g`, `2 g` independent Poisson
  processes of rate `1`, so the hypotheses of `ibd_decay_iff_founder_age` hold together, and the
  shared segment extends `x` cM with probability `e^{-x / d}` for `d = 100 / (2 g)`.
* Fifty generations give the decay length `1` cM, and no other decay length fits them.
* `g = 0`: with no meiosis no decay length fits.
* The source's Vysya example: the decay length `0.461` cM gives `100 / (2 * 0.461)`, between `108`
  and `109` generations.
-/

set_option autoImplicit false

namespace DomainsTest.Biology.PopulationGenetics.FounderEventAge

open MeasureTheory ProbabilityTheory Real
open Domains.Biology.PopulationGenetics.FounderEventAge
open scoped NNReal ENNReal

local instance : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

/-- The interarrival times of the crossovers of the meioses `ι`: for each meiosis an independent
sequence of independent rate-`1` exponential times. -/
noncomputable abbrev gaps (ι : Type*) [Fintype ι] : Measure (ι → ℕ → ℝ) :=
  Measure.pi fun _ : ι ↦ Measure.infinitePi fun _ : ℕ ↦ expMeasure 1

/-- The number of crossovers of meiosis `m` in `(0, t]`: the counting process of its interarrival
times. -/
noncomputable abbrev crossovers {ι : Type*} (m : ι) : ℝ≥0 → (ι → ℕ → ℝ) → ℕ :=
  PoissonProcess.count fun n ω ↦ ω m n

/-- The counting process of a sequence of interarrival times is measurable in the sequence. -/
theorem measurable_count (t : ℝ≥0) :
    Measurable (PoissonProcess.count (fun n (ω : ℕ → ℝ) ↦ ω n) t) := by
  refine measurable_ncard.comp (Measurable.of_mem fun n ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  refine measurableSet_setOfPred.1 (measurableSet_le ?_ measurable_const)
  exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

/-- Each meiosis has a Poisson process of crossovers of rate `1`. -/
theorem isPoissonProcess_crossovers {ι : Type*} [Fintype ι] (m : ι) :
    IsPoissonProcess (crossovers m) 1 (gaps ι) := by
  have hm : HasLaw (fun ω : ι → ℕ → ℝ ↦ ω m) (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (gaps ι) :=
    (measurePreserving_eval (fun _ : ι ↦ Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) m).hasLaw
  have hT (n : ℕ) :
      HasLaw (fun ω : ι → ℕ → ℝ ↦ ω m n) (expMeasure ((1 : ℝ≥0) : ℝ)) (gaps ι) := by
    have hn : HasLaw (fun ω : ℕ → ℝ ↦ ω n) (expMeasure ((1 : ℝ≥0) : ℝ))
        (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) :=
      ⟨(measurable_pi_apply n).aemeasurable, by simpa using Measure.infinitePi_map_eval _ n⟩
    exact hn.comp hm
  have hind : iIndepFun (fun n (ω : ι → ℕ → ℝ) ↦ ω m n) (gaps ι) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hT (measurable_pi_apply m).aemeasurable).2 hm
  exact PoissonProcess.isPoissonProcess_count one_pos hT hind

/-- The crossover processes of different meioses are independent. -/
theorem iIndepFun_crossovers {ι : Type*} [Fintype ι] :
    iIndepFun (fun (m : ι) (ω : ι → ℕ → ℝ) (t : ℝ≥0) ↦ crossovers m t ω) (gaps ι) :=
  iIndepFun_pi (X := fun _ (ω : ℕ → ℝ) (t : ℝ≥0) ↦
      PoissonProcess.count (fun n (ω : ℕ → ℝ) ↦ ω n) t ω)
    fun _ ↦ (measurable_pi_iff.2 measurable_count).aemeasurable

/-! ### Non-vacuity -/

/-- **Non-vacuity.** For every `g ≥ 1`, the `2 g` meioses of the product space satisfy the
hypotheses of `ibd_decay_iff_founder_age`, and the shared segment extends `x` cM with probability
`e^{-x / d}` for the decay length `d = 100 / (2 g)` cM. -/
theorem ibd_decay (g : ℕ) (hg : 0 < g) (x : ℝ≥0) :
    (gaps (Fin 2 × Fin g)).real {ω | ∀ m, crossovers m (x / 100) ω = 0} =
      exp (-(x : ℝ) / (100 / (2 * g))) :=
  (ibd_decay_iff_founder_age (fun m ↦ isPoissonProcess_crossovers m) iIndepFun_crossovers
    (by positivity : (0 : ℝ) < 100 / (2 * g))).2 (by field_simp) x

/-! ### Fifty generations -/

/-- Fifty generations: the segment extends `x` cM with probability `e^{-x}`, a decay length of
`1` cM. -/
example (x : ℝ≥0) :
    (gaps (Fin 2 × Fin 50)).real {ω | ∀ m, crossovers m (x / 100) ω = 0} = exp (-(x : ℝ)) := by
  rw [ibd_decay 50 (by norm_num) x]
  norm_num

/-- In particular the segment extends `1` cM with probability `e^{-1}`. -/
example : (gaps (Fin 2 × Fin 50)).real {ω | ∀ m, crossovers m (1 / 100) ω = 0} = exp (-1) := by
  rw [ibd_decay 50 (by norm_num) 1]
  norm_num

/-- A decay length of `1` cM dates the founder event to `50` generations ago. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {g : ℕ}
    {N : Fin 2 × Fin g → ℝ≥0 → Ω → ℕ} (hN : ∀ m, IsPoissonProcess (N m) 1 P)
    (hind : iIndepFun (fun m ω t ↦ N m t ω) P)
    (h : ∀ x : ℝ≥0, P.real {ω | ∀ m, N m (x / 100) ω = 0} = exp (-(x : ℝ) / 1)) : g = 50 := by
  have hg := (ibd_decay_iff_founder_age hN hind one_pos).1 h
  norm_num at hg
  exact_mod_cast hg

/-- Fifty generations fit no decay length other than `1` cM, such as `2` cM. -/
example : ¬ ∀ x : ℝ≥0,
    (gaps (Fin 2 × Fin 50)).real {ω | ∀ m, crossovers m (x / 100) ω = 0} =
      exp (-(x : ℝ) / 2) := by
  rw [ibd_decay_iff_founder_age (fun m ↦ isPoissonProcess_crossovers m) iIndepFun_crossovers
    two_pos]
  norm_num

/-! ### No meiosis -/

/-- With `g = 0` there is no meiosis, so the shared segment always extends and no decay length
fits. -/
example {d : ℝ} (hd : 0 < d) : ¬ ∀ x : ℝ≥0,
    (gaps (Fin 2 × Fin 0)).real {ω | ∀ m, crossovers m (x / 100) ω = 0} =
      exp (-(x : ℝ) / d) := by
  rw [ibd_decay_iff_founder_age (fun m ↦ isPoissonProcess_crossovers m) iIndepFun_crossovers hd]
  push_cast
  exact (div_pos (by norm_num) (by positivity)).ne

/-! ### The source's Vysya example -/

/-- The decay length `0.461` cM of the Vysya dates their founder event to between `108` and
`109` generations ago. -/
example : (108 : ℝ) < 100 / (2 * 0.461) ∧ 100 / (2 * 0.461) < (109 : ℝ) := by
  norm_num

end DomainsTest.Biology.PopulationGenetics.FounderEventAge
