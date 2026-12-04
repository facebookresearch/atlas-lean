/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StochasticMayLeonard
import MathlibExt.Topology.Algebra.InfiniteSum.ProdPi

/-!
# Tests for the stationary distributions of the stochastic May–Leonard models

* Propensities of single reactions at the state `(2, 1, 0)` with `b = 3`, `d = 1`, `α = 1/2`,
  `β = 2`, `Ω = 4`, and the state a heterocidal death leads to.
* The survivor law at `r Ω = 2` (`r = 1`, `Ω = 2`): its values on the axis, detailed balance at
  `(2, 0, 0)`, and its vanishing off the axis.
* A non-stationary law: the point mass at `(1, 0, 0)`.
* Extinction of a lone pair `(2, 0, 0)` in the general variance model; without individual death,
  a lone individual `(1, 0, 0)` cannot die, and the chain started there never goes extinct.
* Boundary cases: without individual death `δ₀` is no longer the only stationary law; without
  competition (`α = β = 0`) a product law that charges `(1, 1, 0)` is stationary, so the
  stationary laws are no longer the mixtures of the four laws and `α + β > 0` is needed.
-/

open Domains.Biology.Dynamics.StochasticMayLeonard
open MathlibExt.Biology.Dynamics.ComplexBalanced MathlibExt.Biology.Dynamics.SystemsBiology
  MathlibExt.Biology.Dynamics.StochasticCRNErgodicity
  MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
  MathlibExt.Biology.Dynamics.StochasticCRNRegeneration

/-! ### Rates at the state `(2, 1, 0)`, for `b = 3`, `d = 1`, `α = 1/2`, `β = 2`, `Ω = 4` -/

/-- Birth of species `0`: `b N₀ = 3 · 2 = 6`. -/
example : propensity network (rateConstants 3 1 (1 / 2) 2 4) (.birth 0) ![2, 1, 0] = 6 := by
  rw [propensity_birth]; norm_num [rateConstants]

/-- Individual death of species `0`: `d N₀ = 1 · 2 = 2`. -/
example : propensity network (rateConstants 3 1 (1 / 2) 2 4) (.death 0) ![2, 1, 0] = 2 := by
  rw [propensity_death]; norm_num [rateConstants]

/-- Homocidal competition of species `0`: `N₀ (N₀ - 1) / Ω = 2 · 1 / 4 = 1/2`, the source's
rate constant `2 / Ω` times `N₀ (N₀ - 1) / 2`. -/
example :
    propensity network (rateConstants 3 1 (1 / 2) 2 4) (.homocidal 0) ![2, 1, 0] = 1 / 2 := by
  rw [propensity_homocidal]; norm_num [rateConstants]

/-- `A₀ + A₁ → A₁`: `(α / Ω) N₀ N₁ = (1/8) · 2 · 1 = 1/4`. -/
example :
    propensity network (rateConstants 3 1 (1 / 2) 2 4) (.killedByNext 0) ![2, 1, 0] = 1 / 4 := by
  rw [propensity_killedByNext]; norm_num [rateConstants]

/-- `A₀ + A₂ → A₂` needs species `2`, which is absent: `(β / Ω) N₀ N₂ = 0`. -/
example :
    propensity network (rateConstants 3 1 (1 / 2) 2 4) (.killedBySecond 0) ![2, 1, 0] = 0 := by
  rw [propensity_killedBySecond]; norm_num

/-- `A₁ + A₀ → A₀` (the reaction `killedBySecond 1`, as `1 + 2 = 0` in `Fin 3`):
`(β / Ω) N₁ N₀ = (1/2) · 1 · 2 = 1`. -/
example :
    propensity network (rateConstants 3 1 (1 / 2) 2 4) (.killedBySecond 1) ![2, 1, 0] = 1 := by
  rw [propensity_killedBySecond]; norm_num [rateConstants]

/-- The total death rate of species `0` is `2 (1 + (1 + 1/2) / 4) = 11/4`, the sum
`2 + 1/2 + 1/4 + 0` of its four death propensities. -/
example : deathRate 1 (1 / 2) 2 4 ![2, 1, 0] 0 = 11 / 4 := by
  norm_num [deathRate]

/-- The heterocidal reaction `A₀ + A₁ → A₁` moves `(2, 1, 0)` to `(1, 1, 0)`. -/
example : fire network (.killedByNext 0) ![2, 1, 0] = ![1, 1, 0] := by
  funext s
  fin_cases s <;> rfl

/-! ### The survivor law at `r Ω = 2` (`r = 1`, `Ω = 2`), with `E = e² - 1` -/

theorem exp_two_sub_one_ne : Real.exp 2 - 1 ≠ 0 := by
  linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- `π(1, 0, 0) = 2 / E`. -/
example : survivorLaw 1 2 0 (Pi.single 0 1) = 2 / (Real.exp 2 - 1) := by
  rw [survivorLaw_single]; norm_num

/-- `π(2, 0, 0) = 2² / (2! E) = 2 / E`. -/
example : survivorLaw 1 2 0 (Pi.single 0 2) = 2 / (Real.exp 2 - 1) := by
  rw [survivorLaw_single]
  have := exp_two_sub_one_ne
  norm_num [Nat.factorial]
  field_simp
  ring

/-- `π(3, 0, 0) = 2³ / (3! E) = 4 / (3 E)`. -/
example : survivorLaw 1 2 0 (Pi.single 0 3) = 4 / (3 * (Real.exp 2 - 1)) := by
  rw [survivorLaw_single]
  have := exp_two_sub_one_ne
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Detailed balance at `(2, 0, 0)`: `π(2) (r · 2 + 2 · 1 / Ω) = π(1) r · 1 + π(3) · 3 · 2 / Ω`,
that is `(2/E) · 3 = (2/E) · 1 + (4/(3E)) · 3 = 6/E`. -/
example :
    survivorLaw 1 2 0 (Pi.single 0 2) * (1 * 2 + 2 * 1 / 2) =
      survivorLaw 1 2 0 (Pi.single 0 1) * (1 * 1) + survivorLaw 1 2 0 (Pi.single 0 3) * (3 * 2 / 2) := by
  rw [survivorLaw_single, survivorLaw_single, survivorLaw_single]
  have := exp_two_sub_one_ne
  norm_num [Nat.factorial]
  field_simp
  ring

/-- The same balance is the master equation of the minimal model at `(2, 0, 0)`, where the
inflow terms from `(2, 1, 0)` and `(2, 0, 1)` vanish with the survivor law. -/
example :
    survivorLaw 1 2 0 (Pi.single 0 2) * (1 * (2 : ℕ) + (2 : ℕ) * (((2 : ℕ) : ℝ) - 1) / 2) =
      survivorLaw 1 2 0 (Pi.single 0 1) * (1 * ((2 - 1 : ℕ) : ℝ)) +
        survivorLaw 1 2 0 (Pi.single 0 3) * ((((2 : ℕ) : ℝ) + 1) * (2 : ℕ) / 2) +
        survivorLaw 1 2 0 (Pi.single 0 2 + Pi.single 1 1) * (1 * (2 : ℕ) / 2) +
        survivorLaw 1 2 0 (Pi.single 0 2 + Pi.single 2 1) * (1 * (2 : ℕ) / 2) :=
  master_single (α := 1) (β := 1) (isStationaryMasterSolution_survivorLaw (by norm_num) 0) 0 2

/-- The survivor law of species `0` vanishes on the two-species state `(1, 1, 0)`, at the empty
state, and on the axis of species `1`. -/
example : survivorLaw 1 2 0 ![1, 1, 0] = 0 ∧ survivorLaw 1 2 0 0 = 0 ∧
    survivorLaw 1 2 0 (Pi.single 1 1) = 0 := by
  refine ⟨survivorLaw_eq_zero (Or.inl (by decide)), survivorLaw_zero 1 2 0,
    survivorLaw_eq_zero (Or.inl (by decide))⟩

open MeasureTheory ProbabilityTheory in
/-- On its axis, the survivor law is the Poisson law `Po(2)` conditioned on `N ≥ 1`. -/
example : survivorLaw 1 2 0 (Pi.single 0 1) =
    ((ProbabilityTheory.poissonMeasure (Real.toNNReal (1 * 2)))[|Set.Ici 1]).real {1} :=
  survivorLaw_single_eq_cond (by norm_num) 0 1

/-! ### A non-stationary law -/

/-- The point mass at `(1, 0, 0)` is not stationary for the minimal model with `r = 1`: at
`(1, 0, 0)` its outflow is `r · 1 = 1` and its inflow `0`. -/
example : (fun x => if x = Pi.single (0 : Fin 3) 1 then (1 : ℝ) else 0) ∉
    stationaryLaws (rateConstants 1 0 1 1 1) := by
  rintro ⟨-, -, hm⟩
  rw [isStationaryMasterSolution_iff] at hm
  have h := hm (Pi.single 0 1)
  norm_num [Fin.sum_univ_three, deathRate, Pi.single_apply] at h

/-! ### Extinction of a lone pair, and a lone individual without death -/

theorem rateConstants_two_one_nonneg : ∀ ρ, 0 ≤ rateConstants 2 1 1 1 1 ρ :=
  rateConstants_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- In the general variance model with `r = d = 1` (so `b = 2`), `α = β = Ω = 1`, a lone pair of
species `0`, the state `(2, 0, 0)`, goes extinct almost surely: the path is `(0, 0, 0)` from some
time on. -/
example : ∀ᵐ ω ∂(massAction network (rateConstants 2 1 1 1 1)
      rateConstants_two_one_nonneg).inputMeasure,
    ∃ t₀, ∀ t, t₀ ≤ t → (massAction network (rateConstants 2 1 1 1 1)
      rateConstants_two_one_nonneg).path ![2, 0, 0] ω t = 0 :=
  ae_path_gv_eq_zero (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _

/-- Without individual death, a lone individual `(1, 0, 0)` cannot die: its total death rate is
`0`, while the survivor law at `r Ω = 2` charges it with `2 / (e² - 1) > 0`. -/
example : deathRate 0 1 1 2 (Pi.single 0 1) 0 = 0 ∧ 0 < survivorLaw 1 2 0 (Pi.single 0 1) := by
  refine ⟨by simp [deathRate], ?_⟩
  rw [survivorLaw_single]
  have : 0 < Real.exp 2 - 1 := by linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)]
  norm_num

open MeasureTheory ProbabilityTheory in
-- Almost surely every step sends each state into the support of its jump law.
theorem ae_mem_support {σ : Type*} [MeasurableSpace σ] [Countable σ]
    [MeasurableSingletonClass σ] (K : σ → PMF σ) :
    ∀ᵐ ω ∂JumpHold.inputMeasure K, ∀ k y, (ω k).1 y ∈ (K y).support := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro y
  have hF : Measurable fun ω : ℕ → (σ → σ) × ℝ => (ω k).1 y :=
    (measurable_pi_apply y).comp (measurable_pi_apply k).fst
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hlaw : (JumpHold.inputMeasure K).map (fun ω => (ω k).1 y) = (K y).toMeasure := by
    have h1 : (fun ω : ℕ → (σ → σ) × ℝ => (ω k).1 y) =
        (fun ξ : σ → σ => ξ y) ∘ Prod.fst ∘ fun ω => ω k := rfl
    rw [h1, ← Measure.map_map (measurable_pi_apply y)
        (measurable_fst.comp (measurable_pi_apply k)),
      ← Measure.map_map measurable_fst (measurable_pi_apply k), JumpHold.inputMeasure,
      Measure.infinitePi_map_eval, JumpHold.stepMeasure, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.infinitePi_map_eval]
  rw [ae_iff]
  have hset : {ω : ℕ → (σ → σ) × ℝ | ¬ (ω k).1 y ∈ (K y).support} =
      (fun ω => (ω k).1 y) ⁻¹' (K y).supportᶜ := by ext; simp
  rw [hset, ← Measure.map_apply hF (MeasurableSet.of_discrete).compl, hlaw,
    PMF.toMeasure_apply_eq_zero_iff]
  · exact disjoint_compl_right
  · exact (MeasurableSet.of_discrete).compl

theorem rateConstants_minimal_nonneg : ∀ ρ, 0 ≤ rateConstants 1 0 1 1 1 ρ :=
  rateConstants_nonneg (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)

-- From a state of the axis of species `0`, every jump of the minimal chain stays on that axis
-- with at least one individual.
theorem mem_axis_of_mem_support {y : Fin 3 → ℕ} (hy0 : 1 ≤ y 0) (hy1 : y 1 = 0) (hy2 : y 2 = 0)
    {z : Fin 3 → ℕ}
    (hz : z ∈ ((massAction network (rateConstants 1 0 1 1 1)
      rateConstants_minimal_nonneg).jumpPMF y).support) :
    1 ≤ z 0 ∧ z 1 = 0 ∧ z 2 = 0 := by
  set M := massAction network (rateConstants 1 0 1 1 1) rateConstants_minimal_nonneg
  have hpos : 0 < M.propensity (.birth 0) y := by
    change 0 < propensity network _ (.birth 0) y
    rw [propensity_birth]
    have : (1 : ℝ) ≤ y 0 := by exact_mod_cast hy0
    simp only [rateConstants]; linarith
  have hT : M.totalRate y ≠ 0 := (lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun r => M.propensity r y) (fun r _ => M.propensity_nonneg r y)
    (Finset.mem_univ _))).ne'
  rw [StochasticCRN.jumpPMF, dite_eq_right hT, PMF.mem_support_map_iff] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  have hr' : 0 < M.propensity r y := by
    rw [PMF.mem_support_iff, StochasticCRN.reactionPMF, PMF.ofFintype_apply, ne_eq,
      ENNReal.ofReal_eq_zero, not_le] at hr
    exact (div_pos_iff_of_pos_right (lt_of_le_of_ne (M.totalRate_nonneg y)
      (Ne.symm hT))).1 hr
  change 0 < propensity network _ r y at hr'
  rw [jump_massAction]
  cases r with
  | birth i =>
    rw [propensity_birth] at hr'
    fin_cases i
    · simp [fire, ReactionNetwork.fire, network, hy1, hy2]
    all_goals simp_all [rateConstants]
  | death i => rw [propensity_death] at hr'; simp [rateConstants] at hr'
  | homocidal i =>
    rw [propensity_homocidal] at hr'
    fin_cases i
    · simp [fire, ReactionNetwork.fire, network, hy1, hy2]
    all_goals simp_all
  | killedByNext i =>
    rw [propensity_killedByNext] at hr'
    fin_cases i <;> simp_all
  | killedBySecond i =>
    rw [propensity_killedBySecond] at hr'
    fin_cases i <;> simp_all

/-- Without individual death the chain started at a lone individual `(1, 0, 0)` never goes
extinct: it stays on the axis of species `0` with at least one individual, so it reaches
`(0, 0, 0)` with probability `0`. -/
example : hitProb (massAction network (rateConstants 1 0 1 1 1)
    rateConstants_minimal_nonneg).jumpPMF 0 (Pi.single 0 1) = 0 := by
  set M := massAction network (rateConstants 1 0 1 1 1) rateConstants_minimal_nonneg
  simp only [hitProb]
  refine MeasureTheory.measure_mono_null
    (t := {ω | ¬ ∀ k y, (ω k).1 y ∈ (M.jumpPMF y).support}) (fun ω hω hall => ?_)
    (MeasureTheory.ae_iff.1 (ae_mem_support M.jumpPMF))
  obtain ⟨n, hn⟩ := hω
  have hax : ∀ n, 1 ≤ ProbabilityTheory.ctmcJumpChain (Pi.single 0 1) ω n 0 ∧
      ProbabilityTheory.ctmcJumpChain (Pi.single 0 1) ω n 1 = 0 ∧
      ProbabilityTheory.ctmcJumpChain (Pi.single 0 1) ω n 2 = 0 := by
    intro n
    induction n with
    | zero => simp [ProbabilityTheory.ctmcJumpChain]
    | succ n ih => exact mem_axis_of_mem_support ih.1 ih.2.1 ih.2.2 (hall n _)
  have := (hax n).1
  rw [hn] at this
  simp at this

/-! ### Boundary cases -/

/-- Without individual death (`d = 0`) the point mass at `(0, 0, 0)` is no longer the only
stationary law: the survivor law of species `0` is stationary too. -/
example : survivorLaw 1 1 0 ∈ stationaryLaws (rateConstants 1 0 1 1 1) ∧
    survivorLaw 1 1 0 ≠ extinctionLaw :=
  ⟨survivorLaw_mem_stationaryLaws one_pos one_pos 0, (extinctionLaw_ne_survivorLaw 1 1 0).symm⟩

-- The zero-truncated Poisson weights at `r Ω = 1`, and the point mass at `0`, on `ℕ`.
noncomputable def tp (n : ℕ) : ℝ := survivorLaw 1 1 0 (Pi.single 0 n)

def delta (n : ℕ) : ℝ := if n = 0 then 1 else 0

-- Without competition, the product of the survivor weights of species `0` and `1`, with species
-- `2` absent.
noncomputable def productLaw (x : Fin 3 → ℕ) : ℝ := tp (x 0) * tp (x 1) * delta (x 2)

theorem tp_balance (n : ℕ) :
    tp n * (1 * n + n * ((n : ℝ) - 1) / 1) =
      tp (n - 1) * (1 * ((n - 1 : ℕ) : ℝ)) + tp (n + 1) * (((n : ℝ) + 1) * n / 1) := by
  have := master_single (r := 1) (α := 0) (β := 0)
    (isStationaryMasterSolution_survivorLaw one_pos 0) 0 n
  simpa [tp] using this

theorem delta_balance (n : ℕ) :
    delta n * (1 * n + n * ((n : ℝ) - 1) / 1) =
      delta (n - 1) * (1 * ((n - 1 : ℕ) : ℝ)) + delta (n + 1) * (((n : ℝ) + 1) * n / 1) := by
  rcases n with _ | _ | n <;> simp [delta]

theorem hasSum_tp : HasSum tp 1 := by
  have hinj : Function.Injective (fun n : ℕ => (Pi.single (0 : Fin 3) n : Fin 3 → ℕ)) :=
    fun a b h => by simpa using congrFun h 0
  refine (hinj.hasSum_iff fun x hx => ?_).2 (hasSum_survivorLaw (by norm_num) 0)
  apply survivorLaw_eq_zero
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  simp only [Fin.isValue, zero_add] at h1 h2
  refine hx ⟨x 0, funext fun s => ?_⟩
  fin_cases s <;> simp <;> omega

theorem tp_nonneg (n : ℕ) : 0 ≤ tp n := survivorLaw_nonneg (by norm_num) 0 _

/-- Without competition (`α = β = 0`) the product law is a stationary distribution of the minimal
model with `r = Ω = 1`: the species evolve independently. -/
theorem productLaw_mem : productLaw ∈ stationaryLaws (rateConstants 1 0 0 0 1) := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have := tp_nonneg (x 0); have := tp_nonneg (x 1)
    have : 0 ≤ delta (x 2) := by unfold delta; split_ifs <;> norm_num
    unfold productLaw; positivity
  · have h := MetaMathlibExt.hasSum_prod_pi (f := ![tp, tp, delta]) (a := fun _ => 1)
      (fun i k => by
        fin_cases i
        · exact tp_nonneg k
        · exact tp_nonneg k
        · change 0 ≤ delta k
          unfold delta; split_ifs <;> norm_num)
      (fun i => by
        fin_cases i
        · exact hasSum_tp
        · exact hasSum_tp
        · exact hasSum_ite_eq 0 1)
    simp only [Finset.prod_const_one] at h
    refine h.congr_fun fun x => ?_
    simp [productLaw, Fin.prod_univ_three]
  · rw [isStationaryMasterSolution_iff]
    intro x
    have h0 := tp_balance (x 0)
    have h1 := tp_balance (x 1)
    have h2 := delta_balance (x 2)
    simp only [Fin.sum_univ_three, deathRate, productLaw, Pi.add_apply, Pi.sub_apply,
      Pi.single_apply]
    simp only [Fin.isValue, ite_true, show (1 : Fin 3) ≠ 0 from by decide,
      show (2 : Fin 3) ≠ 0 from by decide, show (0 : Fin 3) ≠ 1 from by decide,
      show (2 : Fin 3) ≠ 1 from by decide, show (0 : Fin 3) ≠ 2 from by decide,
      show (1 : Fin 3) ≠ 2 from by decide, ite_false, add_zero, Nat.sub_zero, zero_mul,
      Nat.cast_add, Nat.cast_one, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    linear_combination (tp (x 1) * delta (x 2)) * h0 + (tp (x 0) * delta (x 2)) * h1 +
      (tp (x 0) * tp (x 1)) * h2

/-- So without competition the stationary laws of the minimal model are not the mixtures of the
four laws: the product law charges `(1, 1, 0)`, where every such mixture vanishes. The hypothesis
`α + β > 0` of `extinction_and_persistence` cannot be dropped. -/
example : stationaryLaws (rateConstants 1 0 0 0 1) ≠ convexHull ℝ
    {extinctionLaw, survivorLaw 1 1 0, survivorLaw 1 1 1, survivorLaw 1 1 2} := by
  intro h
  have hmem := h ▸ productLaw_mem
  have hconv : Convex ℝ {ν : (Fin 3 → ℕ) → ℝ | ν ![1, 1, 0] = 0} := by
    intro ν hν ν' hν' a b _ _ _
    simp only [Set.mem_ofPred_eq] at hν hν' ⊢
    simp [hν, hν']
  have hsub : ({extinctionLaw, survivorLaw 1 1 0, survivorLaw 1 1 1, survivorLaw 1 1 2} :
      Set ((Fin 3 → ℕ) → ℝ)) ⊆ {ν | ν ![1, 1, 0] = 0} := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_ofPred_eq]
    refine ⟨?_, survivorLaw_eq_zero (Or.inl (by decide)),
      survivorLaw_eq_zero (Or.inr (by decide)), survivorLaw_eq_zero (Or.inl (by decide))⟩
    simp only [extinctionLaw]
    rw [ite_eq_right]
    intro h0
    have := congrFun h0 0
    simp at this
  have hzero : productLaw ![1, 1, 0] = 0 := convexHull_min hsub hconv hmem
  have hpos : 0 < productLaw ![1, 1, 0] := by
    have : 0 < tp 1 := by
      simp only [tp, survivorLaw_single]
      have : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      norm_num
    have h11 : productLaw ![1, 1, 0] = tp 1 * tp 1 := by simp [productLaw, delta]
    rw [h11]
    positivity
  linarith
