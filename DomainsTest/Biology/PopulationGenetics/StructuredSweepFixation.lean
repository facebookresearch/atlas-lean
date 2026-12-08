/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.StructuredSweepFixation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.PopulationGenetics.StructuredSweepFixation`

Concrete positive and negative examples for the migration model, the drifts and generator, the
fixation probability, the martingale-problem predicates, the ancestral selection graph and the
two epidemic processes.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.StructuredSweep

open Domains.Biology.PopulationGenetics.StructuredSweep
open MetaMathlibExt (partialDeriv)
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### Migration rates -/

/-- Backward rates of a two-colony model: `b(0, 1) = 1`, `b(1, 0) = 2`. -/
noncomputable def b2 : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]

/-- Equilibrium weights of `b2`. -/
noncomputable def ρ2 : Fin 2 → ℝ := ![2 / 3, 1 / 3]

example : IsMigrationModel b2 ρ2 where
  nonneg i j _ := by fin_cases i <;> fin_cases j <;> norm_num [b2]
  irreducible i j := by
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨by decide, by norm_num [b2]⟩
    · exact Relation.ReflTransGen.single ⟨by decide, by norm_num [b2]⟩
    · exact Relation.ReflTransGen.refl
  rho_pos i := by fin_cases i <;> norm_num [ρ2]
  sum_rho := by norm_num [ρ2, Fin.sum_univ_two]
  balance j := by fin_cases j <;> norm_num [b2, ρ2, Fin.sum_univ_two]

/-- Equal weights are not in equilibrium for `b2`. -/
example : ¬ IsMigrationModel b2 ![1 / 2, 1 / 2] := by
  intro h
  have := h.balance 0
  norm_num [b2, Fin.sum_univ_two] at this

/-- Forward rates with unequal weights differ from the backward rates. -/
example : forwardRate b2 ![1 / 2, 1 / 2] 0 1 = 2 := by norm_num [forwardRate, b2]

example : forwardRate b2 ![1 / 2, 1 / 2] 0 1 ≠ b2 0 1 := by norm_num [forwardRate, b2]

example : forwardRate b2 ρ2 1 0 = 2 := by norm_num [forwardRate, b2, ρ2]

/-! ### Weighted frequency, drifts and generator -/

example : weightedFreq ρ2 ![1, 0] = 2 / 3 := by norm_num [weightedFreq, ρ2, Fin.sum_univ_two]

example : weightedFreq ρ2 ![1, 0] ≠ 1 := by norm_num [weightedFreq, ρ2, Fin.sum_univ_two]

/-- One colony with no migration. -/
def b1 : Fin 1 → Fin 1 → ℝ := fun _ _ => 0

theorem partialDeriv_coord (y : Fin 1 → ℝ) :
    partialDeriv (fun x : Fin 1 → ℝ => x 0) 0 y = 1 := by
  simp [MetaMathlibExt.partialDeriv_spec]

theorem partialDeriv_partialDeriv_coord (y : Fin 1 → ℝ) :
    partialDeriv (partialDeriv (fun x : Fin 1 → ℝ => x 0) 0) 0 y = 0 := by
  have h : partialDeriv (fun x : Fin 1 → ℝ => x 0) 0 = fun _ => 1 := funext partialDeriv_coord
  simp [h, MetaMathlibExt.partialDeriv_spec]

/-- The partial derivative of `x ↦ x₀ x₁` in the first coordinate at `(2, 3)` is `3`. -/
theorem partialDeriv_mul_two_three :
    partialDeriv (fun x : Fin 2 → ℝ => x 0 * x 1) 0 ![2, 3] = 3 := by
  rw [MetaMathlibExt.partialDeriv_spec]
  have hd : HasDerivAt (fun t : ℝ => (2 + t) * 3) 3 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 2).mul_const 3
  convert hd.deriv using 2
  funext t
  simp

example : partialDeriv (fun x : Fin 2 → ℝ => x 0 * x 1) 0 ![2, 3] ≠ 2 := by
  rw [partialDeriv_mul_two_three]
  norm_num

example : drift 1 0 b1 ![1 / 2] 0 = 1 / 4 := by norm_num [drift, b1]

example : drift 1 1 b2 ![1, 1] 0 = 0 := by norm_num [drift, b2, Fin.sum_univ_two]

example : drift 1 1 b2 ![1, 0] 1 ≠ 0 := by norm_num [drift, b2, Fin.sum_univ_two]

theorem conditionedDrift_half :
    conditionedDrift 1 0 b1 ![1] ![1 / 2] 0 =
      1 / 4 * ((Real.exp 1 + 1) / (Real.exp 1 - 1)) := by
  norm_num [conditionedDrift, weightedFreq, b1]

/-- Conditioning on fixation strictly increases the drift at `1 / 2`. -/
example : drift 1 0 b1 ![1 / 2] 0 < conditionedDrift 1 0 b1 ![1] ![1 / 2] 0 := by
  rw [conditionedDrift_half]
  have hd : drift 1 0 b1 ![1 / 2] 0 = 1 / 4 := by norm_num [drift, b1]
  have h1 : 1 < Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hq : 1 < (Real.exp 1 + 1) / (Real.exp 1 - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  rw [hd]
  linarith

example : conditionedDrift 1 1 b2 ρ2 ![1, 1] 0 = 0 := by
  norm_num [conditionedDrift, b2, Fin.sum_univ_two]

theorem wfGenerator_coord (m : (Fin 1 → ℝ) → Fin 1 → ℝ) (ρ : Fin 1 → ℝ) (x : Fin 1 → ℝ) :
    wfGenerator m ρ (fun y => y 0) x = m x 0 := by
  simp [wfGenerator, partialDeriv_coord, partialDeriv_partialDeriv_coord]

example : wfGenerator (drift 1 0 b1) ![1] (fun y => y 0) ![1 / 2] = 1 / 4 := by
  rw [wfGenerator_coord]
  norm_num [drift, b1]

example : wfGenerator (drift 1 0 b1) ![1] (fun y => y 0) ![1 / 2] ≠ 0 := by
  rw [wfGenerator_coord]
  norm_num [drift, b1]

/-- The fixation probability solves the backward equation for the two-colony model. -/
example (x : Fin 2 → ℝ) : wfGenerator (drift 1 1 b2) ρ2 (fixationProbability 1 ρ2) x = 0 :=
  wfGenerator_fixationProbability (fun i => by fin_cases i <;> norm_num [ρ2])
    (fun j => by fin_cases j <;> norm_num [b2, ρ2, Fin.sum_univ_two]) 1 1 x

/-! ### Fixation probability -/

example : fixationProbability 1 ρ2 0 = 0 := by
  simp [fixationProbability, weightedFreq]

example : fixationProbability 1 ρ2 1 = 1 := by
  have : weightedFreq ρ2 1 = 1 := by norm_num [weightedFreq, ρ2, Fin.sum_univ_two]
  simp [fixationProbability, this]

/-- A beneficial allele fixed in colony `0` alone is fixed with probability other than `2 / 3`. -/
example : fixationProbability 1 ρ2 ![1, 0] ≠ 2 / 3 := by
  have hw : weightedFreq ρ2 ![1, 0] = 2 / 3 := by
    norm_num [weightedFreq, ρ2, Fin.sum_univ_two]
  unfold fixationProbability
  rw [hw]
  exact (MathlibExt.Biology.PopulationGenetics.Diffusion.lt_kimuraFixation one_pos
    ⟨by norm_num, by norm_num⟩).ne'

/-! ### Martingale problems -/

private theorem not_martingale_linear {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 m} (c G : ℝ) (hG : G ≠ 0) :
    ¬ Martingale (fun (t : ℝ≥0) (_ : Ω) => c - c - ∫ _ in (0 : ℝ)..(t : ℝ), G) ℱ P := by
  intro hM
  have h := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ 1) MeasurableSet.univ
  simp at h
  exact hG (by linarith)

/-- The process constantly at `1` solves both martingale problems. -/
theorem isDiffusionSolution_one {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 m) (mf : (Fin d → ℝ) → Fin d → ℝ) (ρ : Fin d → ℝ)
    (hmf : ∀ i, mf 1 i = 0) :
    IsDiffusionSolution mf ρ ℱ P (fun _ _ => 1) := by
  refine ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ => continuous_const,
    stronglyAdapted_const ℱ _, fun f _ => ?_⟩
  have hgen : wfGenerator mf ρ f 1 = 0 := by simp [wfGenerator, hmf]
  simp only [hgen, sub_self, intervalIntegral.integral_zero]
  exact martingale_zero ℝ ℱ P

example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) :
    IsDiffusionSolution (drift 1 1 b2) ρ2 ℱ P (fun _ _ => 1) :=
  isDiffusionSolution_one P ℱ _ ρ2 fun i => by simp [drift]

example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) :
    IsDiffusionSolution (conditionedDrift 1 1 b2 ρ2) ρ2 ℱ P (fun _ _ => 1) :=
  isDiffusionSolution_one P ℱ _ ρ2 fun i => by simp [conditionedDrift]

/-- The process constantly at `0` solves the martingale problem of (2.1). -/
theorem isDiffusionSolution_zero {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 m) : IsDiffusionSolution (drift 1 1 b2) ρ2 ℱ P (fun _ _ => 0) := by
  refine ⟨fun _ _ => ⟨le_rfl, zero_le_one⟩, fun _ => continuous_const,
    stronglyAdapted_const ℱ _, fun f _ => ?_⟩
  have hgen : wfGenerator (drift 1 1 b2) ρ2 f 0 = 0 := by simp [wfGenerator, drift]
  simp only [hgen, sub_self, intervalIntegral.integral_zero]
  exact martingale_zero ℝ ℱ P

/-- A process constantly at `1 / 2` does not solve the martingale problem with selection. -/
example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) :
    ¬ IsDiffusionSolution (drift 1 0 b1) ![1] ℱ P (fun _ _ => ![1 / 2]) := by
  intro h
  have hf : ContDiff ℝ 2 (fun y : Fin 1 → ℝ => y 0) := by fun_prop
  have hG : wfGenerator (drift 1 0 b1) ![1] (fun y => y 0) ![1 / 2] ≠ 0 := by
    rw [wfGenerator_coord]
    norm_num [drift, b1]
  exact not_martingale_linear _ _ hG (h.2.2.2 _ hf)

example : fixationTime (fun (t : ℝ≥0) (_ : Unit) => fun (_ : Fin 1) => min (t : ℝ) 1) () = 1 := by
  unfold fixationTime
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨one_pos, funext fun _ => by simp⟩
  · rintro t ⟨-, ht⟩
    have := congrFun ht 0
    simp only [Pi.one_apply, min_eq_right_iff] at this
    exact_mod_cast this

example : fixationTime (fun (t : ℝ≥0) (_ : Unit) => fun (_ : Fin 1) => min (t : ℝ) 1) () ≠
    1 / 2 := by
  have h : fixationTime (fun (t : ℝ≥0) (_ : Unit) => fun (_ : Fin 1) => min (t : ℝ) 1) () = 1 := by
    unfold fixationTime
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨one_pos, funext fun _ => by simp⟩
    · rintro t ⟨-, ht⟩
      have := congrFun ht 0
      simp only [Pi.one_apply, min_eq_right_iff] at this
      exact_mod_cast this
  rw [h]
  norm_num

/-- The process constantly at `1` is not an entrance law from `0`. -/
example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) :
    ¬ IsEntranceLaw (drift 1 1 b2) ρ2 ℱ P (fun _ _ => 1) := by
  rintro ⟨-, h0, -⟩
  have := h0.exists
  obtain ⟨_, hω⟩ := this
  have := congrFun hω 0
  norm_num at this

/-- The process constantly at `0` solves the martingale problem from `0` but is not an entrance
law: it does not leave `0`. -/
example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) :
    ¬ IsEntranceLaw (drift 1 1 b2) ρ2 ℱ P (fun _ _ => 0) := by
  rintro ⟨-, -, h⟩
  obtain ⟨_, hω⟩ := h.exists
  exact hω 1 one_pos rfl

/-- A founder solution is an entrance law, so the constant process at `1` is not one. -/
example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) :
    ¬ IsFounderSolution 1 1 b2 ρ2 0 ℱ P (fun _ _ => 1) := by
  rintro ⟨⟨-, h0, -⟩, -⟩
  obtain ⟨_, hω⟩ := h0.exists
  have := congrFun hω 0
  norm_num at this

/-- With weight `0` the diffusion term vanishes: the generator of the drift `1 - x` acts as a
first-order operator along the diagonal. -/
theorem wfGenerator_weight_zero (f : (Fin 1 → ℝ) → ℝ) (y : Fin 1 → ℝ) :
    wfGenerator (fun x _ => 1 - x 0) 0 f y = (1 - y 0) * deriv (fun u => f fun _ => u) (y 0) := by
  have hu : ∀ t : ℝ, y + t • Pi.single 0 (1 : ℝ) = fun _ => y 0 + t := fun t => by
    funext j
    rw [Fin.fin_one_eq_zero j]
    simp
  have hp : partialDeriv f 0 y = deriv (fun u => f fun _ => u) (y 0) := by
    rw [MetaMathlibExt.partialDeriv_spec]
    simp_rw [hu]
    rw [deriv_comp_const_add (f := fun u => f fun _ => u), add_zero]
  simp [wfGenerator, hp]

/-- A deterministic entrance law from `0`: weight `0`, drift `1 - x` and the path `1 - e^{-t}`. -/
theorem isEntranceLaw_exp {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 m) :
    IsEntranceLaw (fun x _ => 1 - x 0) (0 : Fin 1 → ℝ) ℱ P
      (fun t _ => fun _ => 1 - Real.exp (-(t : ℝ))) := by
  refine ⟨⟨fun t _ => ⟨fun _ => ?_, fun _ => ?_⟩, fun _ => by fun_prop,
    fun _ => stronglyMeasurable_const, fun f hf => ?_⟩, ae_of_all _ fun _ => ?_,
    ae_of_all _ fun _ t ht h => ?_⟩
  · have : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 t.2)
    simp only [Pi.zero_apply]
    linarith
  · have := Real.exp_pos (-(t : ℝ))
    simp only [Pi.one_apply]
    linarith
  · set φ : ℝ → ℝ := fun u => f fun _ => u with hφdef
    have hφ : ContDiff ℝ 2 φ := hf.comp (contDiff_pi.2 fun _ => contDiff_id)
    have hdiff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hcont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
    have key : ∀ t : ℝ≥0, f (fun _ => 1 - Real.exp (-(t : ℝ))) -
        f (fun _ => 1 - Real.exp (-((0 : ℝ≥0) : ℝ))) -
        ∫ s in (0 : ℝ)..(t : ℝ), wfGenerator (fun x _ => 1 - x 0) 0 f
          (fun _ => 1 - Real.exp (-((Real.toNNReal s : ℝ≥0) : ℝ))) = 0 := by
      intro t
      have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), wfGenerator (fun x _ => 1 - x 0) 0 f
          (fun _ => 1 - Real.exp (-((Real.toNNReal s : ℝ≥0) : ℝ))) =
          ∫ s in (0 : ℝ)..(t : ℝ), deriv φ (1 - Real.exp (-s)) * Real.exp (-s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hs
        simp only [wfGenerator_weight_zero, Real.coe_toNNReal s hs.1]
        ring
      have hder : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s => φ (1 - Real.exp (-s)))
          (deriv φ (1 - Real.exp (-s)) * Real.exp (-s)) s := by
        intro s _
        have hin : HasDerivAt (fun s => 1 - Real.exp (-s)) (Real.exp (-s)) s := by
          have := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_sub 1
          simpa using this
        exact (hdiff _).hasDerivAt.comp s hin
      have hint : IntervalIntegrable (fun s => deriv φ (1 - Real.exp (-s)) * Real.exp (-s))
          MeasureTheory.volume 0 t :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
      simp [hφdef]
    convert martingale_zero ℝ ℱ P using 1
    funext t ω
    exact key t
  · funext _
    simp
  · have h0 := congrFun h 0
    simp only [Pi.zero_apply, sub_eq_zero] at h0
    have := Real.exp_eq_one_iff (-(t : ℝ)) |>.1 h0.symm
    have ht' : (0 : ℝ) < t := ht
    linarith

/-- The constant solutions `ε e_0` of the degenerate conditioned system (weight `0`, no
migration) converge to the constant process `0`. -/
theorem isFounderLimit_zero :
    IsFounderLimit 1 1 (0 : Fin 1 → Fin 1 → ℝ) 0 0 (Measure.dirac ())
      (fun (_ : ℝ≥0) (_ : Unit) => (0 : Fin 1 → ℝ)) := by
  refine ⟨Unit, inferInstance, fun _ => Measure.dirac (), fun _ => ⊥,
    fun ε _ _ => fun _ => ε, fun ε hε hε1 => ⟨inferInstance, ⟨fun _ _ => ⟨fun _ => hε.le,
    fun _ => hε1⟩, fun _ => continuous_const, stronglyAdapted_const _ _, fun f _ => ?_⟩,
    ae_of_all _ fun _ => ?_⟩, fun n τ g => ?_⟩
  · have hgen : ∀ x, wfGenerator (conditionedDrift 1 1 (0 : Fin 1 → Fin 1 → ℝ) 0) 0 f x = 0 :=
      fun x => by simp [wfGenerator, conditionedDrift, weightedFreq]
    simp only [hgen, sub_self, intervalIntegral.integral_zero]
    exact martingale_zero ℝ ⊥ (Measure.dirac ())
  · funext i
    fin_cases i
    simp
  · simp only [integral_dirac]
    have hc : Continuous fun ε : ℝ => (fun (_ : Fin n) (_ : Fin 1) => ε) :=
      continuous_pi fun _ => continuous_pi fun _ => continuous_id
    exact ((g.continuous.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds

/-- A bounded continuous function separating the frequencies `0` and `1` at one time. -/
noncomputable def gClip : BoundedContinuousFunction (Fin 1 → Fin 1 → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun z => max 0 (min 1 (z 0 0)), by fun_prop⟩ 1
    fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : max 0 (min 1 (x 0 0)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h2 : max 0 (min 1 (y 0 0)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h3 : 0 ≤ max 0 (min 1 (x 0 0)) := le_max_left _ _
      have h4 : 0 ≤ max 0 (min 1 (y 0 0)) := le_max_left _ _
      rw [abs_sub_le_iff]
      constructor <;> linarith

/-- No family started at `ε e_0` converges to the constant process `1`: at time `0` the
expectations tend to the value at `0`. -/
example {α μ : ℝ} :
    ¬ IsFounderLimit α μ (0 : Fin 1 → Fin 1 → ℝ) 0 0 (Measure.dirac ())
      (fun (_ : ℝ≥0) (_ : Unit) => (1 : Fin 1 → ℝ)) := by
  rintro ⟨Ω', m', P', ℱ', Y, hY, hlim⟩
  have h := hlim 1 ![0] gClip
  have hev : (fun ε => ∫ ω, gClip (fun k => Y ε ((![0] : Fin 1 → ℝ≥0) k) ω) ∂(P' ε)) =ᶠ[𝓝[>] 0]
      fun ε => ε := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    obtain ⟨hP, -, h0⟩ := hY ε hε.1 hε.2
    have hc : (fun ω => gClip (fun k => Y ε ((![0] : Fin 1 → ℝ≥0) k) ω)) =ᵐ[P' ε]
        fun _ => ε := by
      filter_upwards [h0] with ω hω
      simp only [Matrix.cons_val_fin_one, hω, gClip, BoundedContinuousFunction.mkOfBound_coe,
        ContinuousMap.coe_mk, Pi.single_eq_same]
      rw [min_eq_right hε.2, max_eq_right hε.1.le]
    rw [integral_congr_ae hc, integral_const, probReal_univ, one_smul]
  have h1 : ∫ ω, gClip (fun k => (fun (_ : ℝ≥0) (_ : Unit) => (1 : Fin 1 → ℝ))
      ((![0] : Fin 1 → ℝ≥0) k) ω) ∂(Measure.dirac ()) = 1 := by
    simp [gClip]
  rw [h1] at h
  have h2 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique (h.congr' hev) h2
  norm_num at this

/-! ### The ancestral selection graph -/

example : dualityFunction ![1 / 2, 0] ![2, 3] = 1 / 4 := by
  norm_num [dualityFunction, Fin.prod_univ_two]

example : dualityFunction ![1 / 2, 0] ![2, 3] ≠ 1 / 2 := by
  norm_num [dualityFunction, Fin.prod_univ_two]

example (F : (Fin 2 → ℕ) → ℝ) : asgGenerator 1 1 b2 ρ2 F 0 = 0 := by
  simp [asgGenerator]

/-- Indicator of the state `2` in one colony. -/
noncomputable def F2 : (Fin 1 → ℕ) → ℝ := fun k => if k = ![2] then 1 else 0

theorem F2_support : (Function.support F2).Finite :=
  (Set.finite_singleton ![2]).subset fun k hk => Set.mem_singleton_iff.mpr (by
    by_contra h
    exact hk (by simp [F2, h]))

theorem asgGenerator_F2 : asgGenerator 1 0 b1 ![1] F2 ![1] = 1 := by
  have h2 : (![1] : Fin 1 → ℕ) + Pi.single 0 1 = ![2] := by
    funext i; fin_cases i; rfl
  have h1 : (![1] : Fin 1 → ℕ) ≠ ![2] := by decide
  have hc : Nat.choose 1 2 = 0 := by decide
  simp only [asgGenerator, Fin.sum_univ_one, Matrix.cons_val_zero, b1, h2, hc]
  simp [F2, h1]

example : asgGenerator 1 0 b1 ![1] F2 ![1] ≠ 0 := by rw [asgGenerator_F2]; norm_num

/-- The duality identity at a concrete point. -/
example : wfGenerator (drift 1 1 b2) ρ2 (fun z => dualityFunction z ![1, 2]) ![1 / 2, 1 / 3] =
    asgGenerator 1 1 b2 ρ2 (dualityFunction ![1 / 2, 1 / 3]) ![1, 2] :=
  wfGenerator_dualityFunction 1 1 b2 ρ2 _ _

example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) :
    IsASGCountingProcess 1 1 b2 ρ2 ℱ P (fun _ _ => 0) := by
  refine ⟨fun _ => measurable_const, fun _ _ => ⟨1, one_pos, fun _ _ _ => rfl⟩, fun F _ => ?_⟩
  have hgen : asgGenerator 1 1 b2 ρ2 F 0 = 0 := by simp [asgGenerator]
  simp only [hgen, sub_self, intervalIntegral.integral_zero]
  exact martingale_zero ℝ ℱ P

/-- A graph of one particle that never branches is not the ancestral selection graph. -/
example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) :
    ¬ IsASGCountingProcess 1 0 b1 ![1] ℱ P (fun _ _ => ![1]) := by
  intro h
  have hG : asgGenerator 1 0 b1 ![1] F2 ![1] ≠ 0 := by rw [asgGenerator_F2]; norm_num
  exact not_martingale_linear _ _ hG (h.2.2 F2 F2_support)

/-- Indicator of the state `(2, 2)` in one colony. -/
noncomputable def G2 : (Fin 1 → ℕ) × (Fin 1 → ℕ) → ℝ := fun z => if z = (![2], ![2]) then 1 else 0

theorem G2_support : (Function.support G2).Finite :=
  (Set.finite_singleton (![2], ![2])).subset fun z hz => Set.mem_singleton_iff.mpr (by
    by_contra h
    exact hz (by simp [G2, h]))

theorem markedGenerator_G2 : markedGenerator 1 0 b1 ![1] G2 (![1], ![1]) = 1 := by
  have h2 : (![1] : Fin 1 → ℕ) + Pi.single 0 1 = ![2] := by
    funext i; fin_cases i; rfl
  have h1 : ((![1] : Fin 1 → ℕ), (![1] : Fin 1 → ℕ)) ≠ (![2], ![2]) := by decide
  have hc : Nat.choose 1 2 = 0 := by decide
  simp only [markedGenerator, Fin.sum_univ_one, Matrix.cons_val_zero, b1, h2, hc]
  simp [G2, h1]

example (F : (Fin 2 → ℕ) × (Fin 2 → ℕ) → ℝ) : markedGenerator 1 1 b2 ρ2 F (0, 0) = 0 := by
  simp [markedGenerator]

example : markedGenerator 1 0 b1 ![1] G2 (![1], ![1]) ≠ 0 := by
  rw [markedGenerator_G2]; norm_num

/-- On functions of `ℓ` alone the marked graph has the generator of the ancestral selection
graph. -/
example (F : (Fin 2 → ℕ) → ℝ) :
    markedGenerator 1 1 b2 ρ2 (fun z => F z.1) (![3, 1], ![1, 0]) =
      asgGenerator 1 1 b2 ρ2 F ![3, 1] :=
  markedGenerator_fst 1 1 b2 ρ2 F (fun i => by fin_cases i <;> decide)

example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 m) :
    IsMarkedASGProcess 1 1 b2 ρ2 ℱ P (fun _ _ => (0, 0)) := by
  refine ⟨fun _ => measurable_const, fun _ _ => ⟨1, one_pos, fun _ _ _ => rfl⟩, fun F _ => ?_⟩
  have hgen : markedGenerator 1 1 b2 ρ2 F (0, 0) = 0 := by simp [markedGenerator]
  simp only [hgen, sub_self, intervalIntegral.integral_zero]
  exact martingale_zero ℝ ℱ P

example {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) :
    ¬ IsMarkedASGProcess 1 0 b1 ![1] ℱ P (fun _ _ => (![1], ![1])) := by
  intro h
  have hG : markedGenerator 1 0 b1 ![1] G2 (![1], ![1]) ≠ 0 := by
    rw [markedGenerator_G2]; norm_num
  exact not_martingale_linear _ _ hG (h.2.2 G2 G2_support)

/-- A path whose unmarked particle disappears at time `1`. -/
noncomputable def Zpath : ℝ≥0 → Unit → (Fin 1 → ℕ) × (Fin 1 → ℕ) :=
  fun t _ => if t < 1 then (![2], ![1]) else (![1], ![1])

theorem markedHitTime_Zpath : markedHitTime Zpath () = 1 := by
  unfold markedHitTime Zpath
  apply IsLeast.csInf_eq
  constructor
  · simp
  · intro t ht
    by_contra h
    have h' : t < 1 := lt_of_not_ge h
    simp only [h', ↓reduceIte, Set.mem_ofPred_eq] at ht
    exact absurd ht (by decide)

example : markedHitTime Zpath () ≠ 0 := by rw [markedHitTime_Zpath]; norm_num

/-! ### The deterministic epidemic -/

/-- Forward rates of three colonies on a path `0 - 1 - 2`. -/
noncomputable def a3 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

theorem a3_irreducible : ∀ j, Relation.ReflTransGen (fun k l => k ≠ l ∧ 0 < a3 k l) 0 j := by
  intro j
  fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨by decide, by norm_num [a3]⟩
  · have h01 : Relation.ReflTransGen (fun k l => k ≠ l ∧ 0 < a3 k l) 0 1 :=
      Relation.ReflTransGen.single ⟨by decide, by norm_num [a3]⟩
    exact h01.tail ⟨by decide, by norm_num [a3]⟩

theorem two_notMem_reachSet_one : (2 : Fin 3) ∉ reachSet a3 0 1 := by
  simp [reachSet, a3]

theorem reachSet_two : reachSet a3 0 2 = Set.univ := by
  have h0 : (0 : Fin 3) ∈ reachSet a3 0 0 := Set.mem_singleton 0
  have h1 : (1 : Fin 3) ∈ reachSet a3 0 1 := Or.inr ⟨0, h0, by decide, by norm_num [a3]⟩
  have h2 : (2 : Fin 3) ∈ reachSet a3 0 2 := Or.inr ⟨1, h1, by decide, by norm_num [a3]⟩
  refine Set.eq_univ_of_forall fun j => ?_
  fin_cases j
  · exact reachSet_mono a3 0 (by norm_num) h0
  · exact reachSet_mono a3 0 (by norm_num) h1
  · exact h2

theorem percolationSteps_a3 : percolationSteps a3 0 = 2 := by
  apply le_antisymm (Nat.sInf_le reachSet_two)
  by_contra h
  have hle : percolationSteps a3 0 ≤ 1 := by unfold percolationSteps; omega
  have hmem : reachSet a3 0 (percolationSteps a3 0) = Set.univ :=
    Nat.sInf_mem (s := {n | reachSet a3 0 n = Set.univ}) ⟨2, reachSet_two⟩
  have := reachSet_mono a3 0 hle (hmem ▸ Set.mem_univ (2 : Fin 3))
  exact two_notMem_reachSet_one this

example : percolationSteps a3 0 ≠ 1 := by rw [percolationSteps_a3]; norm_num

example : deterministicEpidemic a3 0 (1 / 2) 1 2 = 1 := by
  unfold deterministicEpidemic
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨2, reachSet_two ▸ Set.mem_univ _, by norm_num⟩

example : deterministicEpidemic a3 0 (1 / 2) (1 / 2) 2 = 0 := by
  unfold deterministicEpidemic
  rw [Set.indicator_of_notMem]
  rintro ⟨n, hn, hnt⟩
  have hn1 : n ≤ 1 := by
    have : (n : ℝ) ≤ 1 := by linarith
    exact_mod_cast this
  exact two_notMem_reachSet_one (reachSet_mono a3 0 hn1 hn)

example : deterministicEpidemicTime a3 0 (1 / 2) = 1 := by
  rw [deterministicEpidemicTime_eq a3_irreducible (by norm_num), percolationSteps_a3]
  norm_num

example : deterministicEpidemicTime a3 0 (1 / 2) ≠ 2 := by
  rw [deterministicEpidemicTime_eq a3_irreducible (by norm_num), percolationSteps_a3]
  norm_num

/-! ### The random epidemic -/

/-- Forward rates of two colonies linked both ways. -/
noncomputable def a2 : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![1, 0]]

/-- Equal weights. -/
noncomputable def ρh : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem erase_one : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

theorem cumulativeHazard_a2 (τ : Fin 2 → ℝ≥0∞) (t : ℝ≥0∞) :
    cumulativeHazard a2 ρh τ 1 t = t - (τ 0 + 1) := by
  simp [cumulativeHazard, erase_one, a2, ρh]

example : cumulativeHazard a2 ρh ![0, ⊤] 1 3 = 2 := by
  rw [cumulativeHazard_a2]
  simp only [Matrix.cons_val_zero, zero_add]
  rw [show (3 : ℝ≥0∞) = 2 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]

example : cumulativeHazard a2 ρh ![0, ⊤] 1 (1 / 2) = 0 := by
  rw [cumulativeHazard_a2]
  simp only [Matrix.cons_val_zero, zero_add]
  exact tsub_eq_zero_of_le (by norm_num)

theorem one_le_sub_one_iff (t : ℝ≥0∞) : 1 ≤ t - 1 ↔ 2 ≤ t := by
  rcases le_total 1 t with h | h
  · rw [ENNReal.le_sub_iff_add_le_right ENNReal.one_ne_top h, one_add_one_eq_two]
  · rw [tsub_eq_zero_of_le h]
    constructor
    · intro h'
      exact absurd h' (by norm_num)
    · intro h'
      exact absurd (h'.trans h) (by norm_num)

/-- Clocks with value `1`. -/
noncomputable def E2 : Fin 2 → ℝ≥0∞ := fun _ => 1

theorem infectionUpdate_one (τ : Fin 2 → ℝ≥0∞) (hτ : τ 0 = 0) :
    infectionUpdate a2 ρh 0 E2 τ 1 = 2 := by
  unfold infectionUpdate
  simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, cumulativeHazard_a2, hτ, zero_add, E2,
    one_le_sub_one_iff]
  exact le_antisymm (sInf_le (by simp)) (le_sInf fun _ h => by simpa using h)

example : infectionUpdate a2 ρh 0 E2 ![0, ⊤] 1 = 2 := infectionUpdate_one _ rfl

example : infectionUpdate a2 ρh 0 E2 ![0, ⊤] 0 = 0 := by simp [infectionUpdate]

theorem epidemicTimes_a2 : epidemicTimes a2 ρh 0 E2 = ![0, 2] := by
  refine (eq_epidemicTimes ?_).symm
  funext j
  fin_cases j
  · simp [infectionUpdate]
  · exact infectionUpdate_one _ rfl

example : epidemicTimes a2 ρh 0 E2 ≠ ![0, 1] := by
  rw [epidemicTimes_a2]
  intro h
  have := congrFun h 1
  norm_num at this

example : epidemicState ![0, 2] 3 1 = 2 := by
  norm_num [epidemicState]

example : epidemicState ![0, 2] 2 1 = 1 := by
  norm_num [epidemicState]

example : epidemicState ![0, 2] 1 1 = 0 := by
  norm_num [epidemicState]

theorem randomEpidemicTime_a2 : randomEpidemicTime a2 ρh 0 E2 = 3 := by
  rw [randomEpidemicTime_eq, epidemicTimes_a2]
  have hsup : Finset.univ.sup (![0, 2] : Fin 2 → ℝ≥0∞) = 2 := by
    apply le_antisymm
    · exact Finset.sup_le fun j _ => by fin_cases j <;> simp
    · simp
  rw [hsup]
  norm_num

example : randomEpidemicTime a2 ρh 0 E2 ≠ 2 := by
  rw [randomEpidemicTime_a2]
  norm_num

end DomainsTest.Biology.PopulationGenetics.StructuredSweep
