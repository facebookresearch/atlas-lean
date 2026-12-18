/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.ScaledIterate
import Mathlib.Analysis.PSeries

/-!
# Tests for the scaled-iterate lemma

Checks of the box-radius construction, Lemma 3 (`box_invariant`) and the scaled-iterate lemma
`ae_scaledIterate` (Tsitsiklis 1994, proof of Theorem 1), on explicit models with one component
and unit weights:

* `box_invariant_needs_param`: `F ≡ 3` satisfies the growth bound (9) with `β = 0`, `D = 3`, but
  the box parameters `G₀ = ε = 1` violate `(1 + ε) (β G₀ + D) ≤ G₀`; every other hypothesis of
  `box_invariant` holds at `t₀ = 0`, and the bound fails at `n = 1`;
* `box_invariant_needs_step_le_one`: a step `α 0 = 3` outside `[0, 1]` breaks the bound, with
  every other hypothesis of `box_invariant` in force;
* `scaled_needs_growth`: `F y = 2 y` violates (9) for every `β < 1`, and the iterate `t + 1`
  defeats the conclusion of `ae_scaledIterate` (Assumption 6 cannot be dropped);
* `scaled_needs_centering`: the noise `w t = 2 (t + 1)` meets the conditional second-moment
  clause with `A = 0`, `B = 4` but is not centered, and again the iterate is `t + 1`;
* positive controls: a deterministic model, and a fair coin with `ℱ 0` trivial, `ℱ t` everything
  for `t ≥ 1`, noise `±1` at time `0`, the map `F y = y / 2` and the delay `τ = t - 1`, both meet
  every hypothesis of `ae_scaledIterate`, which applies to them;
* the box radius on a concrete running maximum (a step without exit, a jump to the grid value),
  eqs. (13) and (14) on it, adaptation of the coin model's iterates, and admissible box
  parameters for `β = 1 / 2`, `D = 1`;
* `weightedMaxNorm_eq_norm_div` and `runMax_one_eq_norm` on one coordinate and on none;
* `anyMap_scaledIterate`: the adapted form `ae_scaledIterate_of_stronglyAdapted` applies to the
  iterates of every map with the growth bound (9), measurable or not, and
  `ae_uniform_tail_scaledNoise_of_stronglyAdapted` to a process that follows no update rule.

The models on `Unit` take their step sizes `1 / (t + 1)` and measurability from the shared facts
`harmonicStep_mem`, `harmonicStep_tendsto`, `harmonicStep_sq_le` and `stronglyMeasurable_unit`.
-/

@[expose] public section

namespace Cslib.MachineLearning.ScaledIterateTests

open MeasureTheory Filter Topology
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate

/-! ### Shared models -/

/-- Unit weights on one component. -/
def unitWeight : Unit → ℝ := fun _ => 1

/-- The constant filtration of the one-point space. -/
def unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤

/-- Harmonic step sizes `α t = 1 / (t + 1)`. -/
noncomputable def harmonicStep {ι Ω : Type*} : ι → ℕ → Ω → ℝ := fun _ t _ => 1 / ((t : ℝ) + 1)

theorem harmonicStep_mem {ι Ω : Type*} (i : ι) (t : ℕ) (ω : Ω) :
    harmonicStep i t ω ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [harmonicStep, Set.mem_Icc]
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hle : (1 : ℝ) ≤ (t : ℝ) + 1 := by
    have hn := Nat.cast_nonneg (α := ℝ) t
    linarith
  exact ⟨le_of_lt (one_div_pos.mpr hpos), (div_le_one hpos).mpr hle⟩

theorem harmonicStep_tendsto {ι Ω : Type*} (i : ι) (ω : Ω) :
    Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep i t ω) atTop atTop := by
  simpa [harmonicStep] using
    Real.tendsto_sum_range_one_div_nat_succ_atTop

private theorem sa_t_sq_aux (n : ℕ) :
    ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2 ≤
      2 - 2 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
      push_cast
      ring
    rw [hcast]
    have hterm : (1 / ((n : ℝ) + 1)) ^ 2 ≤
        2 / ((n : ℝ) + 1) - 2 / ((n : ℝ) + 2) := by
      have h1n : (n : ℝ) + 1 ≠ 0 := ne_of_gt h1
      have h2n : (n : ℝ) + 2 ≠ 0 := ne_of_gt h2
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

theorem harmonicStep_sq_le {ι Ω : Type*} (i : ι) (ω : Ω) (n : ℕ) :
    ∑ t ∈ Finset.range n, harmonicStep i t ω ^ 2 ≤ 2 := by
  simp only [harmonicStep]
  calc ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) ^ 2
      ≤ 2 - 2 / ((n : ℝ) + 1) := sa_t_sq_aux n
    _ ≤ 2 := by
      have hnn : (0 : ℝ) ≤ 2 / ((n : ℝ) + 1) := by positivity
      linarith

/-- Every function on the one-point space is strongly measurable, for every σ-algebra. -/
theorem stronglyMeasurable_unit {m : MeasurableSpace Unit} {β : Type*} [TopologicalSpace β]
    (f : Unit → β) : StronglyMeasurable[m] f := by
  have hf : f = fun _ => f () := by
    funext u
    cases u
    rfl
  rw [hf]
  exact stronglyMeasurable_const

/-! ### Lemma 3 needs the box-parameter condition -/

/-- One full step `α 0 = 1`, then none. -/
def paramStep : Unit → ℕ → Unit → ℝ := fun _ t _ => if t = 0 then 1 else 0

/-- The iterate of `F ≡ 3` from `x 0 = 0` under `paramStep`, without noise. -/
def paramIterate : ℕ → Unit → Unit → ℝ := fun t _ _ => if t = 0 then 0 else 3

private theorem sa_t_restart_zero {Ω : Type*} (α w : ℕ → Ω → ℝ)
    (hw : ∀ t ω, w t ω = 0) (t₀ n : ℕ) (ω : Ω) :
    restart α w t₀ n ω = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw0 : w (t₀ + n) ω = 0 := hw _ _
    simp [restart, ih, hw0]

/-- `F ≡ 3` satisfies (9) with `β = 0`, `D = 3`, and `G₀ = ε = 1` violate the box-parameter
condition; every other hypothesis of `box_invariant` holds at `t₀ = 0`, and the bound of its
conclusion fails at `n = 1`. -/
theorem box_invariant_needs_param :
    IsAsyncIteration (fun _ _ => 3) paramStep (fun _ _ _ => 0) (fun _ _ t _ => t) paramIterate ∧
      (∀ y, weightedMaxNorm unitWeight (fun _ => 3) ≤ 0 * weightedMaxNorm unitWeight y + 3) ∧
      (¬(1 + 1) * (0 * 1 + 3) ≤ (1 : ℝ)) ∧
      (∀ i t, paramStep i t () ∈ Set.Icc (0 : ℝ) 1) ∧
      runMax unitWeight (fun s => paramIterate s ()) 0 ≤
        boxProcess unitWeight 1 1 paramIterate 0 () ∧
      (∀ i n, |restart (paramStep i)
        (scaledNoise unitWeight (boxProcess unitWeight 1 1 paramIterate) (fun _ _ _ => 0) i) 0 n
          ()| ≤ 1) ∧
      ¬∀ i, |paramIterate (0 + 1) () i / unitWeight i -
          boxProcess unitWeight 1 1 paramIterate 0 () * restart (paramStep i)
            (scaledNoise unitWeight (boxProcess unitWeight 1 1 paramIterate) (fun _ _ _ => 0) i) 0
              1 ()| ≤
        boxProcess unitWeight 1 1 paramIterate 0 () := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i
    cases t with
    | zero =>
      simp [paramIterate, paramStep]
    | succ n =>
      simp [paramIterate, paramStep]
  · intro y
    have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => by
      simp [unitWeight]
    have hle : weightedMaxNorm unitWeight (fun _ => (3 : ℝ)) ≤ 3 :=
      weightedMaxNorm_le hv (by norm_num) (fun i => by
        simp [unitWeight])
    simpa using hle
  · norm_num
  · intro i t
    simp only [paramStep]
    by_cases h : t = 0
    · simp [h, Set.mem_Icc]
    · simp [h, Set.mem_Icc]
  · simp only [boxProcess, boxRadius_zero]
    exact le_max_left _ _
  · intro i n
    have hw : ∀ t ω, scaledNoise unitWeight
        (boxProcess unitWeight 1 1 paramIterate)
        (fun _ _ _ => (0 : ℝ)) i t ω = 0 := fun t ω => by
      simp [scaledNoise]
    have hz := sa_t_restart_zero (paramStep i) _ hw 0 n ()
    rw [hz]
    norm_num
  · intro hcon
    have h0 := hcon ()
    have hpar1 : paramIterate (0 + 1) () () = 3 := by
      simp [paramIterate]
    have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => by
      simp [unitWeight]
    have hM0 : runMax unitWeight (fun s => paramIterate s ()) 0 = 0 := by
      have hrun : runMax unitWeight (fun s => paramIterate s ()) 0 =
          weightedMaxNorm unitWeight (paramIterate 0 ()) :=
        runMax_zero _ _
      have hpar0 : paramIterate 0 () = fun _ => (0 : ℝ) := by
        funext i
        simp [paramIterate]
      rw [hrun, hpar0]
      have hle : weightedMaxNorm unitWeight (fun _ => (0 : ℝ)) ≤ 0 :=
        weightedMaxNorm_le hv (le_refl 0) (fun i => by
          simp [unitWeight])
      have hge : (0 : ℝ) ≤
          weightedMaxNorm unitWeight (fun _ => (0 : ℝ)) :=
        weightedMaxNorm_nonneg hv _
      exact le_antisymm hle hge
    have hbox : boxProcess unitWeight 1 1 paramIterate 0 () = 1 := by
      simp only [boxProcess, boxRadius_zero, hM0]
      norm_num
    have hw0 : ∀ t ω, scaledNoise unitWeight
        (boxProcess unitWeight 1 1 paramIterate)
        (fun _ _ _ => (0 : ℝ)) () t ω = 0 := fun t ω => by
      simp [scaledNoise]
    have hrst : restart (paramStep ()) (scaledNoise unitWeight
        (boxProcess unitWeight 1 1 paramIterate)
        (fun _ _ _ => (0 : ℝ)) ()) 0 1 () = 0 :=
      sa_t_restart_zero _ _ hw0 0 1 ()
    have hwgt : unitWeight () = 1 := rfl
    rw [hpar1, hwgt, hbox, hrst] at h0
    norm_num at h0

/-! ### Lemma 3 needs steps in `[0, 1]` -/

/-- One step `α 0 = 3`, outside `[0, 1]`, then none. -/
def bigStep : Unit → ℕ → Unit → ℝ := fun _ t _ => if t = 0 then 3 else 0

/-- The iterate of `F ≡ 0` from `x 0 = 1` under `bigStep`, without noise. -/
def bigStepIterate : ℕ → Unit → Unit → ℝ := fun t _ _ => if t = 0 then 1 else -2

/-- With `F ≡ 0`, `G₀ = 1` and `ε = 1 / 2`, every hypothesis of `box_invariant` but the step bound
holds at `t₀ = 0`, and the bound of its conclusion fails at `n = 1`. -/
theorem box_invariant_needs_step_le_one :
    IsAsyncIteration (fun _ _ => 0) bigStep (fun _ _ _ => 0) (fun _ _ t _ => t) bigStepIterate ∧
      (∀ y, weightedMaxNorm unitWeight (fun _ => 0) ≤ 0 * weightedMaxNorm unitWeight y + 0) ∧
      (1 + 1 / 2) * (0 * 1 + 0) ≤ (1 : ℝ) ∧
      (¬∀ i t, bigStep i t () ∈ Set.Icc (0 : ℝ) 1) ∧
      runMax unitWeight (fun s => bigStepIterate s ()) 0 ≤
        boxProcess unitWeight 1 (1 / 2) bigStepIterate 0 () ∧
      (∀ i n, |restart (bigStep i)
        (scaledNoise unitWeight (boxProcess unitWeight 1 (1 / 2) bigStepIterate) (fun _ _ _ => 0)
          i) 0 n ()| ≤ 1 / 2) ∧
      ¬∀ i, |bigStepIterate (0 + 1) () i / unitWeight i -
          boxProcess unitWeight 1 (1 / 2) bigStepIterate 0 () * restart (bigStep i)
            (scaledNoise unitWeight (boxProcess unitWeight 1 (1 / 2) bigStepIterate)
              (fun _ _ _ => 0) i) 0 1 ()| ≤
        boxProcess unitWeight 1 (1 / 2) bigStepIterate 0 () := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i
    cases t with
    | zero =>
      simp only [bigStep, bigStepIterate]
      norm_num
    | succ n =>
      simp [bigStep, bigStepIterate]
  · intro y
    have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => by
      simp [unitWeight]
    have hle : weightedMaxNorm unitWeight (fun _ => (0 : ℝ)) ≤ 0 :=
      weightedMaxNorm_le hv (le_refl 0) (fun i => by
        simp [unitWeight])
    simpa using hle
  · norm_num
  · intro hcon
    have h0 := hcon () 0
    simp [bigStep, Set.mem_Icc] at h0
  · simp only [boxProcess, boxRadius_zero]
    exact le_max_left _ _
  · intro i n
    have hw : ∀ t ω, scaledNoise unitWeight
        (boxProcess unitWeight 1 (1 / 2) bigStepIterate)
        (fun _ _ _ => (0 : ℝ)) i t ω = 0 := fun t ω => by
      simp [scaledNoise]
    have hz := sa_t_restart_zero (bigStep i) _ hw 0 n ()
    rw [hz]
    norm_num
  · intro hcon
    have h0 := hcon ()
    have hbig1 : bigStepIterate (0 + 1) () () = -2 := by
      simp [bigStepIterate]
    have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => by
      simp [unitWeight]
    have hM0 : runMax unitWeight (fun s => bigStepIterate s ()) 0 = 1 := by
      have hrun : runMax unitWeight (fun s => bigStepIterate s ()) 0 =
          weightedMaxNorm unitWeight (bigStepIterate 0 ()) :=
        runMax_zero _ _
      have hbig0 : bigStepIterate 0 () = fun _ => (1 : ℝ) := by
        funext i
        simp [bigStepIterate]
      rw [hrun, hbig0]
      have hle : weightedMaxNorm unitWeight (fun _ => (1 : ℝ)) ≤ 1 :=
        weightedMaxNorm_le hv (by norm_num) (fun i => by
          simp [unitWeight])
      have hge : (1 : ℝ) ≤
          weightedMaxNorm unitWeight (fun _ => (1 : ℝ)) := by
        have hdiv :=
          div_le_weightedMaxNorm unitWeight (fun _ => (1 : ℝ)) ()
        simpa [unitWeight] using hdiv
      exact le_antisymm hle hge
    have hbox : boxProcess unitWeight 1 (1 / 2) bigStepIterate 0 () = 1 := by
      simp only [boxProcess, boxRadius_zero, hM0]
      norm_num
    have hw0 : ∀ t ω, scaledNoise unitWeight
        (boxProcess unitWeight 1 (1 / 2) bigStepIterate)
        (fun _ _ _ => (0 : ℝ)) () t ω = 0 := fun t ω => by
      simp [scaledNoise]
    have hrst : restart (bigStep ()) (scaledNoise unitWeight
        (boxProcess unitWeight 1 (1 / 2) bigStepIterate)
        (fun _ _ _ => (0 : ℝ)) ()) 0 1 () = 0 :=
      sa_t_restart_zero _ _ hw0 0 1 ()
    have hwgt : unitWeight () = 1 := rfl
    rw [hbig1, hwgt, hbox, hrst] at h0
    norm_num at h0

/-! ### The scaled-iterate lemma needs Assumption 6 and centering -/

/-- The unbounded iterate `x t = t + 1`. -/
noncomputable def linearIterate : ℕ → Unit → Unit → ℝ := fun t _ _ => (t : ℝ) + 1

private theorem sa_t_centered_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure[m0] Ω} {m : MeasurableSpace Ω} {B : Ω → ℝ}
    (hB : ∀ ω, B ω = 0) : IsCenteredNoise m μ (fun _ => 0) B := by
  refine ⟨?_, ?_⟩
  · have h0 : (fun _ : Ω => ENNReal.ofReal ((0 : ℝ) ^ 2)) = 0 := by
      funext ω
      simp
    have hB0 : (fun ω : Ω => ENNReal.ofReal (B ω)) = 0 := by
      funext ω
      simp [hB ω]
    rw [h0, hB0, condLExp_zero]
  · have hpos : (fun _ : Ω => ENNReal.ofReal (0 : ℝ)) = 0 := by
      funext ω
      simp
    have hneg : (fun _ : Ω => ENNReal.ofReal (-(0 : ℝ))) = 0 := by
      funext ω
      simp
    rw [hpos, hneg, condLExp_zero]

/-- **Assumption 6 cannot be dropped.** `F y = 2 y` without noise drives `x t = t + 1` with the
harmonic steps; the map is measurable and the noise is centered, (9) fails for every `β < 1`, and
the conclusion of `ae_scaledIterate` fails for `G₀ = ε = 1`. -/
theorem scaled_needs_growth :
    IsAsyncIteration (fun y i => 2 * y i) harmonicStep (fun _ _ _ => 0) (fun _ _ t _ => t)
        linearIterate ∧
      Measurable (fun (y : Unit → ℝ) (i : Unit) => 2 * y i) ∧
      (∀ (_ : Unit) (t : ℕ), IsCenteredNoise (unitFiltration t) (Measure.dirac ()) (fun _ => 0)
        fun ω => 0 + 0 * runMax (fun _ => 1) (fun s => linearIterate s ω) t ^ 2) ∧
      (∀ β D : ℝ, β < 1 → ¬∀ y,
        weightedMaxNorm unitWeight (fun i => 2 * y i) ≤ β * weightedMaxNorm unitWeight y + D) ∧
      ¬∀ᵐ ω ∂(Measure.dirac ()), ∃ T, ∀ t₀ ≥ T,
        runMax unitWeight (fun s => linearIterate s ω) t₀ ≤
            boxProcess unitWeight 1 1 linearIterate t₀ ω →
          ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) ω =
              boxProcess unitWeight 1 1 linearIterate t₀ ω ∧
            ∀ i, |linearIterate (t₀ + n) ω i| ≤
              unitWeight i * ((1 + 1) * boxProcess unitWeight 1 1 linearIterate t₀ ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i
    simp only [linearIterate, harmonicStep, delayedState]
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hne : (t : ℝ) + 1 ≠ 0 := ne_of_gt hpos
    push_cast
    field_simp
    ring
  · exact measurable_pi_iff.mpr fun i =>
      measurable_const.mul (measurable_pi_apply i)
  · intro i t
    apply sa_t_centered_zero
    intro ω
    simp
  · intro β D hβ hcon
    set c : ℝ := |D| + 1 with hc
    have hcpos : 0 < c := by
      have hD : (0 : ℝ) ≤ |D| := abs_nonneg _
      linarith
    have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => by
      simp [unitWeight]
    have hLHS : weightedMaxNorm unitWeight (fun _ : Unit => 2 * c) = 2 * c := by
      have hnn : (0 : ℝ) ≤ 2 * c := by linarith
      have habs : |2 * c| = 2 * c := abs_of_nonneg hnn
      have hle : weightedMaxNorm unitWeight (fun _ : Unit => 2 * c) ≤ 2 * c :=
        weightedMaxNorm_le hv hnn (fun i => by
          simp [unitWeight, habs])
      have hge : (2 : ℝ) * c ≤
          weightedMaxNorm unitWeight (fun _ : Unit => 2 * c) := by
        have hdiv :=
          div_le_weightedMaxNorm unitWeight (fun _ : Unit => 2 * c) ()
        simpa [unitWeight, habs] using hdiv
      exact le_antisymm hle hge
    have hRHS : weightedMaxNorm unitWeight (fun _ : Unit => c) = c := by
      have hnn : (0 : ℝ) ≤ c := le_of_lt hcpos
      have habs : |c| = c := abs_of_nonneg hnn
      have hle : weightedMaxNorm unitWeight (fun _ : Unit => c) ≤ c :=
        weightedMaxNorm_le hv hnn (fun i => by
          simp [unitWeight, habs])
      have hge : c ≤ weightedMaxNorm unitWeight (fun _ : Unit => c) := by
        have hdiv :=
          div_le_weightedMaxNorm unitWeight (fun _ : Unit => c) ()
        simpa [unitWeight, habs] using hdiv
      exact le_antisymm hle hge
    have h := hcon (fun _ => c)
    simp only [hc] at h
    rw [hLHS, hRHS] at h
    have hβc : β * c < 1 * c := mul_lt_mul_of_pos_right hβ hcpos
    rw [one_mul] at hβc
    have hleD : D ≤ |D| := le_abs_self D
    linarith
  · intro hcon
    have hmeas : MeasurableSet
        {x : Unit | ∃ T, ∀ t₀ ≥ T,
          runMax unitWeight (fun s => linearIterate s x) t₀ ≤
              boxProcess unitWeight 1 1 linearIterate t₀ x →
            ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) x =
                boxProcess unitWeight 1 1 linearIterate t₀ x ∧
              ∀ i, |linearIterate (t₀ + n) x i| ≤
                unitWeight i * ((1 + 1) *
                  boxProcess unitWeight 1 1 linearIterate t₀ x)} := by
      by_cases h : ∃ T, ∀ t₀ ≥ T,
          runMax unitWeight (fun s => linearIterate s ()) t₀ ≤
              boxProcess unitWeight 1 1 linearIterate t₀ () →
            ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) () =
                boxProcess unitWeight 1 1 linearIterate t₀ () ∧
              ∀ i, |linearIterate (t₀ + n) () i| ≤
                unitWeight i * ((1 + 1) *
                  boxProcess unitWeight 1 1 linearIterate t₀ ())
      · have heq : {x : Unit | ∃ T, ∀ t₀ ≥ T,
            runMax unitWeight (fun s => linearIterate s x) t₀ ≤
                boxProcess unitWeight 1 1 linearIterate t₀ x →
              ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) x =
                  boxProcess unitWeight 1 1 linearIterate t₀ x ∧
                ∀ i, |linearIterate (t₀ + n) x i| ≤
                  unitWeight i * ((1 + 1) *
                    boxProcess unitWeight 1 1 linearIterate t₀ x)} =
            Set.univ := by
          ext x
          cases x
          simp [h]
        rw [heq]
        exact MeasurableSet.univ
      · have heq : {x : Unit | ∃ T, ∀ t₀ ≥ T,
            runMax unitWeight (fun s => linearIterate s x) t₀ ≤
                boxProcess unitWeight 1 1 linearIterate t₀ x →
              ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) x =
                  boxProcess unitWeight 1 1 linearIterate t₀ x ∧
                ∀ i, |linearIterate (t₀ + n) x i| ≤
                  unitWeight i * ((1 + 1) *
                    boxProcess unitWeight 1 1 linearIterate t₀ x)} =
            ∅ := by
          ext x
          cases x
          simp [h]
        rw [heq]
        exact MeasurableSet.empty
    rw [MeasureTheory.ae_dirac_iff hmeas] at hcon
    obtain ⟨T, hT⟩ := hcon
    have hMge : ∀ t : ℕ, (t : ℝ) + 1 ≤
        runMax unitWeight (fun s => linearIterate s ()) t := by
      intro t
      have h1 := weightedMaxNorm_le_runMax unitWeight
        (fun s => linearIterate s ()) (le_refl t)
      have h2 := div_le_weightedMaxNorm unitWeight
        (linearIterate t ()) ()
      have hnn : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
      have habs : |(t : ℝ) + 1| = (t : ℝ) + 1 :=
        abs_of_nonneg hnn
      have hlin : linearIterate t () () = (t : ℝ) + 1 := rfl
      have hwgt : unitWeight () = 1 := rfl
      rw [hlin, hwgt] at h2
      simp only [div_one] at h2
      rw [habs] at h2
      exact le_trans h2 h1
    have hunbdd : ¬BddAbove (Set.range fun t =>
        runMax unitWeight (fun s => linearIterate s ()) t) := by
      intro hbd
      obtain ⟨B, hB⟩ := hbd
      obtain ⟨n, hn⟩ := exists_nat_gt B
      have hMn := hMge n
      have hle : runMax unitWeight (fun s => linearIterate s ()) n ≤ B :=
        hB (Set.mem_range_self n)
      linarith
    have hG0 : (0 : ℝ) < 1 := by norm_num
    have hfreq := frequently_boxRadius_lt_succ hG0 hG0 hunbdd
    have hevT : ∀ᶠ t in atTop, T ≤ t :=
      Filter.eventually_ge_atTop T
    obtain ⟨t, ht_lt, ht_ge⟩ := (hfreq.and_eventually hevT).exists
    have hle_box := le_boxRadius_of_lt hG0 hG0 ht_lt
    have ht0_ge : T ≤ t + 1 := by omega
    have hstab := hT (t + 1) ht0_ge hle_box
    have hevT1 : ∀ᶠ t1 in atTop, t + 1 ≤ t1 :=
      Filter.eventually_ge_atTop (t + 1)
    obtain ⟨t1, ht1_lt, ht1_ge⟩ :=
      (hfreq.and_eventually hevT1).exists
    have hmono := monotone_boxRadius hG0 hG0 (fun t =>
      runMax unitWeight (fun s => linearIterate s ()) t)
    have hle1 : boxRadius 1 1 (fun t =>
        runMax unitWeight (fun s => linearIterate s ()) t) (t + 1) ≤
        boxRadius 1 1 (fun t =>
          runMax unitWeight (fun s => linearIterate s ()) t) t1 :=
      hmono ht1_ge
    have hle_t0 : t + 1 ≤ t1 + 1 := by omega
    have heq : t + 1 + (t1 + 1 - (t + 1)) = t1 + 1 := by omega
    have hstab_n := (hstab (t1 + 1 - (t + 1))).1
    rw [heq] at hstab_n
    have hlt : boxRadius 1 1 (fun t =>
        runMax unitWeight (fun s => linearIterate s ()) t) (t + 1) <
        boxRadius 1 1 (fun t =>
          runMax unitWeight (fun s => linearIterate s ()) t) (t + 1) :=
      lt_of_le_of_lt hle1 (lt_of_lt_of_eq ht1_lt hstab_n)
    exact lt_irrefl _ hlt

/-- **Centering cannot be dropped.** `F ≡ 0` satisfies (9) with `β = D = 0`; the noise
`w t = 2 (t + 1)` meets the conditional second-moment clause with `A = 0`, `B = 4` but is not
centered, it drives `x t = t + 1` with the harmonic steps, and the conclusion of
`ae_scaledIterate` fails for `G₀ = ε = 1`. -/
theorem scaled_needs_centering :
    IsAsyncIteration (fun _ _ => 0) harmonicStep (fun _ t _ => 2 * ((t : ℝ) + 1))
        (fun _ _ t _ => t) linearIterate ∧
      (∀ y, weightedMaxNorm unitWeight (fun _ => 0) ≤ 0 * weightedMaxNorm unitWeight y + 0) ∧
      (∀ t : ℕ, (Measure.dirac ())⁻[fun _ => ENNReal.ofReal ((2 * ((t : ℝ) + 1)) ^ 2) |
          unitFiltration t] ≤ᵐ[Measure.dirac ()]
        fun ω => ENNReal.ofReal (0 + 4 * runMax (fun _ => 1) (fun s => linearIterate s ω) t ^ 2)) ∧
      (∀ t : ℕ, ¬IsCenteredNoise (unitFiltration t) (Measure.dirac ())
        (fun _ => 2 * ((t : ℝ) + 1))
        fun ω => 0 + 4 * runMax (fun _ => 1) (fun s => linearIterate s ω) t ^ 2) ∧
      ¬∀ᵐ ω ∂(Measure.dirac ()), ∃ T, ∀ t₀ ≥ T,
        runMax unitWeight (fun s => linearIterate s ω) t₀ ≤
            boxProcess unitWeight 1 1 linearIterate t₀ ω →
          ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) ω =
              boxProcess unitWeight 1 1 linearIterate t₀ ω ∧
            ∀ i, |linearIterate (t₀ + n) ω i| ≤
              unitWeight i * ((1 + 1) * boxProcess unitWeight 1 1 linearIterate t₀ ω) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ω i
    simp only [linearIterate, harmonicStep]
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hne : (t : ℝ) + 1 ≠ 0 := ne_of_gt hpos
    push_cast
    field_simp
    ring
  · intro y
    have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => by
      simp [unitWeight]
    have hle : weightedMaxNorm unitWeight (fun _ => (0 : ℝ)) ≤ 0 :=
      weightedMaxNorm_le hv (le_refl 0) (fun i => by
        simp [unitWeight])
    simpa using hle
  · intro t
    have hm : unitFiltration t ≤ (inferInstance : MeasurableSpace Unit) :=
      unitFiltration.le t
    have hconst : (Measure.dirac ())⁻[fun _ : Unit =>
        ENNReal.ofReal ((2 * ((t : ℝ) + 1)) ^ 2) |
        unitFiltration t] =
        fun _ => ENNReal.ofReal ((2 * ((t : ℝ) + 1)) ^ 2) :=
      condLExp_const hm _ _
    rw [hconst]
    apply Filter.Eventually.of_forall
    intro ω
    apply ENNReal.ofReal_le_ofReal
    have hMge : (t : ℝ) + 1 ≤
        runMax (fun _ => 1) (fun s => linearIterate s ω) t := by
      have h1 := weightedMaxNorm_le_runMax (fun _ => 1)
        (fun s => linearIterate s ω) (le_refl t)
      have h2 := div_le_weightedMaxNorm (fun _ => 1)
        (linearIterate t ω) ()
      have hnn0 : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
      have habs0 : |(t : ℝ) + 1| = (t : ℝ) + 1 :=
        abs_of_nonneg hnn0
      have hlin : linearIterate t ω () = (t : ℝ) + 1 := rfl
      simp only [hlin] at h2
      simp only [div_one] at h2
      rw [habs0] at h2
      exact le_trans h2 h1
    have ha0 : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
    have hsq : ((t : ℝ) + 1) ^ 2 ≤
        (runMax (fun _ => 1) (fun s => linearIterate s ω) t) ^ 2 :=
      pow_le_pow_left₀ ha0 hMge 2
    have h4 : (4 : ℝ) * ((t : ℝ) + 1) ^ 2 ≤
        4 * (runMax (fun _ => 1) (fun s => linearIterate s ω) t) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    have heq : (2 * ((t : ℝ) + 1)) ^ 2 = 4 * ((t : ℝ) + 1) ^ 2 := by
      ring
    have heq2 : (0 : ℝ) + 4 *
        (runMax (fun _ => 1) (fun s => linearIterate s ω) t) ^ 2 =
        4 * (runMax (fun _ => 1) (fun s => linearIterate s ω) t) ^ 2 := by
      ring
    rw [heq, heq2]
    exact h4
  · intro t hcon
    obtain ⟨_, hpos_neg⟩ := hcon
    have hm : unitFiltration t ≤ (inferInstance : MeasurableSpace Unit) :=
      unitFiltration.le t
    have hpos_const : (Measure.dirac ())⁻[fun _ : Unit =>
        ENNReal.ofReal (2 * ((t : ℝ) + 1)) | unitFiltration t] =
        fun _ => ENNReal.ofReal (2 * ((t : ℝ) + 1)) :=
      condLExp_const hm _ _
    have hneg_const : (Measure.dirac ())⁻[fun _ : Unit =>
        ENNReal.ofReal (-(2 * ((t : ℝ) + 1))) |
        unitFiltration t] =
        fun _ => ENNReal.ofReal (-(2 * ((t : ℝ) + 1))) :=
      condLExp_const hm _ _
    rw [hpos_const, hneg_const] at hpos_neg
    have hmeas : MeasurableSet {x : Unit |
        ENNReal.ofReal (2 * ((t : ℝ) + 1)) =
          ENNReal.ofReal (-(2 * ((t : ℝ) + 1)))} := by
      by_cases h : ENNReal.ofReal (2 * ((t : ℝ) + 1)) =
          ENNReal.ofReal (-(2 * ((t : ℝ) + 1)))
      · have heq : {x : Unit |
            ENNReal.ofReal (2 * ((t : ℝ) + 1)) =
              ENNReal.ofReal (-(2 * ((t : ℝ) + 1)))} =
            Set.univ := by
          ext x
          cases x
          simp only [Set.mem_ofPred_eq, Set.mem_univ]
          exact iff_of_true h trivial
        rw [heq]
        exact MeasurableSet.univ
      · have heq : {x : Unit |
            ENNReal.ofReal (2 * ((t : ℝ) + 1)) =
              ENNReal.ofReal (-(2 * ((t : ℝ) + 1)))} =
            ∅ := by
          ext x
          cases x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
          exact iff_of_false h not_false
        rw [heq]
        exact MeasurableSet.empty
    have heq := (MeasureTheory.ae_dirac_iff hmeas).mp hpos_neg
    have hpos0 : (0 : ℝ) < 2 * ((t : ℝ) + 1) := by positivity
    have hneg0 : (-(2 * ((t : ℝ) + 1)) : ℝ) ≤ 0 := by linarith
    have hpos_ne : ENNReal.ofReal (2 * ((t : ℝ) + 1)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr hpos0)
    have hneg_eq : ENNReal.ofReal (-(2 * ((t : ℝ) + 1))) = 0 :=
      ENNReal.ofReal_eq_zero.mpr hneg0
    have hne : ENNReal.ofReal (2 * ((t : ℝ) + 1)) ≠
        ENNReal.ofReal (-(2 * ((t : ℝ) + 1))) := by
      rw [hneg_eq]
      exact hpos_ne
    exact hne heq
  · intro hcon
    have hmeas : MeasurableSet
        {x : Unit | ∃ T, ∀ t₀ ≥ T,
          runMax unitWeight (fun s => linearIterate s x) t₀ ≤
              boxProcess unitWeight 1 1 linearIterate t₀ x →
            ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) x =
                boxProcess unitWeight 1 1 linearIterate t₀ x ∧
              ∀ i, |linearIterate (t₀ + n) x i| ≤
                unitWeight i * ((1 + 1) *
                  boxProcess unitWeight 1 1 linearIterate t₀ x)} := by
      by_cases h : ∃ T, ∀ t₀ ≥ T,
          runMax unitWeight (fun s => linearIterate s ()) t₀ ≤
              boxProcess unitWeight 1 1 linearIterate t₀ () →
            ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) () =
                boxProcess unitWeight 1 1 linearIterate t₀ () ∧
              ∀ i, |linearIterate (t₀ + n) () i| ≤
                unitWeight i * ((1 + 1) *
                  boxProcess unitWeight 1 1 linearIterate t₀ ())
      · have heq : {x : Unit | ∃ T, ∀ t₀ ≥ T,
            runMax unitWeight (fun s => linearIterate s x) t₀ ≤
                boxProcess unitWeight 1 1 linearIterate t₀ x →
              ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) x =
                  boxProcess unitWeight 1 1 linearIterate t₀ x ∧
                ∀ i, |linearIterate (t₀ + n) x i| ≤
                  unitWeight i * ((1 + 1) *
                    boxProcess unitWeight 1 1 linearIterate t₀ x)} =
            Set.univ := by
          ext x
          cases x
          simp [h]
        rw [heq]
        exact MeasurableSet.univ
      · have heq : {x : Unit | ∃ T, ∀ t₀ ≥ T,
            runMax unitWeight (fun s => linearIterate s x) t₀ ≤
                boxProcess unitWeight 1 1 linearIterate t₀ x →
              ∀ n, boxProcess unitWeight 1 1 linearIterate (t₀ + n) x =
                  boxProcess unitWeight 1 1 linearIterate t₀ x ∧
                ∀ i, |linearIterate (t₀ + n) x i| ≤
                  unitWeight i * ((1 + 1) *
                    boxProcess unitWeight 1 1 linearIterate t₀ x)} =
            ∅ := by
          ext x
          cases x
          simp [h]
        rw [heq]
        exact MeasurableSet.empty
    rw [MeasureTheory.ae_dirac_iff hmeas] at hcon
    obtain ⟨T, hT⟩ := hcon
    have hMge : ∀ t : ℕ, (t : ℝ) + 1 ≤
        runMax unitWeight (fun s => linearIterate s ()) t := by
      intro t
      have h1 := weightedMaxNorm_le_runMax unitWeight
        (fun s => linearIterate s ()) (le_refl t)
      have h2 := div_le_weightedMaxNorm unitWeight
        (linearIterate t ()) ()
      have hnn : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
      have habs : |(t : ℝ) + 1| = (t : ℝ) + 1 :=
        abs_of_nonneg hnn
      have hlin : linearIterate t () () = (t : ℝ) + 1 := rfl
      have hwgt : unitWeight () = 1 := rfl
      rw [hlin, hwgt] at h2
      simp only [div_one] at h2
      rw [habs] at h2
      exact le_trans h2 h1
    have hunbdd : ¬BddAbove (Set.range fun t =>
        runMax unitWeight (fun s => linearIterate s ()) t) := by
      intro hbd
      obtain ⟨B, hB⟩ := hbd
      obtain ⟨n, hn⟩ := exists_nat_gt B
      have hMn := hMge n
      have hle : runMax unitWeight (fun s => linearIterate s ()) n ≤ B :=
        hB (Set.mem_range_self n)
      linarith
    have hG0 : (0 : ℝ) < 1 := by norm_num
    have hfreq := frequently_boxRadius_lt_succ hG0 hG0 hunbdd
    have hevT : ∀ᶠ t in atTop, T ≤ t :=
      Filter.eventually_ge_atTop T
    obtain ⟨t, ht_lt, ht_ge⟩ := (hfreq.and_eventually hevT).exists
    have hle_box := le_boxRadius_of_lt hG0 hG0 ht_lt
    have ht0_ge : T ≤ t + 1 := by omega
    have hstab := hT (t + 1) ht0_ge hle_box
    have hevT1 : ∀ᶠ t1 in atTop, t + 1 ≤ t1 :=
      Filter.eventually_ge_atTop (t + 1)
    obtain ⟨t1, ht1_lt, ht1_ge⟩ :=
      (hfreq.and_eventually hevT1).exists
    have hmono := monotone_boxRadius hG0 hG0 (fun t =>
      runMax unitWeight (fun s => linearIterate s ()) t)
    have hle1 : boxRadius 1 1 (fun t =>
        runMax unitWeight (fun s => linearIterate s ()) t) (t + 1) ≤
        boxRadius 1 1 (fun t =>
          runMax unitWeight (fun s => linearIterate s ()) t) t1 :=
      hmono ht1_ge
    have hle_t0 : t + 1 ≤ t1 + 1 := by omega
    have heq : t + 1 + (t1 + 1 - (t + 1)) = t1 + 1 := by omega
    have hstab_n := (hstab (t1 + 1 - (t + 1))).1
    rw [heq] at hstab_n
    have hlt : boxRadius 1 1 (fun t =>
        runMax unitWeight (fun s => linearIterate s ()) t) (t + 1) <
        boxRadius 1 1 (fun t =>
          runMax unitWeight (fun s => linearIterate s ()) t) (t + 1) :=
      lt_of_le_of_lt hle1 (lt_of_lt_of_eq ht1_lt hstab_n)
    exact lt_irrefl _ hlt

/-! ### Positive controls -/

/-- The iterate of `F ≡ 0` from `x 0 = 1` with the harmonic steps and no noise. -/
def decayIterate : ℕ → Unit → Unit → ℝ := fun t _ _ => if t = 0 then 1 else 0

/-- A deterministic model meets every hypothesis of `ae_scaledIterate` (`F ≡ 0`, no noise,
`α t = 1 / (t + 1)`, `x 0 = 1`, `C = 2`, `G₀ = ε = 1`), which applies to it. -/
theorem decay_scaledIterate :
    ∀ᵐ ω ∂(Measure.dirac ()), ∃ T, ∀ t₀ ≥ T,
      runMax unitWeight (fun s => decayIterate s ω) t₀ ≤
          boxProcess unitWeight 1 1 decayIterate t₀ ω →
        ∀ n, boxProcess unitWeight 1 1 decayIterate (t₀ + n) ω =
            boxProcess unitWeight 1 1 decayIterate t₀ ω ∧
          ∀ i, |decayIterate (t₀ + n) ω i| ≤
            unitWeight i * ((1 + 1) * boxProcess unitWeight 1 1 decayIterate t₀ ω) := by
  have hx : IsAsyncIteration (fun _ _ => (0 : ℝ)) harmonicStep
      (fun _ _ _ => (0 : ℝ)) (fun _ _ t _ => t) decayIterate := by
    intro t ω i
    cases t with
    | zero =>
      simp only [decayIterate, harmonicStep]
      norm_num
    | succ n =>
      simp [decayIterate, harmonicStep]
  have hτ_le : ∀ i j : Unit, ∀ t : ℕ, ∀ ω : Unit,
      (fun _ _ t _ => t) i j t ω ≤ t := fun _ _ _ _ => le_refl _
  have hx0 : StronglyMeasurable[unitFiltration 0] (decayIterate 0) :=
    stronglyMeasurable_unit _
  have hw_meas : ∀ i : Unit, ∀ t : ℕ,
      StronglyMeasurable[unitFiltration (t + 1)]
        ((fun _ _ _ => (0 : ℝ)) i t) := fun _ _ =>
    stronglyMeasurable_unit _
  have hα_adapted : ∀ i : Unit,
      StronglyAdapted unitFiltration (harmonicStep i) := fun _ _ =>
    stronglyMeasurable_unit _
  have hτ_meas : ∀ i j : Unit, ∀ t : ℕ,
      Measurable[unitFiltration t] ((fun _ _ t _ => t) i j t) :=
    fun _ _ _ => measurable_const
  have hF_meas : Measurable (fun (_ : Unit → ℝ) (_ : Unit) => (0 : ℝ)) :=
    measurable_const
  have hw : ∀ i : Unit, ∀ t : ℕ,
      IsCenteredNoise (unitFiltration t) (Measure.dirac ())
        ((fun _ _ _ => (0 : ℝ)) i t) fun ω =>
        0 + 0 * runMax (fun _ => 1) (fun s => decayIterate s ω) t ^ 2 := by
    intro _ _
    apply sa_t_centered_zero
    intro ω
    simp
  have hα01 : ∀ᵐ ω ∂(Measure.dirac ()),
      ∀ i : Unit, ∀ t : ℕ, harmonicStep i t ω ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun ω _ _ => harmonicStep_mem _ _ _
  have hα_div : ∀ᵐ ω ∂(Measure.dirac ()), ∀ i : Unit,
      Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep i t ω)
        atTop atTop :=
    Filter.Eventually.of_forall fun ω _ => harmonicStep_tendsto _ _
  have hα_sq : ∀ᵐ ω ∂(Measure.dirac ()), ∀ i : Unit, ∀ n : ℕ,
      ∑ t ∈ Finset.range n, harmonicStep i t ω ^ 2 ≤ (2 : ℝ) :=
    Filter.Eventually.of_forall fun ω _ _ => harmonicStep_sq_le _ _ _
  have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => by
    simp [unitWeight]
  have hβ : (0 : ℝ) ≤ 0 := le_refl 0
  have hF : ∀ y : Unit → ℝ,
      weightedMaxNorm unitWeight (fun _ => (0 : ℝ)) ≤
        0 * weightedMaxNorm unitWeight y + 0 := by
    intro y
    have hle : weightedMaxNorm unitWeight (fun _ => (0 : ℝ)) ≤ 0 :=
      weightedMaxNorm_le hv (le_refl 0) (fun i => by
        simp [unitWeight])
    simpa using hle
  have hG₀ : (0 : ℝ) < 1 := by norm_num
  have hε : (0 : ℝ) < 1 := by norm_num
  have hpar : (1 + 1) * (0 * 1 + 0) ≤ (1 : ℝ) := by norm_num
  exact ae_scaledIterate hx hτ_le hx0 hw_meas hα_adapted hτ_meas hF_meas
    hw hα01 hα_div hα_sq hv hβ hF hG₀ hε hpar

/-- A fair coin. -/
noncomputable def coinMeasure : Measure[⊤] (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)

/-- The coin is observed from time `1` on: `ℱ 0` is trivial and `ℱ t` is everything for
`t ≥ 1`. -/
theorem monotone_coinObservation :
    Monotone fun t : ℕ => if t = 0 then (⊥ : MeasurableSpace (Fin 2)) else ⊤ := by
  intro a b hab
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    simp [ha, hb]

/-- The filtration of observing the coin from time `1` on. -/
def coinFiltration : Filtration ℕ (⊤ : MeasurableSpace (Fin 2)) :=
  ⟨fun t => if t = 0 then ⊥ else ⊤, monotone_coinObservation, fun _ => le_top⟩

theorem isProbabilityMeasure_coinMeasure : IsProbabilityMeasure coinMeasure := by
  refine ⟨?_⟩
  simp [coinMeasure, ENNReal.inv_two_add_inv_two]

/-- The sign `±1` of the coin. -/
def coinSign : Fin 2 → ℝ := fun ω => if ω = 0 then 1 else -1

/-- Noise: the coin's sign at time `0`, and nothing afterwards. -/
def coinNoise : Unit → ℕ → Fin 2 → ℝ := fun _ t ω => if t = 0 then coinSign ω else 0

/-- Delays: the component reads the state of the previous step, `τ = t - 1`. -/
def lagOne : Unit → Unit → ℕ → Fin 2 → ℕ := fun _ _ t _ => t - 1

/-- The map `F y = y / 2`: Assumption 6 with `β = 1 / 2`, `D = 0`. -/
noncomputable def halfMap : (Unit → ℝ) → Unit → ℝ := fun y i => y i / 2

/-- The coin model's iterate: `x 0 = 1` and
`x (t + 1) = x t + α t (x (t - 1) / 2 - x t + w t)` with the harmonic steps. -/
noncomputable def coinIterate : ℕ → Fin 2 → Unit → ℝ
  | 0 => fun _ _ => 1
  | t + 1 => fun ω i =>
    coinIterate t ω i +
      harmonicStep i t ω * (coinIterate (t - 1) ω i / 2 - coinIterate t ω i + coinNoise i t ω)

/-- A random model with nonzero centered noise and a delay meets every hypothesis of
`ae_scaledIterate` (`F = halfMap`, `β = 1 / 2`, `D = 0`, `A = 1`, `B = 0`, `C = 2`,
`G₀ = ε = 1`, filtration `coinFiltration`), which applies to it. -/
theorem coin_scaledIterate :
    ∀ᵐ ω ∂coinMeasure, ∃ T, ∀ t₀ ≥ T,
      runMax unitWeight (fun s => coinIterate s ω) t₀ ≤
          boxProcess unitWeight 1 1 coinIterate t₀ ω →
        ∀ n, boxProcess unitWeight 1 1 coinIterate (t₀ + n) ω =
            boxProcess unitWeight 1 1 coinIterate t₀ ω ∧
          ∀ i, |coinIterate (t₀ + n) ω i| ≤
            unitWeight i * ((1 + 1) * boxProcess unitWeight 1 1 coinIterate t₀ ω) := by
  have hprob := isProbabilityMeasure_coinMeasure
  have hx : IsAsyncIteration halfMap harmonicStep coinNoise lagOne
      coinIterate := by
    intro t ω i
    simp [halfMap, delayedState, lagOne, coinIterate]
  have hτ_le : ∀ i j : Unit, ∀ t : ℕ, ∀ ω : Fin 2,
      lagOne i j t ω ≤ t := fun _ _ _ _ => Nat.sub_le _ _
  have hx0 : StronglyMeasurable[coinFiltration 0] (coinIterate 0) := by
    simp only [coinIterate]
    exact stronglyMeasurable_const
  have hw_meas : ∀ i : Unit, ∀ t : ℕ,
      StronglyMeasurable[coinFiltration (t + 1)] (coinNoise i t) := by
    intro i t
    have htop : coinFiltration (t + 1) = ⊤ := by
      simp [coinFiltration]
    rw [htop]
    exact Measurable.stronglyMeasurable measurable_from_top
  have hα_adapted : ∀ i : Unit,
      StronglyAdapted coinFiltration (harmonicStep i) := fun _ _ =>
    stronglyMeasurable_const
  have hτ_meas : ∀ i j : Unit, ∀ t : ℕ,
      Measurable[coinFiltration t] (lagOne i j t) :=
    fun _ _ _ => measurable_const
  have hF_meas : Measurable halfMap :=
    measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i).div_const 2
  have hw : ∀ i : Unit, ∀ t : ℕ,
      IsCenteredNoise (coinFiltration t) coinMeasure (coinNoise i t)
        fun ω =>
        1 + 0 * runMax (fun _ => 1) (fun s => coinIterate s ω) t ^ 2 := by
    intro i t
    by_cases ht : t = 0
    · subst ht
      have hnoise : coinNoise i 0 = coinSign := by
        funext ω
        simp [coinNoise]
      have hbot : coinFiltration 0 = ⊥ := by
        simp [coinFiltration]
      have hB : (fun ω : Fin 2 => (1 : ℝ) + 0 * runMax (fun _ => 1)
          (fun s => coinIterate s ω) 0 ^ 2) = fun _ => (1 : ℝ) := by
        funext ω
        simp
      rw [hnoise, hbot, hB]
      refine ⟨?_, ?_⟩
      · have hsq1 : ∀ ω : Fin 2, (coinSign ω) ^ 2 = (1 : ℝ) := by
          intro ω
          fin_cases ω
          · norm_num [coinSign]
          · have h1ne : (1 : Fin 2) ≠ 0 := by decide
            norm_num [coinSign, h1ne]
        have hX : (fun ω : Fin 2 =>
            ENNReal.ofReal ((coinSign ω) ^ 2)) =
            fun _ => ENNReal.ofReal 1 := by
          funext ω
          rw [hsq1 ω]
        rw [hX]
        have hcond : coinMeasure⁻[fun _ : Fin 2 =>
            ENNReal.ofReal 1 | ⊥] =
            fun _ => ∫⁻ ω, ENNReal.ofReal 1 ∂coinMeasure :=
          @condLExp_bot _ _ _ hprob _
        rw [hcond]
        have hint : ∫⁻ _ : Fin 2,
            ENNReal.ofReal 1 ∂coinMeasure =
            ENNReal.ofReal 1 := by
          rw [lintegral_const, hprob.1, mul_one]
        rw [hint]
      · have hXcond : coinMeasure⁻[fun ω : Fin 2 =>
            ENNReal.ofReal (coinSign ω) | ⊥] =
            fun _ => ∫⁻ ω, ENNReal.ofReal (coinSign ω) ∂coinMeasure :=
          @condLExp_bot _ _ _ hprob _
        have hYcond : coinMeasure⁻[fun ω : Fin 2 =>
            ENNReal.ofReal (-coinSign ω) | ⊥] =
            fun _ => ∫⁻ ω, ENNReal.ofReal (-coinSign ω) ∂coinMeasure :=
          @condLExp_bot _ _ _ hprob _
        rw [hXcond, hYcond]
        have h1ne : (1 : Fin 2) ≠ 0 := by decide
        have hcs0 : coinSign 0 = (1 : ℝ) := by
          simp [coinSign]
        have hcs1 : coinSign 1 = (-1 : ℝ) := by
          simp [coinSign, h1ne]
        have hX0 : ENNReal.ofReal (coinSign 0) = 1 := by
          simp [hcs0]
        have hX1 : ENNReal.ofReal (coinSign 1) = 0 := by
          rw [hcs1]
          exact ENNReal.ofReal_eq_zero.mpr (by norm_num)
        have hY0 : ENNReal.ofReal (-coinSign 0) = 0 := by
          rw [hcs0]
          simp
        have hY1 : ENNReal.ofReal (-coinSign 1) = 1 := by
          rw [hcs1]
          simp
        have hXm : Measurable[⊤] (fun ω : Fin 2 =>
            ENNReal.ofReal (coinSign ω)) := measurable_from_top
        have hYm : Measurable[⊤] (fun ω : Fin 2 =>
            ENNReal.ofReal (-coinSign ω)) := measurable_from_top
        have hXint : ∫⁻ ω, ENNReal.ofReal (coinSign ω) ∂coinMeasure =
            (2⁻¹ : ℝ≥0∞) := by
          simp only [coinMeasure]
          rw [lintegral_smul_measure, lintegral_add_measure,
            lintegral_dirac' 0 hXm, lintegral_dirac' 1 hXm, hX0, hX1]
          simp
        have hYint : ∫⁻ ω, ENNReal.ofReal (-coinSign ω) ∂coinMeasure =
            (2⁻¹ : ℝ≥0∞) := by
          simp only [coinMeasure]
          rw [lintegral_smul_measure, lintegral_add_measure,
            lintegral_dirac' 0 hYm, lintegral_dirac' 1 hYm, hY0, hY1]
          simp
        have heq : (∫⁻ ω, ENNReal.ofReal (coinSign ω) ∂coinMeasure) =
            ∫⁻ ω, ENNReal.ofReal (-coinSign ω) ∂coinMeasure :=
          hXint.trans hYint.symm
        rw [heq]
    · have hX0 : (fun ω : Fin 2 =>
          ENNReal.ofReal ((coinNoise i t ω) ^ 2)) = 0 := by
        funext ω
        have hnoise : coinNoise i t ω = 0 := by
          simp [coinNoise, ht]
        simp [hnoise]
      have hB1 : ∀ ω : Fin 2,
          (1 : ℝ) + 0 * runMax (fun _ => 1)
            (fun s => coinIterate s ω) t ^ 2 = 1 := fun _ => by
        simp
      refine ⟨?_, ?_⟩
      · rw [hX0, condLExp_zero]
        apply Filter.Eventually.of_forall
        intro ω
        have hEq : (1 : ℝ) + 0 * runMax (fun _ => 1)
            (fun s => coinIterate s ω) t ^ 2 = 1 := hB1 ω
        simp only [hEq]
        simp
      · have hpos0 : (fun ω : Fin 2 =>
            ENNReal.ofReal (coinNoise i t ω)) = 0 := by
          funext ω
          have hnoise : coinNoise i t ω = 0 := by
            simp [coinNoise, ht]
          simp [hnoise]
        have hneg0 : (fun ω : Fin 2 =>
            ENNReal.ofReal (-coinNoise i t ω)) = 0 := by
          funext ω
          have hnoise : coinNoise i t ω = 0 := by
            simp [coinNoise, ht]
          simp [hnoise]
        rw [hpos0, hneg0, condLExp_zero]
  have hα01 : ∀ᵐ ω ∂coinMeasure,
      ∀ i : Unit, ∀ t : ℕ, harmonicStep i t ω ∈ Set.Icc (0 : ℝ) 1 :=
    Filter.Eventually.of_forall fun ω _ _ => harmonicStep_mem _ _ _
  have hα_div : ∀ᵐ ω ∂coinMeasure, ∀ i : Unit,
      Tendsto (fun n => ∑ t ∈ Finset.range n, harmonicStep i t ω)
        atTop atTop :=
    Filter.Eventually.of_forall fun ω _ => harmonicStep_tendsto _ _
  have hα_sq : ∀ᵐ ω ∂coinMeasure, ∀ i : Unit, ∀ n : ℕ,
      ∑ t ∈ Finset.range n, harmonicStep i t ω ^ 2 ≤ (2 : ℝ) :=
    Filter.Eventually.of_forall fun ω _ _ => harmonicStep_sq_le _ _ _
  have hv : ∀ i : Unit, 0 < unitWeight i := fun _ => by
    simp [unitWeight]
  have hβ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hF : ∀ y : Unit → ℝ,
      weightedMaxNorm unitWeight (halfMap y) ≤
        1 / 2 * weightedMaxNorm unitWeight y + 0 := by
    intro y
    have hw_nonneg : (0 : ℝ) ≤ weightedMaxNorm unitWeight y :=
      weightedMaxNorm_nonneg hv _
    have hr : (0 : ℝ) ≤ 1 / 2 * weightedMaxNorm unitWeight y + 0 := by
      linarith
    apply weightedMaxNorm_le hv hr
    intro i
    have h1 := abs_le_mul_weightedMaxNorm hv y i
    have habs2 : |(2 : ℝ)| = 2 := by norm_num
    have habs_div : |y i / 2| = |y i| / 2 := by
      rw [abs_div, habs2]
    have hhalf : (halfMap y) i = y i / 2 := rfl
    rw [hhalf, habs_div]
    have hunit : unitWeight i = 1 := rfl
    rw [hunit, one_mul, add_zero]
    rw [hunit, one_mul] at h1
    linarith
  have hG₀ : (0 : ℝ) < 1 := by norm_num
  have hε : (0 : ℝ) < 1 := by norm_num
  have hpar : (1 + 1) * (1 / 2 * 1 + 0) ≤ (1 : ℝ) := by norm_num
  exact @ae_scaledIterate _ _ _ _ hprob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hx hτ_le hx0 hw_meas hα_adapted hτ_meas hF_meas hw hα01 hα_div hα_sq
    hv hβ hF hG₀ hε hpar

/-- The coin model's noise is not almost surely zero. -/
example : ¬coinNoise () 0 =ᵐ[coinMeasure] 0 := by
  intro hcon
  have hcoin : ∀ ω : Fin 2, coinNoise () 0 ω = coinSign ω := fun ω => by
    simp [coinNoise]
  have hfun : coinNoise () 0 = coinSign := funext hcoin
  rw [hfun] at hcon
  have hc : (2⁻¹ : ℝ≥0∞) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hsmul := MeasureTheory.Measure.ae_ennreal_smul_measure_iff
    (μ := Measure.dirac (0 : Fin 2) + Measure.dirac 1)
    (p := fun ω : Fin 2 => coinSign ω = 0) hc
  simp only [coinMeasure] at hcon
  have hadd := (hsmul.mp hcon)
  have hdirac := (MeasureTheory.ae_add_measure_iff.mp hadd).1
  have hmeas : MeasurableSet {x : Fin 2 | coinSign x = 0} := trivial
  have h0 := (MeasureTheory.ae_dirac_iff hmeas).mp hdirac
  simp [coinSign] at h0

/-- The delay is active: at time `1` the component reads `x 0 = 1`, not `x 1 = 3 / 2`. -/
example : delayedState coinIterate lagOne () 1 0 () ≠ coinIterate 1 0 () := by
  have hleft : delayedState coinIterate lagOne () 1 0 () = 1 := by
    simp [delayedState, lagOne, coinIterate]
  have hright : coinIterate 1 0 () = 3 / 2 := by
    simp [coinIterate, harmonicStep, coinNoise, coinSign]
    norm_num
  rw [hleft, hright]
  norm_num

/-! ### The box radius on a concrete running maximum -/

/-- A running maximum with a step without exit at time `1` and a jump at time `2`. -/
noncomputable def jumpSeq : ℕ → ℝ := fun t => if t = 0 then 1 / 2 else if t = 1 then 3 / 2 else 5

example : boxRadius 1 1 jumpSeq 0 = 1 := by
  rw [boxRadius_zero]
  have hj : jumpSeq 0 = (1 / 2 : ℝ) := by
    simp [jumpSeq]
  rw [hj]
  have hle : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [max_eq_right hle]

/-- No exit at time `1`: `M 1 = 3 / 2 ≤ (1 + ε) G(0) = 2`. -/
example : boxRadius 1 1 jumpSeq 1 = 1 := by
  have h0 : boxRadius 1 1 jumpSeq 0 = 1 := by
    rw [boxRadius_zero]
    have hj0 : jumpSeq 0 = (1 / 2 : ℝ) := by
      simp [jumpSeq]
    rw [hj0]
    have hle0 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    rw [max_eq_right hle0]
  have hj1 : jumpSeq 1 = (3 / 2 : ℝ) := by
    simp [jumpSeq]
  have hle : jumpSeq 1 ≤ (1 + 1) * boxRadius 1 1 jumpSeq 0 := by
    rw [hj1, h0]
    norm_num
  have hsucc := boxRadius_succ_of_le hle
  exact hsucc.trans h0

/-- The grid exponent of the jump at time `2`: `2 ^ 2 < 5 ≤ 2 ^ 3`. -/
example : sInf {k : ℕ | jumpSeq 2 ≤ 1 * (1 + 1) ^ k} = 3 := by
  have hj : jumpSeq 2 = (5 : ℝ) := by
    simp [jumpSeq]
  have hmem : 3 ∈ {k : ℕ | jumpSeq 2 ≤ 1 * (1 + 1) ^ k} := by
    simp only [Set.mem_ofPred_eq, hj]
    norm_num
  have hlb : ∀ k ∈ {k : ℕ | jumpSeq 2 ≤ 1 * (1 + 1) ^ k}, 3 ≤ k := by
    intro k hk
    simp only [Set.mem_ofPred_eq, hj] at hk
    by_contra hlt
    have hlt3 : k < 3 := lt_of_not_ge hlt
    interval_cases k <;> norm_num at hk
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) hmem
  · exact le_csInf ⟨3, hmem⟩ hlb

/-- The jump at time `2` goes to the grid value `G₀ (1 + ε) ^ 3`. -/
example : boxRadius 1 1 jumpSeq 2 = 8 := by
  have h1 : boxRadius 1 1 jumpSeq 1 = 1 := by
    have h0 : boxRadius 1 1 jumpSeq 0 = 1 := by
      rw [boxRadius_zero]
      have hj0 : jumpSeq 0 = (1 / 2 : ℝ) := by
        simp [jumpSeq]
      rw [hj0]
      have hle0 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      rw [max_eq_right hle0]
    have hj1 : jumpSeq 1 = (3 / 2 : ℝ) := by
      simp [jumpSeq]
    have hle : jumpSeq 1 ≤ (1 + 1) * boxRadius 1 1 jumpSeq 0 := by
      rw [hj1, h0]
      norm_num
    have hsucc := boxRadius_succ_of_le hle
    exact hsucc.trans h0
  have hj2 : jumpSeq (1 + 1) = (5 : ℝ) := by
    simp [jumpSeq]
  have hcond : ¬jumpSeq (1 + 1) ≤
      (1 + 1) * boxRadius 1 1 jumpSeq 1 := by
    rw [hj2, h1]
    norm_num
  have hsInf : sInf {k : ℕ | jumpSeq 2 ≤ (1 + 1) ^ k} = 3 := by
    have hj2b : jumpSeq 2 = (5 : ℝ) := by
      simp [jumpSeq]
    have hmem : 3 ∈ {k : ℕ | jumpSeq 2 ≤ (1 + 1) ^ k} := by
      simp only [Set.mem_ofPred_eq, hj2b]
      norm_num
    have hlb : ∀ k ∈ {k : ℕ | jumpSeq 2 ≤ (1 + 1) ^ k},
        3 ≤ k := by
      intro k hk
      simp only [Set.mem_ofPred_eq, hj2b] at hk
      by_contra hlt
      have hlt3 : k < 3 := lt_of_not_ge hlt
      interval_cases k <;> norm_num at hk
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) hmem
    · exact le_csInf ⟨3, hmem⟩ hlb
  rw [boxRadius_succ]
  simp [hcond]
  rw [hsInf]
  norm_num

/-- Eq. (13) on the concrete running maximum, from `le_one_add_mul_boxRadius`. -/
example : ∀ t, jumpSeq t ≤ (1 + 1) * boxRadius 1 1 jumpSeq t := by
  exact le_one_add_mul_boxRadius (by norm_num) (by norm_num) _

/-- Eq. (14) at the jump, from `le_boxRadius_of_lt`. -/
example : jumpSeq 2 ≤ boxRadius 1 1 jumpSeq 2 := by
  have h1 : boxRadius 1 1 jumpSeq 1 = 1 := by
    have h0 : boxRadius 1 1 jumpSeq 0 = 1 := by
      rw [boxRadius_zero]
      have hj0 : jumpSeq 0 = (1 / 2 : ℝ) := by
        simp [jumpSeq]
      rw [hj0]
      have hle0 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      rw [max_eq_right hle0]
    have hj1 : jumpSeq 1 = (3 / 2 : ℝ) := by
      simp [jumpSeq]
    have hle : jumpSeq 1 ≤ (1 + 1) * boxRadius 1 1 jumpSeq 0 := by
      rw [hj1, h0]
      norm_num
    have hsucc := boxRadius_succ_of_le hle
    exact hsucc.trans h0
  have hj2 : jumpSeq (1 + 1) = (5 : ℝ) := by
    simp [jumpSeq]
  have hG0 : (0 : ℝ) < 1 := by norm_num
  have hlt : (1 + 1) * boxRadius 1 1 jumpSeq 1 < jumpSeq (1 + 1) := by
    rw [hj2, h1]
    norm_num
  have hg := lt_boxRadius_succ_of_lt hG0 hG0 hlt
  exact le_boxRadius_of_lt hG0 hG0 hg.2

/-- The coin model's iterates are adapted, from `IsAsyncIteration.stronglyAdapted`. -/
example : StronglyAdapted coinFiltration coinIterate := by
  have hx : IsAsyncIteration halfMap harmonicStep coinNoise lagOne
      coinIterate := by
    intro t ω i
    simp [halfMap, delayedState, lagOne, coinIterate]
  have hF : Measurable halfMap :=
    measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i).div_const 2
  have hx0 : StronglyMeasurable[coinFiltration 0] (coinIterate 0) := by
    simp only [coinIterate]
    exact stronglyMeasurable_const
  have hα : ∀ i : Unit,
      StronglyAdapted coinFiltration (harmonicStep i) := fun _ _ =>
    stronglyMeasurable_const
  have hw : ∀ i : Unit, ∀ t : ℕ,
      StronglyMeasurable[coinFiltration (t + 1)] (coinNoise i t) := by
    intro i t
    have htop : coinFiltration (t + 1) = ⊤ := by
      simp [coinFiltration]
    rw [htop]
    exact Measurable.stronglyMeasurable measurable_from_top
  have hτ : ∀ i j : Unit, ∀ t : ℕ,
      Measurable[coinFiltration t] (lagOne i j t) :=
    fun _ _ _ => measurable_const
  have hτ_le : ∀ i j : Unit, ∀ t : ℕ, ∀ ω : Fin 2,
      lagOne i j t ω ≤ t := fun _ _ _ _ => Nat.sub_le _ _
  exact IsAsyncIteration.stronglyAdapted hx hF hx0 hα hw hτ hτ_le

/-- Admissible box parameters for `β = 1 / 2`, `D = 1`, from `exists_boxParams`. -/
example : ∃ G₀ ε : ℝ, 0 < G₀ ∧ 0 < ε ∧ (1 + ε) * (1 / 2 * G₀ + 1) ≤ G₀ := by
  exact exists_boxParams (by norm_num) (by norm_num)

/-! ### The norm identities -/

/-- With one coordinate, weight `2` and value `-6`, the weighted maximum norm is the maximum norm
of the rescaled value `-3`, that is `3`. -/
example : weightedMaxNorm (fun _ : Unit => (2 : ℝ)) (fun _ => -6) = 3 := by
  rw [weightedMaxNorm_eq_norm_div (fun _ => two_pos), pi_norm_const]
  norm_num

/-- With no coordinates, both sides of `weightedMaxNorm_eq_norm_div` are `0`. -/
example (v y : Fin 0 → ℝ) : weightedMaxNorm v y = 0 := by
  rw [weightedMaxNorm_eq_norm_div finZeroElim, Subsingleton.elim (fun i => y i / v i) 0,
    norm_zero]

/-- The unit-weight running maximum of the one-coordinate sequence `y s = s` through time `t` is
`t`, read off the maximum norm of `runMax_one_eq_norm`. -/
example (t : ℕ) : runMax (fun _ => 1) (fun s (_ : Unit) => (s : ℝ)) t = t := by
  rw [runMax_one_eq_norm]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg t)).mpr fun s => ?_) ?_
  · rw [pi_norm_const, Real.norm_natCast]
    exact_mod_cast s.is_le
  · have h := norm_le_pi_norm (fun s : Fin (t + 1) => fun (_ : Unit) => ((s : ℕ) : ℝ)) (Fin.last t)
    rwa [pi_norm_const, Real.norm_natCast, Fin.val_last] at h

/-- With no coordinates, both sides of `runMax_one_eq_norm` are `0`. -/
example (y : ℕ → Fin 0 → ℝ) (t : ℕ) : runMax (fun _ => 1) y t = 0 := by
  rw [runMax_one_eq_norm, Subsingleton.elim (fun s : Fin (t + 1) => y s) 0, norm_zero]

/-! ### The adapted forms -/

/-- **The adapted scaled-iterate lemma needs no measurable map.** On the one-point space every
process is adapted, so `ae_scaledIterate_of_stronglyAdapted` applies to the iterates of every map
`F` with the growth bound (9), measurable or not, here with the harmonic steps, no noise and no
delays. `ae_scaledIterate` would also ask for `Measurable F`. -/
theorem anyMap_scaledIterate (F : (Unit → ℝ) → Unit → ℝ) (x : ℕ → Unit → Unit → ℝ)
    {β D G₀ ε : ℝ} (hx : IsAsyncIteration F harmonicStep (fun _ _ _ => 0) (fun _ _ t _ => t) x)
    (hβ : 0 ≤ β)
    (hF : ∀ y, weightedMaxNorm unitWeight (F y) ≤ β * weightedMaxNorm unitWeight y + D)
    (hG₀ : 0 < G₀) (hε : 0 < ε) (hpar : (1 + ε) * (β * G₀ + D) ≤ G₀) :
    ∀ᵐ ω ∂(Measure.dirac ()), ∃ T, ∀ t₀ ≥ T,
      runMax unitWeight (fun s => x s ω) t₀ ≤ boxProcess unitWeight G₀ ε x t₀ ω →
        ∀ n, boxProcess unitWeight G₀ ε x (t₀ + n) ω = boxProcess unitWeight G₀ ε x t₀ ω ∧
          ∀ i, |x (t₀ + n) ω i| ≤
            unitWeight i * ((1 + ε) * boxProcess unitWeight G₀ ε x t₀ ω) :=
  ae_scaledIterate_of_stronglyAdapted (ℱ := unitFiltration) (A := 0) (B := 0) (C := 2) hx
    (fun _ _ _ _ => le_rfl) (fun _ => stronglyMeasurable_unit _)
    (fun _ _ => stronglyMeasurable_unit _) (fun _ _ => stronglyMeasurable_unit _)
    (fun _ _ => sa_t_centered_zero fun _ => by simp)
    (Filter.Eventually.of_forall fun _ _ _ => harmonicStep_mem _ _ _)
    (Filter.Eventually.of_forall fun _ _ => harmonicStep_tendsto _ _)
    (Filter.Eventually.of_forall fun _ _ _ => harmonicStep_sq_le _ _ _)
    (fun _ => by simp [unitWeight]) hβ hF hG₀ hε hpar

/-- **The adapted uniform tail bound needs no update rule.** On the one-point space
`ae_uniform_tail_scaledNoise_of_stronglyAdapted` applies to every process `x`, which follows no
update rule, here with the harmonic steps, no noise and `G₀ = ε = 1`. -/
example (x : ℕ → Unit → Unit → ℝ) :
    ∀ᵐ ω ∂(Measure.dirac ()), ∀ δ > 0, ∃ T, ∀ i, ∀ t₀ ≥ T, ∀ n,
      |restart (harmonicStep i) (scaledNoise unitWeight (boxProcess unitWeight 1 1 x)
        (fun _ _ _ => (0 : ℝ)) i) t₀ n ω| ≤ δ :=
  ae_uniform_tail_scaledNoise_of_stronglyAdapted (ℱ := unitFiltration) (A := 0) (B := 0)
    (C := 2) (fun _ => stronglyMeasurable_unit _) (fun _ _ => stronglyMeasurable_unit _)
    (fun _ _ => stronglyMeasurable_unit _) (fun _ _ => sa_t_centered_zero fun _ => by simp)
    (Filter.Eventually.of_forall fun _ _ _ => harmonicStep_mem _ _ _)
    (Filter.Eventually.of_forall fun _ _ => harmonicStep_tendsto _ _)
    (Filter.Eventually.of_forall fun _ _ _ => harmonicStep_sq_le _ _ _)
    (fun _ => by simp [unitWeight]) one_pos one_pos

#print axioms IsAsyncIteration.stronglyAdapted
#print axioms abs_apply_le_of_growth
#print axioms exists_boxParams
#print axioms monotone_boxRadius
#print axioms le_one_add_mul_boxRadius
#print axioms le_boxRadius_of_lt
#print axioms frequently_boxRadius_lt_succ
#print axioms box_invariant
#print axioms isCenteredNoise_scaledNoise
#print axioms ae_uniform_tail_scaledNoise
#print axioms ae_scaledIterate
#print axioms weightedMaxNorm_eq_norm_div
#print axioms runMax_one_eq_norm
#print axioms ae_uniform_tail_scaledNoise_of_stronglyAdapted
#print axioms ae_scaledIterate_of_stronglyAdapted
#print axioms anyMap_scaledIterate
#print axioms box_invariant_needs_param
#print axioms box_invariant_needs_step_le_one
#print axioms scaled_needs_growth
#print axioms scaled_needs_centering
#print axioms decay_scaledIterate
#print axioms coin_scaledIterate

end Cslib.MachineLearning.ScaledIterateTests
