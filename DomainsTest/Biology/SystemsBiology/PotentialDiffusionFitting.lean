/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.PotentialDiffusionFitting
import Mathlib.Tactic.NormNum

/-!
# Tests for the potentials fitted by a Wasserstein loss

The data of a simulation carry no condition: any data, here zero paths and unit masses at the
origin, form a `DiffusionSimulation`. `fittedPotentials` is `fittingLossMinimizers` at the
empirical laws of the snapshots and the simulated laws, and every minimizer lies in the class.

The other tests compare the two constant potentials `0` and `1` on `ℝ¹`, with one cell, at the
origin, in each snapshot. With no observation interval the loss is `τ Ψ(0) / σ²`, so the
potential `0` is the only minimizer for `τ = σ = 1`, the potential `1` is the only one for
`τ = -1`, and both minimize the loss for `σ = 0`, where `Ψ(0) / σ²` is read as `0`; the last two
lie outside the conditions `0 ≤ τ` and `0 < σ²` of `fittedPotentials`. With one interval, `τ = 0`,
the observed law the unit mass at the origin and the law predicted for `Ψ` the unit mass at the
point `Ψ(0)` of `ℝ¹`, the loss is the squared Wasserstein distance `Ψ(0)²`, so the potential `0`
is the only minimizer.
-/

namespace DomainsTest.Biology.SystemsBiology.PotentialDiffusionFitting

open MeasureTheory ProbabilityTheory WantedExt.Biology.PotentialDiffusionFittingWanted
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open scoped NNReal

-- Any data form a simulation: here every path, noise and trajectory is zero and every predicted
-- law is the unit mass at the origin.
noncomputable example : DiffusionSimulation 1 1 Unit :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0,
    fun _ => ⟨Measure.dirac 0, inferInstance⟩⟩

-- `fittedPotentials` is `fittingLossMinimizers` at the empirical laws of the snapshots and the
-- laws the simulations predict.
example (k n : ℕ) (hn : 0 < n) (Ω ΩObs : Type*) [MeasurableSpace Ω] [MeasurableSpace ΩObs]
    (P : Measure Ω) [IsProbabilityMeasure P] (PObs : Measure ΩObs) [IsProbabilityMeasure PObs]
    (σ τ : ℝ) (hσ : 0 < σ ^ 2) (hτ : 0 ≤ τ) (time : Fin (n + 1) → ℝ≥0)
    (htime : StrictMono time) (htimeZero : time 0 = 0) (steps : Fin n → ℕ)
    (hsteps : ∀ i, 0 < steps i) (count : Fin (n + 1) → ℕ) (hcount : ∀ i, 0 < count i)
    (ρ : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (samples : Fin (n + 1) → ℕ → ΩObs → CellState k) (ωObs : ΩObs)
    (hsamples : ∀ i j, j < count i → HasLaw (samples i j) (ρ i : Measure (CellState k)) PObs)
    (K : Set (CellState k → ℝ)) (model : (CellState k → ℝ) → DiffusionSimulation k n Ω)
    (hmodel : ∀ Ψ ∈ K, ModelsPotential k n Ω P Ψ σ time steps
      (fun i => snapshotLaw k (count i) (fun j => samples i j ωObs) (hcount i)) (model Ψ)) :
    (fittedPotentials k n hn Ω ΩObs P PObs σ τ hσ hτ time htime htimeZero steps hsteps count
      hcount ρ samples ωObs hsamples K model hmodel).1 =
      fittingLossMinimizers k n σ τ count (fun i j => samples i j ωObs)
        (fun i => snapshotLaw k (count i) (fun j => samples i j ωObs) (hcount i))
        (fun Ψ i => (model Ψ).predicted i) K :=
  rfl

-- Every minimizer lies in the class.
example (k n : ℕ) (σ τ : ℝ) (count : Fin (n + 1) → ℕ) (cells : Fin (n + 1) → ℕ → CellState k)
    (observed : Fin (n + 1) → ProbabilityMeasure (CellState k))
    (predicted : (CellState k → ℝ) → Fin n → ProbabilityMeasure (CellState k))
    (K : Set (CellState k → ℝ)) :
    fittingLossMinimizers k n σ τ count cells observed predicted K ⊆ K :=
  fun _ h => h.1

/-- With no observation interval and one cell, at the origin, the loss of `Ψ` is
`τ Ψ(0) / σ²`. -/
private lemma fittingLoss_noInterval (σ τ : ℝ)
    (observed : Fin 1 → ProbabilityMeasure (CellState 1))
    (predicted : (CellState 1 → ℝ) → Fin 0 → ProbabilityMeasure (CellState 1))
    (Ψ : CellState 1 → ℝ) :
    fittingLoss 1 0 σ τ (fun _ => 1) (fun _ _ => 0) observed predicted Ψ =
      ((τ * (Ψ 0 / σ ^ 2) : ℝ) : EReal) := by
  simp [fittingLoss]

-- For `τ = σ = 1` the potential `0` is the only minimizer.
example (observed : Fin 1 → ProbabilityMeasure (CellState 1))
    (predicted : (CellState 1 → ℝ) → Fin 0 → ProbabilityMeasure (CellState 1)) :
    (fun _ => (0 : ℝ)) ∈ fittingLossMinimizers 1 0 1 1 (fun _ => 1) (fun _ _ => 0) observed
      predicted {fun _ => 0, fun _ => 1} ∧
    (fun _ => (1 : ℝ)) ∉ fittingLossMinimizers 1 0 1 1 (fun _ => 1) (fun _ _ => 0) observed
      predicted {fun _ => 0, fun _ => 1} := by
  simp [fittingLossMinimizers, isMinOn_iff, fittingLoss_noInterval]

-- For `τ = -1`, outside `0 ≤ τ`, the potential `1` is the only minimizer.
example (observed : Fin 1 → ProbabilityMeasure (CellState 1))
    (predicted : (CellState 1 → ℝ) → Fin 0 → ProbabilityMeasure (CellState 1)) :
    (fun _ => (1 : ℝ)) ∈ fittingLossMinimizers 1 0 1 (-1) (fun _ => 1) (fun _ _ => 0) observed
      predicted {fun _ => 0, fun _ => 1} ∧
    (fun _ => (0 : ℝ)) ∉ fittingLossMinimizers 1 0 1 (-1) (fun _ => 1) (fun _ _ => 0) observed
      predicted {fun _ => 0, fun _ => 1} := by
  simp [fittingLossMinimizers, isMinOn_iff, fittingLoss_noInterval]

-- For `σ = 0`, outside `0 < σ²`, both potentials minimize the loss, which is `0`.
example (observed : Fin 1 → ProbabilityMeasure (CellState 1))
    (predicted : (CellState 1 → ℝ) → Fin 0 → ProbabilityMeasure (CellState 1)) :
    fittingLossMinimizers 1 0 0 1 (fun _ => 1) (fun _ _ => 0) observed predicted
      {fun _ => 0, fun _ => 1} = {fun _ => 0, fun _ => 1} := by
  ext Ψ
  simp [fittingLossMinimizers, isMinOn_iff, fittingLoss_noInterval]

/-- With one observation interval, `τ = 0`, the observed law the unit mass at the origin and the
law predicted for `Ψ` the unit mass at the point `Ψ(0)` of `ℝ¹`, the loss of the constant
potential `c` is the squared Wasserstein distance `c²` between the two unit masses. -/
private lemma fittingLoss_dirac (c : ℝ) :
    fittingLoss 1 1 1 0 (fun _ => 1) (fun _ _ => 0)
      (fun _ => ⟨Measure.dirac 0, inferInstance⟩)
      (fun Ψ _ => ⟨Measure.dirac (EuclideanSpace.single 0 (Ψ 0)), inferInstance⟩)
      (fun _ => c) = ((c ^ 2 : ℝ) : EReal) := by
  simp [fittingLoss, wasserstein_dirac two_pos]
  rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_pow, ← EReal.coe_pow, coe_nnNorm,
    Real.norm_eq_abs, sq_abs]

-- The potential `0`, whose predicted law is the observed one, is the only minimizer.
example :
    (fun _ => (0 : ℝ)) ∈ fittingLossMinimizers 1 1 1 0 (fun _ => 1) (fun _ _ => 0)
      (fun _ => ⟨Measure.dirac 0, inferInstance⟩)
      (fun Ψ _ => ⟨Measure.dirac (EuclideanSpace.single 0 (Ψ 0)), inferInstance⟩)
      {fun _ => 0, fun _ => 1} ∧
    (fun _ => (1 : ℝ)) ∉ fittingLossMinimizers 1 1 1 0 (fun _ => 1) (fun _ _ => 0)
      (fun _ => ⟨Measure.dirac 0, inferInstance⟩)
      (fun Ψ _ => ⟨Measure.dirac (EuclideanSpace.single 0 (Ψ 0)), inferInstance⟩)
      {fun _ => 0, fun _ => 1} := by
  simp [fittingLossMinimizers, isMinOn_iff, fittingLoss_dirac]

end DomainsTest.Biology.SystemsBiology.PotentialDiffusionFitting
