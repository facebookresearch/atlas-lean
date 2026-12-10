/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Hamilton–Jacobi criterion for synchronization noise filtering -/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiNoiseFilteringWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Finite-dimensional real error or input space, with its Euclidean norm. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A matrix column regarded as a Euclidean vector. -/
noncomputable def column {d k : ℕ} (M : Matrix (Fin d) (Fin k) ℝ) (j : Fin k) :
    State d := WithLp.toLp 2 (fun i => M i j)

/-- The quadratic error penalty `eᵀ R e`. -/
noncomputable def errorPenalty {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (e : State d) : ℝ := ∑ i, ∑ j, e i * R i j * e j

/-- Expected time-integrated nonnegative cost on `[0, T]`, allowing infinite expectations (negative
values of the cost count as `0`). -/
noncomputable def meanEnergy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (cost : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ t in Set.Ioc (0 : ℝ) T, ENNReal.ofReal (cost t.toNNReal ω)) ∂P

/-- The Itô generator `DV(e)b + tr(σᵀ D²V(e) σ)/2`.
The column sum is the trace in the standard orthonormal coordinates. -/
noncomputable def generator {d k : ℕ} (V : State d → ℝ) (e b : State d)
    (σ : Matrix (Fin d) (Fin k) ℝ) : ℝ :=
  fderiv ℝ V e b + (1 / 2 : ℝ) *
    ∑ j, fderiv ℝ (fderiv ℝ V) e (column σ j) (column σ j)

/-- A twice continuously differentiable, nonnegative storage function vanishing at zero. -/
def IsStorage {d : ℕ} (V : State d → ℝ) : Prop :=
  ContDiff ℝ 2 V ∧ (∀ e, 0 ≤ V e) ∧ V 0 = 0

/-- The Hamilton–Jacobi inequality for a weight `R`, drift `b`, input matrix `H`, diffusion `σ` and
level `ρ`: for every time `t ≥ 0` and every error `e`, `eᵀ R e + DV(e) b(t, e) + tr(σ(t, e)ᵀ
D²V(e) σ(t, e))/2 + ∇V(e)ᵀ H(t, e) H(t, e)ᵀ ∇V(e)/(4ρ²) ≤ 0`, the last term read as `0` when `ρ
= 0`. The squared directional derivatives sum to `∇Vᵀ H Hᵀ ∇V`; both derivatives are computed
from `V` itself. -/
def HamiltonJacobi {d q k : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → State d → State d)
    (H : ℝ≥0 → State d → Matrix (Fin d) (Fin q) ℝ)
    (σ : ℝ≥0 → State d → Matrix (Fin d) (Fin k) ℝ)
    (ρ : ℝ) (V : State d → ℝ) : Prop :=
  ∀ t e, errorPenalty R e + generator V e (b t e) (σ t e) +
    (∑ j, (fderiv ℝ V e (column (H t e) j)) ^ 2) / (4 * ρ ^ 2) ≤ 0

/-- An adapted, almost surely continuous solution `e`, with adapted input `v`, of the assumed
stacked SDE `de = (b + H v) dt + σ dw`, written with the scalar Itô integrals `∫ σᵢⱼ dwⱼ`. It
also asks for joint measurability, finite input and error second moments on finite time
intervals, integrable drift, and Itô-approximable diffusion integrands. This predicate does not
derive the stacked diffusion from per-cell equations. -/
def IsErrorSolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q k : ℕ}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (w : Fin k → ℝ≥0 → Ω → ℝ)
    (b : ℝ≥0 → State d → State d)
    (H : ℝ≥0 → State d → Matrix (Fin d) (Fin q) ℝ)
    (σ : ℝ≥0 → State d → Matrix (Fin d) (Fin k) ℝ)
    (e : ℝ≥0 → Ω → State d) (v : ℝ≥0 → Ω → State q) : Prop :=
  Measurable (Function.uncurry e) ∧ Measurable (Function.uncurry v) ∧
  StronglyAdapted F e ∧ StronglyAdapted F v ∧
  (∀ᵐ ω ∂P, Continuous (fun t => e t ω)) ∧
  (∀ T : ℝ≥0,
    Integrable (fun p : ℝ × Ω => ‖v p.1.toNNReal p.2‖ ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P) ∧
    Integrable (fun p : ℝ × Ω => ‖e p.1.toNNReal p.2‖ ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P) ∧
    Integrable (fun p : ℝ × Ω =>
      b p.1.toNNReal (e p.1.toNNReal p.2) +
        WithLp.toLp 2 ((H p.1.toNNReal (e p.1.toNNReal p.2)).mulVec
          (fun j => v p.1.toNNReal p.2 j)))
      ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod P)) ∧
  (∀ T i j, IsItoApproximable P F (fun t ω => σ t (e t ω) i j) T) ∧
  (∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ i,
    e T ω i = e 0 ω i +
      (∫ t in Set.Ioc (0 : ℝ) T,
        b t.toNNReal (e t.toNNReal ω) i +
          ∑ j, H t.toNNReal (e t.toNNReal ω) i j * v t.toNNReal ω j) +
      ∑ j, itoIntegral P F (w j) (fun t ω => σ t (e t ω) i j) T ω)

/-- The finite-horizon noise-filtering property with weight `R`, level `ρ` and storage `V` for every
pair `(e, v)` in a fixed admissible class `A`: for every horizon `T ≥ 0`, `E ∫₀ᵀ (eᵀ R e)⁺ dt ≤
E V(e(0))⁺ + ρ² E ∫₀ᵀ ‖v‖² dt`, with expectations in `[0, ∞]`. The initial-storage term permits
arbitrary initial synchronization error. -/
def NoiseFiltering {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (P : Measure Ω)
    (A : (ℝ≥0 → Ω → State d) → (ℝ≥0 → Ω → State q) → Prop)
    (R : Matrix (Fin d) (Fin d) ℝ) (ρ : ℝ) (V : State d → ℝ) : Prop :=
  ∀ e v, A e v → ∀ T : ℝ≥0,
    meanEnergy P (fun t ω => errorPenalty R (e t ω)) T ≤
      (∫⁻ ω, ENNReal.ofReal (V (e 0 ω)) ∂P) +
        ENNReal.ofReal (ρ ^ 2) * meanEnergy P (fun t ω => ‖v t ω‖ ^ 2) T

/-- Positive levels `ρ` certified by a storage function: a `C²` function `V ≥ 0` with `V(0) = 0`
that satisfies the Hamilton–Jacobi inequality with weight `R`, drift `b`, input matrix `H`,
diffusion `σ` and level `ρ`. -/
def certifiedLevels {d q k : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ≥0 → State d → State d)
    (H : ℝ≥0 → State d → Matrix (Fin d) (Fin q) ℝ)
    (σ : ℝ≥0 → State d → Matrix (Fin d) (Fin k) ℝ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ∃ V, IsStorage V ∧ HamiltonJacobi R b H σ ρ V}

/-- Positive filtering levels for zero initial error on an admissible class `A`: the levels `ρ > 0`
such that every pair `(e, v)` in `A` with `e(0) = 0` almost surely satisfies, for every horizon
`T ≥ 0`, `E ∫₀ᵀ (eᵀ R e)⁺ dt ≤ ρ² E ∫₀ᵀ ‖v‖² dt`, with expectations in `[0, ∞]`. Their infimum
is the optimal zero-initial-error mean-energy filtering level. -/
def filteringLevels {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ} (P : Measure Ω)
    (A : (ℝ≥0 → Ω → State d) → (ℝ≥0 → Ω → State q) → Prop)
    (R : Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ∀ e v, A e v → (∀ᵐ ω ∂P, e 0 ω = 0) → ∀ T : ℝ≥0,
    meanEnergy P (fun t ω => errorPenalty R (e t ω)) T ≤
      ENNReal.ofReal (ρ ^ 2) * meanEnergy P (fun t ω => ‖v t ω‖ ^ 2) T}

/-- **Hamilton–Jacobi sufficient condition for oscillator synchronization noise filtering.**
For symmetric positive semidefinite `R`, every positive HJI level with nonnegative `C²`
storage `V`, `V(0) = 0`, bounds the expected error energy by the expected initial storage
plus `ρ²` times the extrinsic-input energy, for every admissible input and finite horizon.
Zero initial error removes the storage term. Positive definite `R` and zero input give
the integrated mean-square synchronization bound `E ∫₀ᵀ (eᵀ R e)⁺ dt ≤ E V(e(0))⁺` for every
horizon `T ≥ 0`, without asserting asymptotic convergence.
If certified levels exist, their infimum bounds the optimal zero-initial-error filtering level
from above; both sets are bounded below by zero because they contain only positive levels.

The admissible class is fixed before choosing a certificate. Its members solve the stacked SDE
`de = (b + H v) dt + σ dw` with the measurability, adaptedness, continuity and integrability
conditions of `IsErrorSolution`. The Wiener coordinates are independent standard Brownian motions,
adapted to the filtration, whose joint increments are independent of the common past filtration.
Nonnegative extended expectations allow unbounded storage.

For `N` cells of dimension `m` with `p` extrinsic inputs per cell, specialize `d = N*m`,
`q = N*p`, `k = N`, identifying
coordinates with cell/component pairs. Take `b = ℱ + (C ⊗ I_m)𝒢`,
`H = diag(h_i - h_s)`, and `σ = ℱ_W + (C ⊗ I_m)𝒢_W` as in the assumed stacked model.
This diffusion is an assumption and is not inferred from the per-cell Wiener equations.

The source's claims beyond the statement above. Chen and Hsu, Proposition 1: "If there exists a
positive function V(e) > 0 with V(0) > 0 solving the following HJI,
`eᵀ R e + (∂V(e)/∂e)ᵀ (F(x, s) + (C ⊗ I_m) G(x, s)) + (1/(4ρ²)) (∂V(e)/∂e)ᵀ H Hᵀ (∂V(e)/∂e) +
(1/2) (F_W(x, s) + (C ⊗ I_m) G_W(x, s)) (∂²V(e)/∂e²) (F_W(x, s) + (C ⊗ I_m) G_W(x, s)) < 0` (16)
then the stochastic intrinsic noise can be tolerated (i.e. the synchronization of coupled
synthetic genetic networks cannot destroyed by intrinsic noise) and the influence of extrinsic
environmental molecular noise v(t) on the synchronization of the nonlinear stochastic coupled
synthetic oscillation systems in (8) is less than or equal to a prescribed filtering level ρ,
i.e., the inequality in (14) holds." On the level: "the noise-filtering ability ρ0 on v(t) for
the synchronized synthetic oscillators can be evaluated by solving the constrained optimization
in (17)", where (17) is "`ρ0 = min ρ` subject to HJI in (16) with V(e) > 0".

Source: B.-S. Chen and C.-Y. Hsu, "Robust synchronization control scheme of a population of
nonlinear stochastic synthetic genetic oscillators under intrinsic and extrinsic molecular
noise via quorum sensing", BMC Systems Biology 6, 136 (2012), Proposition 1 with
Eqs. (14), (15) and (17), https://doi.org/10.1186/1752-0509-6-136. -/
theorem_wanted hamiltonJacobi_noiseFiltering {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (d q k : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (w : Fin k → ℝ≥0 → Ω → ℝ)
    (hw : ∀ j, IsBrownianReal (w j) P)
    (hwadapted : ∀ j, Adapted F (w j))
    (hwindependent : iIndepFun (fun j ω => fun t => w j t ω) P)
    (hwincrements : ∀ s t, s ≤ t →
      Indep (F s) (MeasurableSpace.comap
        (fun ω => fun j => w j t ω - w j s ω) inferInstance) P)
    (b : ℝ≥0 → State d → State d)
    (H : ℝ≥0 → State d → Matrix (Fin d) (Fin q) ℝ)
    (σ : ℝ≥0 → State d → Matrix (Fin d) (Fin k) ℝ)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosSemidef)
    (A : (ℝ≥0 → Ω → State d) → (ℝ≥0 → Ω → State q) → Prop)
    (hmodel : ∀ e v, A e v → IsErrorSolution P F w b H σ e v) :
    (∀ ρ V, 0 < ρ → IsStorage V → HamiltonJacobi R b H σ ρ V →
      NoiseFiltering P A R ρ V ∧
      (∀ e v, A e v → (∀ᵐ ω ∂P, e 0 ω = 0) → ∀ T : ℝ≥0,
        meanEnergy P (fun t ω => errorPenalty R (e t ω)) T ≤
          ENNReal.ofReal (ρ ^ 2) * meanEnergy P (fun t ω => ‖v t ω‖ ^ 2) T) ∧
      (R.PosDef → ∀ e, A e (fun _ _ => 0) → ∀ T : ℝ≥0,
        meanEnergy P (fun t ω => errorPenalty R (e t ω)) T ≤
          ∫⁻ ω, ENNReal.ofReal (V (e 0 ω)) ∂P)) ∧
    ((certifiedLevels R b H σ).Nonempty →
      sInf (filteringLevels P A R) ≤ sInf (certifiedLevels R b H σ))

end WantedExt.Biology.HamiltonJacobiNoiseFilteringWanted
