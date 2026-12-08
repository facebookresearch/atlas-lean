/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace WantedExt.Biology.CoupledLimitCycleSynchronizationWanted

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-- Local states carry the Euclidean norm. -/
abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Network states carry the Euclidean norm on all oscillator coordinates. -/
abbrev NetworkState (N n : ℕ) := EuclideanSpace ℝ (Fin N × Fin n)

/-- The symmetric part of a real square matrix. -/
noncomputable def symmetricPart {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • (M + M.transpose)

/-- The largest eigenvalue of the symmetric part, in a nonzero dimension.
Mathlib orders `eigenvalues₀` in decreasing order. -/
noncomputable def largestSymmetricEigenvalue {m : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ((Matrix.isHermitian_add_transpose_self M).smul
    (by simp : IsSelfAdjoint (1 / 2 : ℝ))).eigenvalues₀ ⟨0, by simpa using hm⟩

/-- The Jacobian `Df(u(t))` in the standard Euclidean coordinates. -/
noncomputable def orbitJacobian {n : ℕ} (f : State n → State n) (u : ℝ → State n)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (fderiv ℝ f (u t) (EuclideanSpace.single j 1)) i

/-- The transverse columns of the frame `O = (v, Z)`. -/
def transverseFrame {n : ℕ}
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  fun i j => O t i j.succ

/-- The transverse linearization `A = Zᵀ Df(u) Z - Zᵀ Z'`. -/
noncomputable def transverseLinearization {n : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (transverseFrame O t).transpose * orbitJacobian f u t * transverseFrame O t -
    (transverseFrame O t).transpose * deriv (transverseFrame O) t

/-- Medvedev's symmetric block matrix
`L₁ˢ = [[c/2, vᵀ (Df)ˢ Z], [Zᵀ (Df)ˢ v, Aˢ − (c/2) I]]` in the frame `O = (v, Z)`, where
`c = vᵀ Df(u) v`, `(Df)ˢ` is the symmetric part of `Df(u(t))` and `A` is the transverse
linearization (Medvedev (2.27)). -/
noncomputable def partialStabilityMatrix {n : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let J := orbitJacobian f u t
  let c := (O t).transpose * J * O t
  let B := (O t).transpose * symmetricPart J * O t
  let A := symmetricPart (transverseLinearization f u O t)
  fun i j => Fin.cases
    (Fin.cases (c 0 0 / 2) (fun b => B 0 b.succ) j)
    (fun a => Fin.cases (B a.succ 0)
      (fun b => A a b - if a = b then c 0 0 / 2 else 0) j) i

/-- `Gᵢⱼ = ⟨L₁ˢ Oᵀ pᵢ, Oᵀ pⱼ⟩`, where the columns of `P` are the kernel basis. -/
noncomputable def kernelStabilityMatrix {n l : ℕ}
    (f : State (n + 1) → State (n + 1)) (u : ℝ → State (n + 1))
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (P : Matrix (Fin (n + 1)) (Fin l) ℝ) (t : ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  let Q := (O t).transpose * P
  let H := partialStabilityMatrix f u O t * Q
  fun i j => (fun k => H k i) ⬝ᵥ (fun k => Q k j)

/-- The first-difference matrix: `(S x)ᵢ = xᵢ₊₁ - xᵢ`. -/
def firstDifference (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) ℝ :=
  fun i j => if j = i.succ then 1 else if j = i.castSucc then -1 else 0

/-- The separably coupled field: oscillator `i` receives `g ∑ⱼ Dᵢⱼ L xⱼ`. -/
noncomputable def coupledField {N n : ℕ} (f : State n → State n)
    (D : Matrix (Fin N) (Fin N) ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (g : ℝ)
    (x : NetworkState N n) : NetworkState N n :=
  WithLp.toLp 2 fun p =>
    f (WithLp.toLp 2 (fun a => x (p.1, a))) p.2 +
      g * ∑ j, D p.1 j * ∑ b, L p.2 b * x (j, b)

/-- The synchronous orbit `1_N ⊗ u(t)`. -/
def synchronousOrbit {N n : ℕ} (u : ℝ → State n) (t : ℝ) : NetworkState N n :=
  WithLp.toLp 2 fun p => u t p.2

/-- Exponential orbital stability of a nonstationary, 1-periodic solution.
Nearby points have forward solutions. Every finite solution segment from such a point
satisfies a uniform exponential bound on its distance to the orbit, allowing common phase. -/
def ExponentiallyStableCycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (U : ℝ → E) : Prop :=
  Function.Periodic U 1 ∧ IsIntegralCurve U (fun _ => F) ∧ (∀ t, deriv U t ≠ 0) ∧
    ∃ δ > 0, ∃ C > 0, ∃ rate > 0, ∀ x₀ : E,
      Metric.infDist x₀ (Set.range U) < δ →
        (∃ γ : ℝ → E, γ 0 = x₀ ∧ IsIntegralCurveOn γ (fun _ => F) (Set.Ici 0)) ∧
        ∀ T ≥ 0, ∀ γ : ℝ → E, γ 0 = x₀ →
          IsIntegralCurveOn γ (fun _ => F) (Set.Icc 0 T) →
          ∀ t ∈ Set.Icc 0 T, Metric.infDist (γ t) (Set.range U) ≤
            C * Real.exp (-rate * t) * Metric.infDist x₀ (Set.range U)

/-- **Synchronization of coupled limit cycles** (Medvedev, Theorem 2.10).
A `C²` field with a nonstationary 1-periodic orbit and a periodic orthonormal frame has
an exponentially stable synchronous cycle for every sufficiently large positive separable
coupling strength, provided the averaged largest symmetric transverse eigenvalue is negative,
the reduced network is strictly dissipative, and the local coupling is symmetric positive
semidefinite. Full coupling requires no additional condition. Partial coupling requires the
negative average of the largest eigenvalue of `G` on the entire kernel of `L`.

The local dimension is `n + 1 ≥ 2` and the network size is `N + 1 ≥ 2`. A `C¹` periodic
frame and integrability of the eigenvalue functions make the moving-frame and average
conditions explicit. The conclusion uses distance to the synchronous orbit, retaining the
neutral common phase of an autonomous cycle, and includes forward-solution existence.

Source: Georgi S. Medvedev, "Synchronization of Coupled Limit Cycles", Journal of Nonlinear
Science 21 (2011), 441–464, https://doi.org/10.1007/s00332-010-9088-4;
arXiv:1005.4074, Assumptions 2.2 and 2.9, Definitions 2.4, 2.5 and 2.7, Theorem 2.10. -/
theorem_wanted exists_exponentiallyStable_synchronousCycle
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (f : State (n + 1) → State (n + 1)) (hf : ContDiff ℝ 2 f)
    (u : ℝ → State (n + 1)) (hu : IsIntegralCurve u (fun _ => f))
    (huPeriod : Function.Periodic u 1) (huRegular : ∀ t, f (u t) ≠ 0)
    (O : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hO : ContDiff ℝ 1 O) (hOPeriod : Function.Periodic O 1)
    (hFrame : ∀ t, Orthonormal ℝ
      (fun j => (WithLp.toLp 2 (fun i => O t i j) : State (n + 1))))
    (hTangent : ∀ t i, O t i 0 = (‖f (u t)‖⁻¹ • f (u t)) i)
    (μ : ℝ) (hμ : 0 < μ)
    (hLocalIntegrable : IntervalIntegrable
      (fun t => largestSymmetricEigenvalue hn (transverseLinearization f u O t)) volume 0 1)
    (hLocalStability : (∫ t in (0 : ℝ)..1,
      largestSymmetricEigenvalue hn (transverseLinearization f u O t)) = -μ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hKernel : LinearMap.ker (Matrix.toLin' D) =
      Submodule.span ℝ {fun _ : Fin (N + 1) => (1 : ℝ)})
    (Dhat : Matrix (Fin N) (Fin N) ℝ)
    (hReduction : firstDifference N * D = Dhat * firstDifference N)
    (hDissipative : ∀ y : Fin N → ℝ, y ≠ 0 → y ⬝ᵥ (Dhat *ᵥ y) < 0)
    (L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hL : L.PosSemidef)
    (hCoupling : L.PosDef ∨ ∃ (l : ℕ) (hl : 0 < l)
      (P : Matrix (Fin (n + 1)) (Fin l) ℝ),
      Orthonormal ℝ (fun j => (WithLp.toLp 2 (fun i => P i j) : State (n + 1))) ∧
      LinearMap.range (Matrix.toLin' P) = LinearMap.ker (Matrix.toLin' L) ∧
      IntervalIntegrable
        (fun t => largestSymmetricEigenvalue hl (kernelStabilityMatrix f u O P t)) volume 0 1 ∧
      (∫ t in (0 : ℝ)..1,
        largestSymmetricEigenvalue hl (kernelStabilityMatrix f u O P t)) < 0) :
    ∃ g₀ > 0, ∀ g : ℝ, g₀ < g →
      ExponentiallyStableCycle (coupledField f D L g) (synchronousOrbit u)

end WantedExt.Biology.CoupledLimitCycleSynchronizationWanted
