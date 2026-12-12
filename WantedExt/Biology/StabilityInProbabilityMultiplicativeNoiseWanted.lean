/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Stopping
public import MathlibExt.Probability.ItoIntegral

/-!
# Stability in probability under multiplicative noise

Chen and Wang's Lyapunov criteria for linear and nonlinear gene-regulatory networks driven by one
standard Wiener process, including their common-matrix polytopic relaxation.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace WantedExt.Biology.StabilityInProbabilityMultiplicativeNoiseWanted

/-- A finite-dimensional real network state, with its Euclidean norm. -/
abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A real matrix acting on a Euclidean network state. -/
noncomputable def matrixVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : State n) : State n :=
  WithLp.toLp 2 (A.mulVec fun j => x j)

/-- The quadratic form `xᵀ P x`. -/
noncomputable def quadraticForm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : State n) : ℝ :=
  ∑ i, ∑ j, x i * P i j * x j

/-- The Itô generator `DV(x)b(x) + D²V(x)[σ(x), σ(x)] / 2` for one scalar Wiener driver. -/
noncomputable def itoGenerator {n : ℕ} (V : State n → ℝ) (x b σ : State n) : ℝ :=
  fderiv ℝ V x b + (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ V) x σ σ

/-- The linear matrix inequality `P N + Nᵀ P + Mᵀ P M ≤ 0`, read as nonpositivity of its
quadratic form on every state. -/
def SatisfiesMultiplicativeNoiseLMI {n : ℕ} (P N M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : State n,
    quadraticForm (P * N + N.transpose * P + M.transpose * P * M) x ≤ 0

open Classical in
/-- A diffusion coordinate switched off after the finite stopping time `τ`. -/
noncomputable def stoppedDiffusion {Ω : Type*} {n : ℕ} (σ : State n → State n)
    (X : ℝ≥0 → Ω → State n) (τ : Ω → ℝ≥0) (i : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ τ ω then σ (X t ω) i else 0

/-- A continuous strong solution of `dX = b(X) dt + σ(X) dB`, driven by one real Brownian motion.
The process is jointly measurable and strongly adapted and has almost surely continuous paths.
Finite stopping times `τ k` increase to infinity almost surely. For every `k`, time horizon and
coordinate, the diffusion switched off after `τ k` is Itô-approximable, the drift is pathwise
integrable up to the stopped time, and the stopped coordinatewise integral equation holds almost
surely. Thus only local square integrability is required; the unstopped diffusion need not have a
finite expected square integral. -/
def IsSDESolution {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (b σ : State n → State n)
    (x₀ : State n) (X : ℝ≥0 → Ω → State n) : Prop :=
  Measurable (Function.uncurry X) ∧
    StronglyAdapted F X ∧
    (∀ᵐ ω ∂P, Continuous fun t => X t ω) ∧
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ k, IsStoppingTime F fun ω => (τ k ω : WithTop ℝ≥0)) ∧
      (∀ᵐ ω ∂P, (Monotone fun k => τ k ω) ∧
        Tendsto (fun k => (τ k ω : WithTop ℝ≥0)) atTop atTop) ∧
      ∀ k T i,
        IsItoApproximable P F (stoppedDiffusion σ X (τ k) i) T ∧
          ∀ᵐ ω ∂P,
            IntervalIntegrable (fun t => b (X t.toNNReal ω) i) volume
                0 (min T (τ k ω) : ℝ) ∧
              X (min T (τ k ω)) ω i = x₀ i +
                (∫ t in (0 : ℝ)..(min T (τ k ω) : ℝ), b (X t.toNNReal ω) i) +
                  itoIntegral P F B (stoppedDiffusion σ X (τ k) i) T ω

/-- The equilibrium `0` is stable in probability when, for every exit radius `r > 0` and error
probability `ε > 0`, all localized continuous strong solutions started sufficiently close to `0`
have outer probability at most `ε` of ever leaving the open ball of radius `r`. Quantifying over
every solution avoids silently choosing one when pathwise uniqueness has not been supplied.

This is the standard Khasminskii notion used by Chen and Wang through their reference [39],
G. Chen, Q. Chen and S.-H. Hsu, *Linear Stochastic Control Systems* (CRC Press, 1995); the paper
does not define the term. -/
def StableInProbability {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (b σ : State n → State n) : Prop :=
  ∀ ε r : ℝ, 0 < ε → 0 < r →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x₀ : State n, ‖x₀‖ < δ →
      ∀ X : ℝ≥0 → Ω → State n, IsSDESolution P F B b σ x₀ X →
        P {ω | ∃ t : ℝ≥0, r ≤ ‖X t ω‖} ≤ ENNReal.ofReal ε

/-- The Jacobians of the paired drift and diffusion lie in the convex hull of paired matrices
`(N l, M l)`: at each state one set of nonnegative weights summing to one represents both
Fréchet derivatives. This is Chen and Wang's global-linearization hypothesis for the stacked
Jacobian `∂[b; σ]/∂x`. -/
def JacobiansInConvexHull {n L : ℕ} (b σ : State n → State n)
    (N M : Fin L → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x, ∃ w : Fin L → ℝ,
    (∀ l, 0 ≤ w l) ∧ (∑ l, w l) = 1 ∧
      (∀ y, fderiv ℝ b x y = ∑ l, w l • matrixVec (N l) y) ∧
      ∀ y, fderiv ℝ σ x y = ∑ l, w l • matrixVec (M l) y

/-- **Linear regulatory network with multiplicative noise.** Let `B` be a standard real Brownian
motion for `F`. If a positive definite matrix `P` satisfies
`P N + Nᵀ P + Mᵀ P M ≤ 0`, then every solution represented by `IsSDESolution`—jointly measurable,
strongly adapted, almost surely continuous, with drift and diffusion locally integrable through
exhausting stopping times—started sufficiently close to `0` stays close with arbitrarily high
probability: `0` is stable in probability.

Source: B.-S. Chen and Y.-C. Wang, "On the attenuation and amplification of molecular noise in
genetic regulatory networks", *BMC Bioinformatics* 7 (2006), 52, Theorem 1, Eq. (7) and
Appendix 1, https://doi.org/10.1186/1471-2105-7-52. -/
public theorem_wanted linear_stableInProbability {Ω : Type*} [mΩ : MeasurableSpace Ω] (n : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (N M Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (hLMI : SatisfiesMultiplicativeNoiseLMI Q N M) :
    StableInProbability P F B (matrixVec N) (matrixVec M)

/-- **Nonlinear regulatory network with multiplicative noise.** Let `B` be a standard real Brownian
motion for `F`, and let `dX = b(X) dt + σ(X) dB` have equilibrium `0`. If a `C²` function `V`
vanishes at `0`, is positive away from `0`, and satisfies
`DV(x)b(x) + D²V(x)[σ(x), σ(x)] / 2 ≤ 0` at every state, then every solution represented by
`IsSDESolution`—jointly measurable, strongly adapted, almost surely continuous, with drift and
diffusion locally integrable through exhausting stopping times—started sufficiently close to `0`
stays close with arbitrarily high probability: `0` is stable in probability. The `C²` hypothesis
is implicit in the source's use of the Hessian of `V`.

Source: B.-S. Chen and Y.-C. Wang, "On the attenuation and amplification of molecular noise in
genetic regulatory networks", *BMC Bioinformatics* 7 (2006), 52, Theorem 2, Eq. (8) and
Appendix 2, https://doi.org/10.1186/1471-2105-7-52. -/
public theorem_wanted nonlinear_stableInProbability {Ω : Type*} [mΩ : MeasurableSpace Ω] (n : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (b σ : State n → State n) (hb0 : b 0 = 0) (hσ0 : σ 0 = 0)
    (V : State n → ℝ) (hV : ContDiff ℝ 2 V) (hV0 : V 0 = 0)
    (hVpos : ∀ x, x ≠ 0 → 0 < V x)
    (hgenerator : ∀ x, itoGenerator V x (b x) (σ x) ≤ 0) :
    StableInProbability P F B b σ

/-- **Common-matrix polytopic relaxation.** Let the drift and diffusion vanish at `0`, be `C¹`,
and have their paired Jacobian in the convex hull of the paired matrices `(N l, M l)` at every
state. If one positive definite matrix `Q` satisfies
`Q N_l + N_lᵀ Q + M_lᵀ Q M_l ≤ 0` at every vertex, then every solution represented by
`IsSDESolution`—jointly measurable, strongly adapted, almost surely continuous, with drift and
diffusion locally integrable through exhausting stopping times—started sufficiently close to `0`
stays close with arbitrarily high probability: `0` is stable in probability. The `C¹` hypotheses
are implicit in the source's use of the paired Jacobian.

Chen and Wang state Remark 2(ii) without proof and cite S. Boyd, L. El Ghaoui, E. Feron and
V. Balakrishnan, *Linear Matrix Inequalities in System and Control Theory* (SIAM, 1994).

Source: B.-S. Chen and Y.-C. Wang, "On the attenuation and amplification of molecular noise in
genetic regulatory networks", *BMC Bioinformatics* 7 (2006), 52, Remark 2(ii), Eqs. (9)--(10),
https://doi.org/10.1186/1471-2105-7-52. -/
public theorem_wanted polytopic_stableInProbability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (n L : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (b σ : State n → State n) (hb0 : b 0 = 0) (hσ0 : σ 0 = 0)
    (hb : ContDiff ℝ 1 b) (hσ : ContDiff ℝ 1 σ)
    (N M : Fin L → Matrix (Fin n) (Fin n) ℝ) (hpoly : JacobiansInConvexHull b σ N M)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (hLMI : ∀ l, SatisfiesMultiplicativeNoiseLMI Q (N l) (M l)) :
    StableInProbability P F B b σ

end WantedExt.Biology.StabilityInProbabilityMultiplicativeNoiseWanted
