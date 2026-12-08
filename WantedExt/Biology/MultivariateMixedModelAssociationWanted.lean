/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.MultivariateMixedModelAssociationWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder

/-- Column-major vectorization: the trait coordinate precedes the individual coordinate. -/
def vec {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) : EuclideanSpace ℝ (Fin d × Fin n) :=
  toLp 2 (fun p => Y p.2 p.1)

def modelMean {n d c : ℕ} (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  W * A + Matrix.of (fun i k => x i * β k)

def rowCov {d : ℕ} (lam : ℝ) (Vg Ve : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := lam • Vg + Ve

noncomputable def logLikelihood {n d c : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ)
    (Vg Ve : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.log (MetaMathlibExt.multivariateGaussianPDFReal (vec (modelMean W x A β))
    (Matrix.kronecker Vg K + Matrix.kronecker Ve (1 : Matrix (Fin n) (Fin n) ℝ)) (vec Y))

noncomputable def blockLogLikelihood {n d : ℕ} (lam : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ) (Vg Ve : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i, ((d : ℝ) * Real.log (2 * Real.pi) +
    Real.log (rowCov (lam i) Vg Ve).det + r i ⬝ᵥ (rowCov (lam i) Vg Ve)⁻¹ *ᵥ r i)

noncomputable def covarianceScore {n d : ℕ} (lam : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ) (Vg Ve Hg He : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i,
    let B := (rowCov (lam i) Vg Ve)⁻¹
    let H := rowCov (lam i) Hg He
    let z := B *ᵥ r i
    z ⬝ᵥ H *ᵥ z - (B * H).trace

noncomputable def covarianceCurvature {n d : ℕ} (lam : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i,
    let B := (rowCov (lam i) Vg Ve)⁻¹
    let H := rowCov (lam i) Hg He
    let J := rowCov (lam i) Jg Je
    let z := B *ᵥ r i
    (- (z ⬝ᵥ J *ᵥ (B *ᵥ (H *ᵥ z)))) + (1 / 2 : ℝ) * (B * J * (B * H)).trace

/-- An exact arithmetic computation with its operation count. Scalar arithmetic, comparisons
and logarithms cost one; dense matrix products use the classical count. Determinant, inverse
and spectral primitives have cubic charge. This idealized real-arithmetic model does not count
bit precision, and its spectral primitive does not assert a finite algebraic algorithm for
exact eigenvalues. -/
structure Counted (α : Type) where
  value : α
  operations : ℕ

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind a f := let b := f a.value; ⟨b.value, a.operations + b.operations⟩

def charge {α : Type} (operations : ℕ) (value : α) : Counted α := ⟨value, operations⟩

noncomputable def denseSpectrum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Counted (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) := by
  classical
  exact charge (n ^ 3) (if h : K.IsHermitian then
    ((h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), h.eigenvalues) else (0, 0))

noncomputable def rotateSNP {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Counted (Fin n → ℝ) := charge (2 * n ^ 2) (Uᵀ *ᵥ x)

/-- A block evaluation uses only trait-sized inverses and shares its inverse between the
likelihood, directional score and mixed second derivative. -/
noncomputable def evaluateBlock {d : ℕ} (lam : ℝ) (r : Fin d → ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) : Counted (ℝ × ℝ × ℝ) := do
  let D ← charge (2 * d ^ 2) (rowCov lam Vg Ve)
  let H ← charge (2 * d ^ 2) (rowCov lam Hg He)
  let J ← charge (2 * d ^ 2) (rowCov lam Jg Je)
  let B ← charge (d ^ 3) D⁻¹
  let z ← charge (2 * d ^ 2) (B *ᵥ r)
  let determinant ← charge (d ^ 3) D.det
  let logDet ← charge 1 (Real.log determinant)
  let normalization ← charge 3 ((d : ℝ) * Real.log (2 * Real.pi))
  let quadratic ← charge (2 * d) (r ⬝ᵥ z)
  let likelihood ← charge 3 (-(1 / 2 : ℝ) * (normalization + logDet + quadratic))
  let BH ← charge (2 * d ^ 3) (B * H)
  let traceBH ← charge d BH.trace
  let Hz ← charge (2 * d ^ 2) (H *ᵥ z)
  let scoreQuadratic ← charge (2 * d) (z ⬝ᵥ Hz)
  let score ← charge 2 ((1 / 2 : ℝ) * (scoreQuadratic - traceBH))
  let BHz ← charge (2 * d ^ 2) (B *ᵥ Hz)
  let JBHz ← charge (2 * d ^ 2) (J *ᵥ BHz)
  let secondQuadratic ← charge (2 * d) (z ⬝ᵥ JBHz)
  let BJ ← charge (2 * d ^ 3) (B * J)
  let BJBH ← charge (2 * d ^ 3) (BJ * BH)
  let secondTrace ← charge d BJBH.trace
  let curvature ← charge 3 (-secondQuadratic + (1 / 2 : ℝ) * secondTrace)
  pure (likelihood, score, curvature)

noncomputable def evaluateRows {n d : ℕ} (lam : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) : Counted (ℝ × ℝ × ℝ) :=
  (List.finRange n).foldl (fun acc i => do
    let a ← acc
    let b ← evaluateBlock (lam i) (r i) Vg Ve Hg He Jg Je
    charge 3 (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (pure (0, 0, 0))

noncomputable def prepareRows {n d c : ℕ} (y : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ) :
    Counted (Matrix (Fin n) (Fin d) ℝ) := do
  let fit ← charge (2 * n * c * d) (W * A)
  let effect ← charge (n * d) (Matrix.of (fun i k => x i * β k))
  let mean ← charge (n * d) (fit + effect)
  charge (n * d) (y - mean)

noncomputable def evaluateSNP {n d c : ℕ} (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) : Counted (ℝ × ℝ × ℝ) := do
  let r ← prepareRows y W x A β
  evaluateRows lam r Vg Ve Hg He Jg Je

structure Parameters (c d : ℕ) where
  fixed : Matrix (Fin c) (Fin d) ℝ
  snp : Fin d → ℝ
  genetic : Matrix (Fin d) (Fin d) ℝ
  residual : Matrix (Fin d) (Fin d) ℝ

def Parameters.Valid {c d : ℕ} (p : Parameters c d) (null : Bool) : Prop :=
  p.genetic.PosSemidef ∧ p.residual.PosDef ∧ (null = true → p.snp = 0)

noncomputable def evaluateParameters {n d c : ℕ} (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (p : Parameters c d) : Counted ℝ := do
  let result ← evaluateSNP lam y W x p.fixed p.snp p.genetic p.residual 0 0 0 0
  pure result.1

/-- Evaluate valid candidates and keep the best full parameter tuple and its likelihood.
Candidate generation is a separately counted computation, including its parameter updates. -/
noncomputable def fitStep {n d c : ℕ} (null : Bool) (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (best : {p : Parameters c d // p.Valid null} × ℝ)
    (candidates : List {p : Parameters c d // p.Valid null}) :
    Counted ({p : Parameters c d // p.Valid null} × ℝ) := by
  classical
  exact candidates.foldl (fun acc p => do
    let previous ← acc
    let likelihood ← evaluateParameters lam y W x p.val
    charge 1 (if previous.2 ≤ likelihood then (p, likelihood) else previous)) (pure best)

noncomputable def fit {n d c : ℕ} (null : Bool) (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (initial : {p : Parameters c d // p.Valid null})
    (proposals : ℕ → {p : Parameters c d // p.Valid null} →
      Counted (List {p : Parameters c d // p.Valid null})) :
    ℕ → Counted ({p : Parameters c d // p.Valid null} × ℝ)
  | 0 => do
      let likelihood ← evaluateParameters lam y W x initial.val
      pure (initial, likelihood)
  | t + 1 => do
      let previous ← fit null lam y W x initial proposals t
      let candidates ← proposals t previous.1
      fitStep null lam y W x previous candidates

/-- Fit each hypothesis separately at this SNP and return both estimates and their likelihood
ratio. The null fixes the SNP effect; both fits update fixed effects and both covariances. -/
noncomputable def fitBoth {n d c : ℕ} (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (initial₀ : {p : Parameters c d // p.Valid true})
    (initial₁ : {p : Parameters c d // p.Valid false})
    (proposals₀ : ℕ → {p : Parameters c d // p.Valid true} →
      Counted (List {p : Parameters c d // p.Valid true}))
    (proposals₁ : ℕ → {p : Parameters c d // p.Valid false} →
      Counted (List {p : Parameters c d // p.Valid false})) (t₀ t₁ : ℕ) :
    Counted ({p : Parameters c d // p.Valid true} ×
      {p : Parameters c d // p.Valid false} × ℝ) := do
  let nullFit ← fit true lam y W x initial₀ proposals₀ t₀
  let alternativeFit ← fit false lam y W x initial₁ proposals₁ t₁
  let statistic ← charge 3 (2 * (alternativeFit.2 - nullFit.2))
  pure (nullFit.1, alternativeFit.1, statistic)

/-- The profile log-likelihood of a hypothesis: the supremum of `ℓ A β Vg Ve` over all
fixed-effect matrices `A`, SNP effects `β`, positive semidefinite genetic covariances `Vg` and
positive definite residual covariances `Ve`; the null (`null = true`) additionally fixes `β = 0`.
When these values are bounded above this is a finite maximized log-likelihood (otherwise Lean's
`sSup` gives `0`); no existence or convergence of an optimizer is asserted. -/
noncomputable def profileLogLikelihood {c d : ℕ} (null : Bool)
    (ℓ : Matrix (Fin c) (Fin d) ℝ → (Fin d → ℝ) →
      Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ) : ℝ :=
  sSup {v | ∃ A β Vg Ve, Vg.PosSemidef ∧ Ve.PosDef ∧ (null = true → β = 0) ∧
    v = ℓ A β Vg Ve}

/-- Exact multivariate mixed-model association by individual eigen-rotation and simultaneous
trait diagonalization. Row decoupling holds for every orthogonal decomposition of relatedness,
and all trait decoupling identities hold for every orthogonal decomposition of the whitened
genetic covariance. The canonical individual decomposition and existence of a trait
decomposition are retained for computation and fitting.

Genetic effects and residual noise are independent measurable Gaussian vectors, the standard
independent-components interpretation of the model; vectorization is trait-major. Relatedness
and genetic covariance may be singular, while residual covariance is positive definite.
The scalar likelihood includes the whitening Jacobian through `log det Ve`.

The computational clause uses `Counted`'s idealized dense real-arithmetic primitives. One
relatedness spectral computation is shared by every SNP; rotating a SNP is quadratic in the
number of individuals. Likelihood, covariance scores and mixed second derivatives are evaluated
in linear work in that number for fixed trait dimension, using only trait-sized inverses.
The fitting loop evaluates bounded lists of valid full-parameter candidates, retains the best
likelihood and carries the updated mean and covariances into the next iteration. Candidate
updates have a supplied fixed work budget `b` and candidate-count bound `q`; its counted work
includes candidate generation, residual construction, likelihood evaluation and selection.
For fixed `d,c,q,b` this is linear in individuals per iteration. Directions range over all
symmetric matrices, including a basis for both covariance parameters. No bound on iteration
count or convergence is asserted. The null and alternative are fitted separately at every SNP,
with both covariances free in both domains. If these fits reach their respective global maxima,
the returned statistic is the exact likelihood ratio, twice the difference of profile suprema.

Source: X. Zhou and M. Stephens, "Efficient multivariate linear mixed model algorithms for
genome-wide association studies", Nature Methods 11 (2014), 407–409, Table 1 and Supplementary
Note, https://doi.org/10.1038/nmeth.2848. -/
public theorem_wanted eigen_rotation_association
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n d c : ℕ) (hn : 0 < n) (hd : 0 < d)
    (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (Vg Ve : Matrix (Fin d) (Fin d) ℝ)
    (hK : K.PosSemidef) (hVg : Vg.PosSemidef) (hVe : Ve.PosDef)
    (G E : Ω → Matrix (Fin n) (Fin d) ℝ)
    (hG : Measurable (fun ω => vec (G ω))) (hE : Measurable (fun ω => vec (E ω)))
    (hGE : IndepFun (fun ω => vec (G ω)) (fun ω => vec (E ω)) P)
    (hGlaw : HasLaw (fun ω => vec (G ω)) (multivariateGaussian 0 (Matrix.kronecker Vg K)) P)
    (hElaw : HasLaw (fun ω => vec (E ω))
      (multivariateGaussian 0 (Matrix.kronecker Ve (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    let Y := fun ω => modelMean W x A β + G ω + E ω
    let R := (CFC.sqrt Ve)⁻¹
    (∀ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 → K = U * diagonal lam * Uᵀ →
      let μ := modelMean (Uᵀ * W) (Uᵀ *ᵥ x) A β
      (∀ i, 0 ≤ lam i) ∧
      iIndepFun (fun i ω => toLp 2 ((Uᵀ * Y ω) i)) P ∧
      (∀ i, (rowCov (lam i) Vg Ve).PosDef ∧
        HasLaw (fun ω => toLp 2 ((Uᵀ * Y ω) i))
          (multivariateGaussian (toLp 2 (μ i)) (rowCov (lam i) Vg Ve)) P) ∧
      (∀ (Q : Matrix (Fin d) (Fin d) ℝ) (δ : Fin d → ℝ),
        Qᵀ * Q = 1 → Q * Qᵀ = 1 → R * Vg * Rᵀ = Q * diagonal δ * Qᵀ →
        let S := Qᵀ * R
        (∀ k, 0 ≤ δ k) ∧ R * Ve * Rᵀ = 1 ∧
        (∀ i, S * rowCov (lam i) Vg Ve * Sᵀ = diagonal (fun k => lam i * δ k + 1)) ∧
        iIndepFun (fun p : Fin n × Fin d => fun ω => (S *ᵥ ((Uᵀ * Y ω) p.1)) p.2) P ∧
        (∀ i k, 0 < lam i * δ k + 1 ∧
          HasLaw (fun ω => (S *ᵥ ((Uᵀ * Y ω) i)) k)
            (gaussianReal ((S *ᵥ μ i) k) (Real.toNNReal (lam i * δ k + 1))) P) ∧
        (∀ i, Real.log (rowCov (lam i) Vg Ve).det =
          Real.log Ve.det + ∑ k, Real.log (lam i * δ k + 1)) ∧
        (∀ (y : Matrix (Fin n) (Fin d) ℝ),
          let r := Uᵀ * (y - modelMean W x A β)
          logLikelihood y W x K A β Vg Ve =
            -(1 / 2 : ℝ) * ((n * d : ℕ) * Real.log (2 * Real.pi) +
              (n : ℝ) * Real.log Ve.det + ∑ i, ∑ k,
                (Real.log (lam i * δ k + 1) +
                  (S *ᵥ r i) k ^ 2 / (lam i * δ k + 1)))))) ∧
    let decomposition := denseSpectrum K
    let U := decomposition.value.1
    let lam := decomposition.value.2
    let μ := modelMean (Uᵀ * W) (Uᵀ *ᵥ x) A β
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ K = U * diagonal lam * Uᵀ ∧ (∀ i, 0 ≤ lam i) ∧
    iIndepFun (fun i ω => toLp 2 ((Uᵀ * Y ω) i)) P ∧
    (∀ i, (rowCov (lam i) Vg Ve).PosDef ∧
      HasLaw (fun ω => toLp 2 ((Uᵀ * Y ω) i))
        (multivariateGaussian (toLp 2 (μ i)) (rowCov (lam i) Vg Ve)) P) ∧
    (∃ (Q : Matrix (Fin d) (Fin d) ℝ) (δ : Fin d → ℝ),
      let S := Qᵀ * R
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ (∀ k, 0 ≤ δ k) ∧
      R * Ve * Rᵀ = 1 ∧ R * Vg * Rᵀ = Q * diagonal δ * Qᵀ ∧
      (∀ i, S * rowCov (lam i) Vg Ve * Sᵀ = diagonal (fun k => lam i * δ k + 1)) ∧
      iIndepFun (fun p : Fin n × Fin d => fun ω => (S *ᵥ ((Uᵀ * Y ω) p.1)) p.2) P ∧
      (∀ i k, 0 < lam i * δ k + 1 ∧
        HasLaw (fun ω => (S *ᵥ ((Uᵀ * Y ω) i)) k)
          (gaussianReal ((S *ᵥ μ i) k) (Real.toNNReal (lam i * δ k + 1))) P) ∧
      (∀ i, Real.log (rowCov (lam i) Vg Ve).det =
        Real.log Ve.det + ∑ k, Real.log (lam i * δ k + 1)) ∧
      (∀ (y : Matrix (Fin n) (Fin d) ℝ),
        let r := Uᵀ * (y - modelMean W x A β)
        logLikelihood y W x K A β Vg Ve =
          -(1 / 2 : ℝ) * ((n * d : ℕ) * Real.log (2 * Real.pi) +
            (n : ℝ) * Real.log Ve.det + ∑ i, ∑ k,
              (Real.log (lam i * δ k + 1) + (S *ᵥ r i) k ^ 2 / (lam i * δ k + 1))))) ∧
    Real.log (Matrix.kronecker Vg K + Matrix.kronecker Ve (1 : Matrix (Fin n) (Fin n) ℝ)).det =
      ∑ i, Real.log (rowCov (lam i) Vg Ve).det ∧
    (∀ (y : Matrix (Fin n) (Fin d) ℝ),
      let r := Uᵀ * (y - modelMean W x A β)
      logLikelihood y W x K A β Vg Ve = blockLogLikelihood lam r Vg Ve ∧
      (∀ (Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ),
        Hg.IsHermitian → He.IsHermitian → Jg.IsHermitian → Je.IsHermitian →
        HasDerivAt (fun t : ℝ => logLikelihood y W x K A β (Vg + t • Hg) (Ve + t • He))
          (covarianceScore lam r Vg Ve Hg He) 0 ∧
        HasDerivAt (fun t : ℝ => covarianceScore lam r (Vg + t • Jg) (Ve + t • Je) Hg He)
          (covarianceCurvature lam r Vg Ve Hg He Jg Je) 0 ∧
        (evaluateRows lam r Vg Ve Hg He Jg Je).value =
          (logLikelihood y W x K A β Vg Ve, covarianceScore lam r Vg Ve Hg He,
            covarianceCurvature lam r Vg Ve Hg He Jg Je) ∧
        (evaluateRows lam r Vg Ve Hg He Jg Je).operations ≤ 100 * (d + 1) ^ 3 * n ∧
        (evaluateSNP lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x) A β
          Vg Ve Hg He Jg Je).value = (evaluateRows lam r Vg Ve Hg He Jg Je).value ∧
        (∀ iterations : ℕ,
          iterations * (evaluateSNP lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x) A β
            Vg Ve Hg He Jg Je).operations ≤
              iterations * (100 * (d + 1) ^ 3 + 2 * c * d + 3 * d) * n))) ∧
    decomposition.operations = n ^ 3 ∧
    (∀ x' : Fin n → ℝ, (rotateSNP U x').value = Uᵀ *ᵥ x' ∧
      (rotateSNP U x').operations = 2 * n ^ 2) ∧
    (∀ (y : Matrix (Fin n) (Fin d) ℝ) (x' : Fin n → ℝ),
      let full := logLikelihood y W x' K
      let blocks := fun A' β' Vg' Ve' =>
        blockLogLikelihood lam (Uᵀ * (y - modelMean W x' A' β')) Vg' Ve'
      let ℓ := fun p : Parameters c d => full p.fixed p.snp p.genetic p.residual
      (∀ null, profileLogLikelihood null full = profileLogLikelihood null blocks) ∧
      2 * (profileLogLikelihood false full - profileLogLikelihood true full) =
        2 * (profileLogLikelihood false blocks - profileLogLikelihood true blocks) ∧
      (∀ (initial₀ : {p : Parameters c d // p.Valid true})
        (initial₁ : {p : Parameters c d // p.Valid false})
        (proposals₀ : ℕ → {p : Parameters c d // p.Valid true} →
          Counted (List {p : Parameters c d // p.Valid true}))
        (proposals₁ : ℕ → {p : Parameters c d // p.Valid false} →
          Counted (List {p : Parameters c d // p.Valid false})) (q b : ℕ),
        (∀ t p, (proposals₀ t p).value.length ≤ q ∧ (proposals₀ t p).operations ≤ b) →
        (∀ t p, (proposals₁ t p).value.length ≤ q ∧ (proposals₁ t p).operations ≤ b) →
        (∀ t,
          let nullFit := fit true lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₀ proposals₀ t
          let alternativeFit := fit false lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₁ proposals₁ t
          nullFit.value.2 = ℓ nullFit.value.1.val ∧
            alternativeFit.value.2 = ℓ alternativeFit.value.1.val) ∧
        (∀ t, (fit true lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₀ proposals₀ t).value.2 ≤
          (fit true lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₀ proposals₀ (t + 1)).value.2) ∧
        (∀ t, (fit false lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₁ proposals₁ t).value.2 ≤
          (fit false lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x') initial₁ proposals₁ (t + 1)).value.2) ∧
        (∀ t₀ t₁,
          let result := fitBoth lam (Uᵀ * y) (Uᵀ * W) (Uᵀ *ᵥ x')
            initial₀ initial₁ proposals₀ proposals₁ t₀ t₁
          result.operations ≤ (2 + (t₀ + t₁) * q) *
            (100 * (d + 1) ^ 3 + 2 * c * d + 3 * d + 1) * n + (t₀ + t₁) * b + 3 ∧
          result.value.2.2 = 2 * (ℓ result.value.2.1.val - ℓ result.value.1.val) ∧
          (IsMaxOn ℓ {p | p.Valid true} result.value.1.val →
            IsMaxOn ℓ {p | p.Valid false} result.value.2.1.val →
            result.value.2.2 =
              2 * (profileLogLikelihood false full - profileLogLikelihood true full)))))

end WantedExt.Biology.MultivariateMixedModelAssociationWanted
