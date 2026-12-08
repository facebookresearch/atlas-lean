/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MixedModel
public import MathlibExt.Probability.Statistics.ElasticNet
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace WantedExt.Biology.PseudoExpectationGaussSeidelWanted

open Matrix Set Filter
open scoped Topology
open MathlibExt.Probability.Statistics.ElasticNet
open MathlibExt.Biology.StatisticalGenetics.MixedModel

/-- Intercept, marker effects, and the maintained residual in an SNP-BLUP iteration. -/
structure State (n p : ℕ) where
  intercept : ℝ
  effects : Fin p → ℝ
  residual : Fin n → ℝ

/-- Residual of the unpenalized-intercept regression model. -/
noncomputable def residual {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (θ : ℝ × (Fin p → ℝ)) : Fin n → ℝ :=
  fun i => y i - linearScore θ (Z i)

/-- The ridge endpoint of the existing elastic-net criterion, scaled to the source's `Q`.
For `n > 0` this is the residual sum of squares plus `lam` times the squared marker norm. -/
noncomputable def objective {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (θ : ℝ × (Fin p → ℝ)) : ℝ :=
  (2 * n : ℝ) * elasticNetObjective Z y (lam / n) 0 θ

/-- Equations (34)–(35): update one marker and its contribution to the stored residual.
With $z_j$ the $j$-th column of $Z$, the effect $\beta_j$ becomes
$b = (z_j^\top r + \beta_j z_j^\top z_j)/(z_j^\top z_j + \lambda)$, the other effects and the
intercept are unchanged, and the residual $r$ becomes $r - z_j (b - \beta_j)$. These are
equations (34)–(35) of Xavier, Runcie and Habier (2024), where
$\lambda = \hat\sigma_e^2/\hat\sigma_\beta^2 > 0$; here $\lambda$ is any real number. -/
noncomputable def markerStep {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℝ) (j : Fin p) (s : State n p) : State n p :=
  let d := ∑ i, Z i j ^ 2
  let b := ((∑ i, Z i j * s.residual i) + s.effects j * d) / (d + lam)
  ⟨s.intercept, Function.update s.effects j b,
    fun i => s.residual i - Z i j * (b - s.effects j)⟩

/-- Intercept update followed by its residual update, after equations (36)–(37) of Xavier,
Runcie and Habier (2024): the intercept $\mu$ becomes $\mu' = \mu + n^{-1} \sum_i r_i$, the
marker effects are unchanged, and the residual $r$ becomes $r - (\mu' - \mu)\mathbf{1}$. -/
noncomputable def interceptStep {n p : ℕ} (s : State n p) : State n p :=
  let μ := s.intercept + (∑ i, s.residual i) / n
  ⟨μ, s.effects, fun i => s.residual i - (μ - s.intercept)⟩

/-- A sweep visits every marker once in the supplied permutation, then the intercept. -/
noncomputable def sweep {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (order : Equiv.Perm (Fin p)) (s : State n p) : State n p :=
  interceptStep ((List.finRange p).foldl (fun t j => markerStep Z lam (order j) t) s)

/-- Fixed-variance iterates; each sweep may use a different marker permutation. -/
noncomputable def iterates {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (orders : ℕ → Equiv.Perm (Fin p)) (s : State n p) : ℕ → State n p
  | 0 => s
  | k + 1 => sweep Z lam (orders k) (iterates Z lam orders s k)

/-- Fixed-effect absorption matrix `S = I - X (Xᵀ X)⁻¹ Xᵀ`.
Its projection interpretation requires `Xᵀ X` to be invertible. -/
noncomputable def absorption {n q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - X * (Xᵀ * X)⁻¹ * Xᵀ

/-- Equations (32)–(33) of Xavier, Runcie and Habier (2024), in marker-variance,
residual-variance order: with $S$ the absorption matrix of $X$,
$\hat\sigma_\beta^2 = (Z^\top S y)^\top \beta / \operatorname{tr}(Z^\top S Z)$ and
$\hat\sigma_e^2 = y^\top r/(n - 1)$, where $\beta$ and $r$ are the state's marker effects and
residual.
The source uses these pseudo-expectation estimates to approximate REML. Their statistical
interpretation requires `n > 1` and a positive marker-variance denominator. -/
noncomputable def pseudoVariances {n p q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (s : State n p) : ℝ × ℝ :=
  (((Zᵀ *ᵥ (absorption X *ᵥ y)) ⬝ᵥ s.effects) / (Zᵀ * absorption X * Z).trace,
    (y ⬝ᵥ s.residual) / (n - 1 : ℝ))

/-- One sweep at the supplied variance ratio, followed by pseudo-expectation re-estimation. -/
noncomputable def pseudoSweep {n p q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (σβ2 σe2 : ℝ)
    (order : Equiv.Perm (Fin p)) (s : State n p) : State n p × (ℝ × ℝ) :=
  let t := sweep Z (σe2 / σβ2) order s
  (t, pseudoVariances X Z y t)

/-- Marker design for responses indexed by individual/environment observations.
An effect vector has one entry per environment; a row selects its own environment. -/
noncomputable def environmentDesign {n p K : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (env : Fin n → Fin K) (j : Fin p) : Matrix (Fin n) (Fin K) ℝ :=
  fun i k => if env i = k then Z i j else 0

/-- The `K × K` mixed-model block update for one marker:
$b \mapsto (W^\top R^{-1} W + G^{-1})^{-1} (W^\top R^{-1} r + W^\top R^{-1} W b)$, the form of
equation (40) of Xavier, Runcie and Habier (2024), with $W$ the marker's environment design.
Here `R` is the response-error covariance and `G` the environment-effect covariance;
`r` is the current residual and `b` the current marker-effect vector. -/
noncomputable def blockMarkerStep {n K : ℕ} (W : Matrix (Fin n) (Fin K) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin n → ℝ) (b : Fin K → ℝ) : Fin K → ℝ :=
  (Wᵀ * R⁻¹ * W + G⁻¹)⁻¹ *ᵥ
    ((Wᵀ * R⁻¹) *ᵥ r + (Wᵀ * R⁻¹ * W) *ᵥ b)

/-- **Convergence and variance updates of Gauss–Seidel sweeps for SNP-BLUP.**
For fixed positive marker and error variances, each residual-maintaining coordinate update
exactly minimizes the ridge objective in that coordinate. The objective is strictly convex;
complete sweeps in arbitrary permutations converge to its unique minimizer, characterized by
Henderson's equations with `G = σβ² I` and `R = σe² I`. In the independent Gaussian model
`y = 1 μ + Z β + e`, this is the plug-in BLUP: the known-fixed-effect conditional expectation
is already given by `MathlibExt.Biology.StatisticalGenetics.MixedModel.condExp_mixedModel`.

Between sweeps the pseudo-expectation variance estimates use absorbed fixed effects, with
the stated centered-data specialization when the only fixed effect is an intercept.
The multivariate refinement is the general mixed-model marker block, with one effect per
environment and positive definite error and marker-effect covariances. Its residual update
and exact coordinate minimum are specified for the resulting `K × K` system.

A nonempty sample is needed for intercept identifiability. The estimator clauses separately
require `n > 1`, invertible `Xᵀ X`, and a positive trace denominator. Convergence here keeps
the variance components fixed; the source gives no convergence guarantee for their outer
re-estimation loop or quantitative error bound for its REML approximation.

Source: A. Xavier, D. E. Runcie and D. Habier, "Megavariate methods capture complex
genotype-by-environment interactions", Genetics (2024), Efficient solvers, equations (31)–(41),
https://doi.org/10.1093/genetics/iyae179. -/
public theorem_wanted gaussSeidel_specification {n p : ℕ} (hn : 0 < n)
    (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (σβ2 σe2 : ℝ)
    (hσβ : 0 < σβ2) (hσe : 0 < σe2) :
    let lam := σe2 / σβ2
    (∀ θ, objective Z y lam θ =
      (∑ i, residual Z y θ i ^ 2) + lam * ∑ j, θ.2 j ^ 2) ∧
    StrictConvexOn ℝ univ (objective Z y lam) ∧
    (∀ (s : State n p) (j : Fin p),
      s.residual = residual Z y (s.intercept, s.effects) →
      let t := markerStep Z lam j s
      0 < (∑ i, Z i j ^ 2) + lam ∧
      IsMinOn (fun b => objective Z y lam (s.intercept, Function.update s.effects j b))
        univ (t.effects j) ∧
      t.residual = residual Z y (t.intercept, t.effects) ∧
      objective Z y lam (t.intercept, t.effects) ≤
        objective Z y lam (s.intercept, s.effects)) ∧
    (∀ s : State n p, s.residual = residual Z y (s.intercept, s.effects) →
      let t := interceptStep s
      IsMinOn (fun μ => objective Z y lam (μ, s.effects)) univ t.intercept ∧
      t.residual = residual Z y (t.intercept, t.effects) ∧
      objective Z y lam (t.intercept, t.effects) ≤
        objective Z y lam (s.intercept, s.effects)) ∧
    (∀ θ, IsMinOn (objective Z y lam) univ θ ↔
      IsMMESolution (fun (_ : Fin n) (_ : Fin 1) => (1 : ℝ)) Z
        (σβ2 • (1 : Matrix (Fin p) (Fin p) ℝ))
        (σe2 • (1 : Matrix (Fin n) (Fin n) ℝ)) y (fun _ => θ.1) θ.2) ∧
    (∃ θ, IsMinOn (objective Z y lam) univ θ ∧
      (∀ θ', IsMinOn (objective Z y lam) univ θ' → θ' = θ) ∧
      ∀ (orders : ℕ → Equiv.Perm (Fin p)) (s : State n p),
        s.residual = residual Z y (s.intercept, s.effects) →
        let states := iterates Z lam orders s
        (∀ k, (states k).residual =
          residual Z y ((states k).intercept, (states k).effects)) ∧
        Antitone (fun k => objective Z y lam ((states k).intercept, (states k).effects)) ∧
        Tendsto (fun k => ((states k).intercept, (states k).effects)) atTop (𝓝 θ)) ∧
    (∀ (q : ℕ) (X : Matrix (Fin n) (Fin q) ℝ),
      IsUnit (Xᵀ * X) → 1 < n → 0 < (Zᵀ * absorption X * Z).trace →
      ∀ (order : Equiv.Perm (Fin p)) (s : State n p),
        let t := sweep Z lam order s
        pseudoSweep X Z y σβ2 σe2 order s =
          (t, (((Zᵀ *ᵥ (absorption X *ᵥ y)) ⬝ᵥ t.effects) /
            (Zᵀ * absorption X * Z).trace, (y ⬝ᵥ t.residual) / (n - 1 : ℝ)))) ∧
    (let X : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => 1
      let ybar := (∑ i, y i) / (n : ℝ)
      let zbar := fun j => (∑ i, Z i j) / (n : ℝ)
      (Zᵀ *ᵥ (absorption X *ᵥ y) = Zᵀ *ᵥ (fun i => y i - ybar)) ∧
      (Zᵀ * absorption X * Z).trace = ∑ j, ∑ i, (Z i j - zbar j) ^ 2) ∧
    (∀ (K : ℕ) (env : Fin n → Fin K) (j : Fin p)
        (R : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin K) (Fin K) ℝ),
      R.PosDef → G.PosDef → ∀ (r : Fin n → ℝ) (b : Fin K → ℝ),
        let W := environmentDesign Z env j
        let bnew := blockMarkerStep W R G r b
        let rnew := r - W *ᵥ (bnew - b)
        (Wᵀ * R⁻¹ * W + G⁻¹) *ᵥ bnew =
          (Wᵀ * R⁻¹) *ᵥ r + (Wᵀ * R⁻¹ * W) *ᵥ b ∧
        rnew = r + W *ᵥ b - W *ᵥ bnew ∧
        IsMinOn (fun t =>
          let rt := r + W *ᵥ b - W *ᵥ t
          rt ⬝ᵥ (R⁻¹ *ᵥ rt) + t ⬝ᵥ (G⁻¹ *ᵥ t)) univ bnew)

end WantedExt.Biology.PseudoExpectationGaussSeidelWanted
