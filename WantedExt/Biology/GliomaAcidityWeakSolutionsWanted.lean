/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace WantedExt.Biology.GliomaAcidityWeakSolutionsWanted

open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv)

abbrev State := Fin 3 → ℝ

def admissible : Set State :=
  {s | 0 ≤ s 0 ∧ 0 ≤ s 1 ∧ s 0 + s 1 ≤ 1 ∧ 0 ≤ s 2}

structure Parameters where
  Kcm : ℝ
  Kcn : ℝ
  Kmn : ℝ
  αc : ℝ
  αm : ℝ
  θ : ℝ
  hMax : ℝ
  χ : ℝ
  Dh : ℝ

def epsilonC (p : Parameters) : ℝ := p.Kcn / p.Kcm - 1
def epsilonM (p : Parameters) : ℝ := p.Kmn / p.Kcm - 1

/-- The quartic in source equation (4.3). -/
def positivityQuarticOne (p : Parameters) (y : ℝ) : ℝ :=
  4 * p.αm * (1 + epsilonC p * (1 - y)) *
      (4 * p.αc * (1 + epsilonM p) - 2 * p.θ * p.αm * y ^ 2 * epsilonM p) -
    p.αm ^ 2 * y ^ 2 * (p.θ * (1 + epsilonC p * (1 - y)) - 2 * epsilonM p) ^ 2

/-- The quartic in source equation (4.4). -/
def positivityQuarticTwo (p : Parameters) (y : ℝ) : ℝ :=
  4 * p.αm * (1 + p.θ * y) * (1 + epsilonC p * y) *
      (4 * p.αc * (1 + epsilonM p * (1 - y)) -
        2 * p.θ * p.αm * (1 - y) ^ 2 * epsilonM p) -
    (-2 * p.αc * y * epsilonC p + p.θ * p.αm * (1 - y) * (1 + epsilonC p * y) -
      2 * p.αm * (1 - y) * (1 + p.θ * y) * epsilonM p) ^ 2

def dragDenominator (p : Parameters) (s : State) : ℝ :=
  p.Kcm ^ 2 * ((1 + epsilonC p) * s 0 + (1 + epsilonM p) * s 1 +
    (1 + epsilonC p) * (1 + epsilonM p) * (1 - s 0 - s 1))

/-- Rows and columns are ordered `c,m`; these are (3.45)–(3.48) divided by `Kcm² S₁`. -/
def diffusionCoefficients (p : Parameters) (s : State) : Fin 2 → Fin 2 → ℝ :=
  fun i j => (![![(p.Kcm * s 0 + p.Kmn * (1 - s 0)) * (1 - s 0) +
        (p.Kcn - p.Kcm) * s 0 * s 1,
      -(p.Kcm * s 0 + p.Kmn * (1 - s 0)) * s 0 -
        (p.Kcn - p.Kcm) * s 0 * (1 - s 1)],
    ![-(p.Kcm * s 1 + p.Kcn * (1 - s 1)) * s 1 -
        (p.Kmn - p.Kcm) * s 1 * (1 - s 0),
      (p.Kcm * s 1 + p.Kcn * (1 - s 1)) * (1 - s 1) +
        (p.Kmn - p.Kcm) * s 0 * s 1]] : Fin 2 → Fin 2 → ℝ) i j /
      dragDenominator p s

/-- The two products `u_c τ_c` and `u_m τ_m` whose gradients enter the equations. -/
def pressureProducts (p : Parameters) (s : State) : Fin 2 → ℝ :=
  ![s 0 * (p.αc * s 0 + p.χ * s 2 / (1 + s 2 / p.hMax)),
    p.αm * (1 + p.θ * s 0) * (s 1) ^ 2]

/-- A bounded Lipschitz domain has local epigraph charts after rigid changes of coordinates.
The graph function is constant in the distinguished vertical coordinate. -/
def HasLipschitzBoundary {n : ℕ} (Ω : Set (E n)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ r > 0, ∃ e : E n ≃ᵢ E n, ∃ i : Fin n,
    ∃ g : E n → ℝ, ∃ L : ℝ≥0, LipschitzWith L g ∧ e x = 0 ∧ g 0 = 0 ∧
      (∀ (z : E n) (a : ℝ), g (z + a • EuclideanSpace.single i (1 : ℝ)) = g z) ∧
      ∀ z ∈ Metric.ball x r, z ∈ Ω ↔ g (e z) < e z i

abbrev ScalarL2 {n : ℕ} (Ω : Set (E n)) := Lp ℝ 2 (volume.restrict Ω)
abbrev SobolevGraph {n : ℕ} (Ω : Set (E n)) :=
  ScalarL2 Ω × (Fin n → ScalarL2 Ω)

/-- The `L²` class of a square-integrable function, with zero as the total-function fallback. -/
noncomputable def asL2 {n : ℕ} (Ω : Set (E n)) (f : E n → ℝ) : ScalarL2 Ω := by
  classical
  exact if h : MemLp f 2 (volume.restrict Ω) then h.toLp f else 0

noncomputable def weakGradientConstraint {n : ℕ} (Ω : Set (E n)) (i : Fin n)
    (φ : E n → ℝ) : SobolevGraph Ω →L[ℝ] ℝ :=
  (innerSL ℝ (asL2 Ω (partialDeriv i φ))).comp
      (ContinuousLinearMap.fst ℝ (ScalarL2 Ω) (Fin n → ScalarL2 Ω)) +
    (innerSL ℝ (asL2 Ω φ)).comp
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (ScalarL2 Ω) (Fin n → ScalarL2 Ω)))

/-- Bundled `H¹(Ω)` as the graph of its weak gradient in `L²(Ω) × L²(Ω)^n`.
The constraints are precisely `IsWeakPartialDerivOn`; finite-product norms give an
equivalent Sobolev norm. No zero trace is imposed. -/
noncomputable def h1Space {n : ℕ} (Ω : Set (E n)) : Submodule ℝ (SobolevGraph Ω) :=
  ⨅ (i : Fin n) (φ : E n → ℝ) (_ : IsTestFunctionOn Ω φ),
    (weakGradientConstraint Ω i φ).toLinearMap.ker

noncomputable def h1Value {n : ℕ} (Ω : Set (E n)) : h1Space Ω →L[ℝ] ScalarL2 Ω :=
  (ContinuousLinearMap.fst ℝ (ScalarL2 Ω) (Fin n → ScalarL2 Ω)).comp
    (h1Space Ω).subtypeL

noncomputable def h1Gradient {n : ℕ} (Ω : Set (E n)) :
    h1Space Ω →L[ℝ] (Fin n → ScalarL2 Ω) :=
  (ContinuousLinearMap.snd ℝ (ScalarL2 Ω) (Fin n → ScalarL2 Ω)).comp
    (h1Space Ω).subtypeL

def LocallySquareIntegrable (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (v : ℝ → Y) : Prop :=
  ∀ T > 0, MemLp v 2 (volume.restrict (Set.Ioo 0 T))

/-- The vector inside the divergence, ordered `c,m,h`. -/
def equationFlux {n : ℕ} (p : Parameters) (s : State) (J : Fin n → ℝ)
    (Du : Fin 3 → Fin n → ℝ) (DP : Fin 2 → Fin n → ℝ) : Fin 3 → Fin n → ℝ :=
  ![fun j => diffusionCoefficients p s 0 0 * DP 0 j +
      diffusionCoefficients p s 0 1 * DP 1 j - J j * s 0,
    fun j => diffusionCoefficients p s 1 0 * DP 0 j +
      diffusionCoefficients p s 1 1 * DP 1 j - J j * s 1,
    fun j => p.Dh * Du 2 j]

/-- The global variational solution of (3.51), (3.11), in the sense of (4.13)–(4.14).
`U` is the continuous `L²` representative; `W` gives its `H¹` slices and `V` its
distributional time derivative in `(H¹)'`. The products `P` retain their actual
weak gradients. Testing against all `H¹` functions encodes no flux. -/
def IsGlobalWeakSolution {n : ℕ} (p : Parameters) (Ω : Set (E n)) (f : State → State)
    (J : ℝ → Fin n → ScalarL2 Ω) (u0 : Fin 3 → E n → ℝ)
    (U : ℝ → Fin 3 → ScalarL2 Ω) : Prop :=
  ContinuousOn U (Set.Ici 0) ∧ U 0 = (fun i => asL2 Ω (u0 i)) ∧
  (∀ t ≥ 0, ∀ᵐ x ∂volume.restrict Ω, (fun i => U t i x) ∈ admissible) ∧
  ∃ W : ℝ → Fin 3 → h1Space Ω,
    ∃ V : ℝ → Fin 3 → (h1Space Ω →L[ℝ] ℝ), ∃ P : ℝ → Fin 2 → h1Space Ω,
      LocallySquareIntegrable _ W ∧ LocallySquareIntegrable _ V ∧
      LocallySquareIntegrable _ P ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ i,
        h1Value Ω (W t i) = U t i ∧ MemH1On Ω (fun x => U t i x)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ k,
        h1Value Ω (P t k) = asL2 Ω (fun x => pressureProducts p (fun i => U t i x) k)) ∧
      (∀ i (φ : h1Space Ω) (η : ℝ → ℝ),
        ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Set.Ioi 0 →
        (∫ t in Set.Ioi 0, V t i φ * η t) =
          -∫ t in Set.Ioi 0, (∫ x in Ω, U t i x * h1Value Ω φ x) * deriv η t) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ i (φ : h1Space Ω),
        V t i φ =
          -(∫ x in Ω, ∑ j, equationFlux p (fun k => U t k x) (fun j => J t j x)
            (fun k j => h1Gradient Ω (W t k) j x)
            (fun k j => h1Gradient Ω (P t k) j x) i j * h1Gradient Ω φ j x) +
          ∫ x in Ω, f (fun k => U t k x) i * h1Value Ω φ x)

/-- Global weak solutions of the multiphase glioma–acidity cross-diffusion model.
The two positive quartic minima are written as uniform positive lower bounds on
`[0,1]`, an equivalent formulation for these continuous polynomials. The parameters,
rational drag coefficients, pressures and boundary reaction signs are those of
Sections 3–4. The saturated reduced mixture has `u_n = 1 - u_c - u_m`, `u_w = 0`.
The conclusion includes the invariant region, local `L²(H¹)^3` and `L²((H¹)^3')`
regularity, all three weak equations, no flux, and initial attainment in `L²`.

We make explicit positive dimension, a bounded connected open domain with Lipschitz
boundary (the domain setting of the boundedness-by-entropy method invoked in the
source), and `D_h > 0`. The total field is weakly divergence-free with zero normal
flux, as required by the saturated mixture and no-flux boundaries; in one dimension
this forces it to vanish. We use `f_c + f_m ≤ 0` on `u_c + u_m = 1`, correcting the
printed `f_c + f_n` in (4.12b) by mass conservation (3.1) and the signs of the
nonliving-phase sources at zero volume fraction.

Source: Pawan Kumar, Christina Surulescu, Anna Zhigun, "Multiphase modelling of
glioma pseudopalisading under acidosis", arXiv:2106.15241 (2021), Section 3,
equations (3.3)–(3.4), (3.45)–(3.57), and Section 4, equations (4.3)–(4.4),
(4.12)–(4.14), Theorem 4.3, https://doi.org/10.48550/arXiv.2106.15241.
Domain convention: Ansgar Jüngel, "The boundedness-by-entropy method for
cross-diffusion systems", Nonlinearity 28 (2015), 1963–2001, Section 1,
https://doi.org/10.1088/0951-7715/28/6/1963. -/
public theorem_wanted global_weak_solution
    (n : ℕ) (hn : 0 < n) (Ω : Set (E n))
    (hΩopen : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (hΩconnected : IsConnected Ω) (hΩboundary : HasLipschitzBoundary Ω)
    (p : Parameters)
    (hdrag : 0 < p.Kcm ∧ p.Kcm ≤ p.Kcn ∧ p.Kcn ≤ p.Kmn)
    (hpositive : 0 < p.αc ∧ 0 < p.αm ∧ 0 < p.θ ∧ 0 < p.hMax ∧ 0 < p.χ ∧ 0 < p.Dh)
    (hquarticOne : ∃ δ > 0, ∀ y ∈ Set.Icc 0 1, δ ≤ positivityQuarticOne p y)
    (hquarticTwo : ∃ δ > 0, ∀ y ∈ Set.Icc 0 1, δ ≤ positivityQuarticTwo p y)
    (f : State → State) (hf : ∃ L : ℝ≥0, LipschitzOnWith L f admissible)
    (hfc : ∀ s ∈ admissible, s 0 = 0 → 0 ≤ f s 0)
    (hfm : ∀ s ∈ admissible, s 1 = 0 → 0 ≤ f s 1)
    (hfcm : ∀ s ∈ admissible, s 0 + s 1 = 1 → f s 0 + f s 1 ≤ 0)
    (hfh : ∀ s ∈ admissible, s 2 = 0 → 0 ≤ f s 2)
    (J : ℝ → Fin n → ScalarL2 Ω) (hJ : LocallySquareIntegrable _ J)
    (hJsolenoidal : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ φ : h1Space Ω,
      (∫ x in Ω, ∑ j, J t j x * h1Gradient Ω φ j x) = 0)
    (u0 : Fin 3 → E n → ℝ)
    (hu0c : MemLp (u0 0) ∞ (volume.restrict Ω))
    (hu0m : MemLp (u0 1) ∞ (volume.restrict Ω))
    (hu0h : MemLp (u0 2) 2 (volume.restrict Ω))
    (hu0admissible : ∀ᵐ x ∂volume.restrict Ω, (fun i => u0 i x) ∈ admissible) :
    ∃ U : ℝ → Fin 3 → ScalarL2 Ω, IsGlobalWeakSolution p Ω f J u0 U

end WantedExt.Biology.GliomaAcidityWeakSolutionsWanted
