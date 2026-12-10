/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

@[expose] public section

namespace WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction

noncomputable section

/-- The open positive orthant. -/
def orthant (d : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, 0 < z i}

/-- The closed positive orthant. -/
def closedOrthant (d : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, 0 ≤ z i}

/-- Extinction occurs when at least one coordinate vanishes. -/
def extinction (d : ℕ) : Set (Fin d → ℝ) :=
  {z | z ∈ closedOrthant d ∧ ∃ i, z i = 0}

/-- Continuous paths, including their absorbed part. -/
abbrev Path (d : ℕ) := C(ℝ≥0, Fin d → ℝ)

/-- Lebesgue measure on the open orthant, transported through its subtype inclusion. -/
noncomputable def orthantVolume (d : ℕ) : Measure (orthant d) :=
  Measure.comap Subtype.val (volume : Measure (Fin d → ℝ))

/-- Coordinate derivatives on the closed orthant; at its boundary these are one-sided. -/
noncomputable def coordinateDerivative (d : ℕ) (f : (Fin d → ℝ) → ℝ) (i : Fin d)
    (z : Fin d → ℝ) : ℝ :=
  lineDerivWithin ℝ f (closedOrthant d) z (Pi.single i 1)

/-- The drift applied to a scalar function. -/
noncomputable def driftDerivative (d : ℕ) (b : (Fin d → ℝ) → Fin d → ℝ)
    (V : (Fin d → ℝ) → ℝ) (z : Fin d → ℝ) : ℝ :=
  ∑ i, b z i * coordinateDerivative d V i z

/-- Spatial infinity within a set $s$: the filter of $\|z\|\to\infty$ with $z\in s$,
for the sup norm on `Fin d → ℝ`. The source uses the Euclidean norm, which gives
the same filter; that is not proved here. -/
def spatialInfinity (d : ℕ) (s : Set (Fin d → ℝ)) : Filter (Fin d → ℝ) :=
  Filter.comap (fun z => ‖z‖) atTop ⊓ Filter.principal s

/-- Hypothesis (H1) on the diffusion coefficients: for every $i$, $a_i$ is $C^2$
on $[0,\infty)$ (one-sided derivatives at $0$), $a_i(0)=0$, $a_i'(0)>0$,
$a_i>0$ on $(0,\infty)$, $|a_i'(s)|^2/a_i(s)+a_i''(s)$ is bounded above
for all large $s$ (a finite upper limit as $s\to\infty$), and
$\int_1^\infty a_i(s)^{-1/2}\,ds=\infty$. -/
def DiffusionHypotheses (d : ℕ) (a : Fin d → ℝ → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ 2 (a i) (Ici 0) ∧ a i 0 = 0 ∧
    0 < derivWithin (a i) (Ici 0) 0 ∧
    (∀ s, 0 < s → 0 < a i s) ∧
    (∃ M : ℝ, ∀ᶠ s in atTop,
      |derivWithin (a i) (Ici 0) s| ^ 2 / a i s +
        derivWithin (derivWithin (a i) (Ici 0)) (Ici 0) s ≤ M) ∧
    (∫⁻ s in Ici (1 : ℝ), ENNReal.ofReal ((Real.sqrt (a i s))⁻¹)) = ⊤

/-- H2: continuously differentiable drift on the closed orthant, vanishing on
each corresponding extinction face. -/
def DriftHypotheses (d : ℕ) (b : (Fin d → ℝ) → Fin d → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ 1 (fun z => b z i) (closedOrthant d)) ∧
  (∀ z ∈ closedOrthant d, ∀ i, z i = 0 → b z i = 0)

/-- Hypothesis (H3): $V$ is positive and $C^2$ on the closed orthant, and
(1) $V(z)\to\infty$ and $(b\cdot\nabla V)(z)\to-\infty$ as $\|z\|\to\infty$
in the closed orthant; (2) there is a continuous $\tilde V:[0,\infty)\to[0,\infty)$
with $\int_1^\infty e^{-\beta\tilde V(s)}/a_i(s)\,ds<\infty$ for every $\beta>0$
and every $i$, and $V(z)\ge\sum_i\tilde V(z_i)$ on the open orthant;
(3) $\big(\sum_i(|\partial_i b_i|+|a_i'b_i|/a_i+|a_i'\partial_i V|
+|a_i\partial^2_{ii}V|)\big)/(b\cdot\nabla V)\to0$ as $\|z\|\to\infty$
in the open orthant; (4) there are $C,R>0$ with
$\sum_i(a_i|\partial_i V|^2+b_i^2/a_i)\le-C\,b\cdot\nabla V$ at every point
of the open orthant with some coordinate at least $R$. Here $a_i$ and $a_i'$
are evaluated at $z_i$, $a_i'$ is the one-sided derivative on $[0,\infty)$,
and $\partial_i$ are coordinate derivatives within the closed orthant. -/
def LyapunovHypotheses (d : ℕ) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ 2 V (closedOrthant d) ∧
  (∀ z ∈ closedOrthant d, 0 < V z) ∧
  Tendsto V (spatialInfinity d (closedOrthant d)) atTop ∧
  Tendsto (driftDerivative d b V) (spatialInfinity d (closedOrthant d)) atBot ∧
  (∃ Vtilde : ℝ → ℝ, ContinuousOn Vtilde (Ici 0) ∧
    (∀ s, 0 ≤ s → 0 ≤ Vtilde s) ∧
    (∀ β : ℝ, 0 < β → ∀ i, IntegrableOn
      (fun s => Real.exp (-β * Vtilde s) / a i s) (Ici 1)) ∧
    (∀ z ∈ orthant d, (∑ i, Vtilde (z i)) ≤ V z)) ∧
  Tendsto (fun z =>
    (∑ i, (|coordinateDerivative d (fun y => b y i) i z| +
      |derivWithin (a i) (Ici 0) (z i) * b z i| / a i (z i) +
      |derivWithin (a i) (Ici 0) (z i) * coordinateDerivative d V i z| +
      |a i (z i) * coordinateDerivative d (coordinateDerivative d V i) i z|)) /
      driftDerivative d b V z) (spatialInfinity d (orthant d)) (𝓝 0) ∧
  (∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z ∈ orthant d,
    (¬ ∀ i, z i < R) →
    (∑ i, (a i (z i) * |coordinateDerivative d V i z| ^ 2 + b z i ^ 2 / a i (z i))) ≤
      -C * driftDerivative d b V z)

/-- The generator of $dZ^i=b_i(Z)\,dt+\sqrt{a_i(Z^i)}\,dW^i$ applied to $f$,
killed off the open orthant: at a point $z$ of the open orthant its value is
$\sum_i\big(b_i(z)\,\partial_i f(z)+\tfrac12 a_i(z_i)\,\partial_i\partial_i f(z)\big)$,
with coordinate derivatives within the closed orthant, and it is $0$ at every other point. -/
noncomputable def absorbedGenerator (d : ℕ) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (z : Fin d → ℝ) : ℝ :=
  (orthant d).indicator (fun y => ∑ i,
    (b y i * coordinateDerivative d f i y +
      a i (y i) * coordinateDerivative d (coordinateDerivative d f i) i y / 2)) z

/-- $P$ is the law of the diffusion $dZ^i=b_i(Z)\,dt+\sqrt{a_i(Z^i)}\,dW^i$
(independent Brownian motions) started at $x$ and absorbed at extinction, given by
its martingale problem on continuous paths: $P$ is a probability measure; almost surely
the path starts at $x$, stays in the closed orthant, and stays where it is once it is
in the extinction set; and for some filtration to which the coordinate process is adapted,
$f(\omega_t)-f(\omega_0)-\int_0^t$ `absorbedGenerator` $f(\omega_s)\,ds$ is a martingale
for every compactly supported $C^2$ function $f$ on $\mathbb R^d$.
Paths are defined for all times, so the process does not explode. -/
def IsAbsorbedDiffusionLaw (d : ℕ) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (x : orthant d) (P : Measure (Path d)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ᵐ ω ∂P, ω 0 = x.val ∧ (∀ t, ω t ∈ closedOrthant d) ∧
    ∀ s t, s ≤ t → ω s ∈ extinction d → ω t = ω s) ∧
  ∃ F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Path d)),
    Adapted F (fun t ω => ω t) ∧
    ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      Martingale (fun (t : ℝ≥0) ω => f (ω t) - f (ω 0) -
        ∫ s in (0 : ℝ)..(t : ℝ), absorbedGenerator d a b f (ω s.toNNReal)) F P

/-- First positive extinction time, with infinity when the hitting set is empty. -/
noncomputable def extinctionTime (d : ℕ) (ω : Path d) : ℝ≥0∞ :=
  sInf {t | ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) = t ∧ ω s ∈ extinction d}

open Classical in
/-- Extend evaluation into the interior by an arbitrary interior point off survival.
The extension is used only under the measure restricted to surviving paths. -/
noncomputable def interiorEvaluation (d : ℕ) (t : ℝ≥0) (ω : Path d) : orthant d :=
  if h : ω t ∈ orthant d then ⟨ω t, h⟩
  else ⟨fun _ => 1, fun _ => zero_lt_one⟩

/-- The subprobability law at time `t` before extinction, mixed over an initial law. -/
noncomputable def killedLaw (d : ℕ) (P : orthant d → Measure (Path d))
    (μ : Measure (orthant d)) (t : ℝ≥0) : Measure (orthant d) :=
  Measure.map (interiorEvaluation d t)
    ((μ.bind P).restrict {ω | ω t ∈ orthant d})

/-- The conditional expectation given survival; the denominator is the survival probability. -/
noncomputable def survivalExpectation (d : ℕ) (P : orthant d → Measure (Path d))
    (μ : Measure (orthant d)) (f : orthant d →ᵇ ℝ) (t : ℝ≥0) : ℝ :=
  (∫ y, f y ∂killedLaw d P μ t) / (killedLaw d P μ t univ).toReal

/-- A QSD is a probability law invariant under conditioning on survival, with
strictly positive survival probability at every finite time. -/
def IsQSD (d : ℕ) (P : orthant d → Measure (Path d))
    (μ : Measure (orthant d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ t : ℝ≥0, 0 < killedLaw d P μ t univ ∧
    killedLaw d P μ t = (killedLaw d P μ t univ) • μ

/-- Compact support inside the open orthant. -/
def HasCompactlySupportedLaw (d : ℕ) (μ : Measure (orthant d)) : Prop :=
  ∃ K : Set (orthant d), IsCompact K ∧ μ Kᶜ = 0

/-- The least proportion of an arbitrary positive-time unit interval lying in `K`. -/
noncomputable def unitIntervalDensity (K : Set ℝ) : ℝ :=
  ⨅ T : {T : ℝ // 0 < T}, (volume (K ∩ Ioo T.val (T.val + 1))).toReal

/-- Existence and sharp exponential convergence to a quasi-stationary distribution
for the multidimensional absorbed diffusion under H1--H3. The dimension is positive;
the measurable family of laws is specified by its global continuous absorbed martingale
problem, with covariance $\operatorname{diag}(a_i(z_i))$ and independent Brownian
driving coordinates. The global-path convention encodes the nonexplosion of
Proposition 2.1. Initial laws are probabilities on the open orthant, and "a.e."
means Lebesgue-a.e. there.

Extinction is almost surely finite from every interior point. There are a QSD $\mu_1$,
positive rates $\lambda_1,r_1$, and $0<\varepsilon_0\le r_1$, with survival probability
$e^{-\lambda_1t}$ under $\mu_1$ at every $t\ge0$. For every compactly supported initial
probability law $\mu$, survival has positive probability at every finite time, and for
every bounded continuous $f$ and $0<\varepsilon<\varepsilon_0$,
$e^{(r_1-\varepsilon)t}|\mathbb E^\mu[f(Z_t)\mid t<T_\Gamma]-\int f\,d\mu_1|\to0$.
This per-function convergence is presented as a consequence of Theorem A of the
published article, which gives convergence in total variation (hence for each bounded
continuous $f$) and also $\int e^{\beta V}\,d\mu_1<\infty$ for some $\beta>0$.

Sharpness is stated in the supplied time-set formulation: there is one bounded continuous
$f$ such that for Lebesgue-a.e. $x$ there are measurable, unbounded sets
$K_{x,\varepsilon}\subset(0,\infty)$ for $0<\varepsilon<\varepsilon_0$,
with $K_{x,\varepsilon_2}\subset K_{x,\varepsilon_1}$ whenever
$0<\varepsilon_1<\varepsilon_2<\varepsilon_0$, and
$\lim_{\varepsilon\to0^+}\inf_{T>0}|K_{x,\varepsilon}\cap(T,T+1)|=1$.
For each such $\varepsilon$, along $K_{x,\varepsilon}$ as $t\to\infty$,
$e^{(r_1+\varepsilon)t}|\mathbb E^x[f(Z_t)\mid t<T_\Gamma]-\int f\,d\mu_1|\to\infty$.

Source: Alexandru Hening, Weiwei Qi, Zhongwei Shen and Yingfei Yi,
"Quasi-stationary distributions of multi-dimensional diffusion processes",
J. Dyn. Differ. Equ. 38 (2026), 377--435, Theorem A; arXiv:2102.05785,
Theorem A, Proposition 2.1 and Sections 3--5,
https://doi.org/10.48550/arXiv.2102.05785. -/
theorem_wanted absorbedDiffusion_quasiStationary_sharpConvergence
    (d : ℕ) (hd : 0 < d) (a : Fin d → ℝ → ℝ)
    (b : (Fin d → ℝ) → Fin d → ℝ) (V : (Fin d → ℝ) → ℝ)
    (hH1 : DiffusionHypotheses d a) (hH2 : DriftHypotheses d b)
    (hH3 : LyapunovHypotheses d a b V)
    (P : orthant d → Measure (Path d)) (hPmeas : Measurable P)
    (hmodel : ∀ x, IsAbsorbedDiffusionLaw d a b x (P x)) :
    (∀ x, ∀ᵐ ω ∂P x, extinctionTime d ω < ⊤) ∧
    ∃ (μ₁ : Measure (orthant d)) (lambda₁ r₁ ε₀ : ℝ),
      IsQSD d P μ₁ ∧ 0 < lambda₁ ∧ 0 < r₁ ∧ 0 < ε₀ ∧ ε₀ ≤ r₁ ∧
      (∀ t : ℝ≥0, killedLaw d P μ₁ t univ = ENNReal.ofReal (Real.exp (-lambda₁ * t))) ∧
      (∀ (μ : Measure (orthant d)), IsProbabilityMeasure μ →
        HasCompactlySupportedLaw d μ →
        (∀ t : ℝ≥0, 0 < killedLaw d P μ t univ) ∧
        ∀ f : orthant d →ᵇ ℝ,
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          Tendsto (fun t : ℝ≥0 => Real.exp ((r₁ - ε) * t) *
            |survivalExpectation d P μ f t - ∫ y, f y ∂μ₁|) atTop (𝓝 0)) ∧
      (∃ f : orthant d →ᵇ ℝ, ∀ᵐ x ∂orthantVolume d,
        ∃ K : ℝ → Set ℝ,
          (∀ ε : ℝ, 0 < ε → ε < ε₀ → MeasurableSet (K ε) ∧ K ε ⊆ Ioi 0) ∧
          (∀ ε₁ ε₂ : ℝ, 0 < ε₁ → ε₁ < ε₂ → ε₂ < ε₀ → K ε₂ ⊆ K ε₁) ∧
          Tendsto (fun ε : ℝ => unitIntervalDensity (K ε)) (𝓝[>] 0) (𝓝 1) ∧
          (∀ ε : ℝ, 0 < ε → ε < ε₀ →
            (∀ T : ℝ, ∃ t ∈ K ε, T < t) ∧
            Tendsto (fun t : ℝ => Real.exp ((r₁ + ε) * t) *
              |survivalExpectation d P (Measure.dirac x) f t.toNNReal -
                ∫ y, f y ∂μ₁|) (atTop ⊓ Filter.principal (K ε)) atTop))

end

end WantedExt.Biology.AbsorbedDiffusionQuasiStationaryWanted
