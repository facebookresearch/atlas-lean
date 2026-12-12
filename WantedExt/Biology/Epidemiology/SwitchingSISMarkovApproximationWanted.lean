/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Ring

/-!
# Markov-chain approximation of optimal treatment in a switching stochastic SIS model

Tran and Yin study a normalized stochastic SIS model whose coefficients switch with a finite-state
continuous-time Markov chain. A treatment control increases the recovery rate. After using
`S + I = 1`, the infected fraction has drift `sisDrift` and infinitesimal variance `sisVariance`.
The locally consistent controlled chain has the probabilities and holding time below; its discounted
Bellman value `chainValueFunction` converges to the value `continuousValueFunction` of the
controlled switching diffusion.

The susceptible drift in this file includes `+ c I`: treated or isolated infectives return to the
susceptible class. The source's displayed susceptible equation omits this term, which would make its
claimed conservation of `S + I` false for positive constant treatment. The infected equation, the
control problem and the approximation are unchanged by restoring it.

## References

* K. Tran and G. Yin, "Optimal control and numerical methods for hybrid stochastic SIS models",
  Nonlinear Analysis: Hybrid Systems 41 (2021), 101051; arXiv:2101.03261, Sections 2--3,
  Theorems 2.1, 3.5 and 3.6, <https://doi.org/10.1016/j.nahs.2021.101051> and
  <https://doi.org/10.48550/arXiv.2101.03261>.
-/

open Filter Set
open scoped BigOperators Topology

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SwitchingSISMarkovApproximationWanted

/-- Parameters of the switching stochastic SIS model. In regime `l`, `mu l` is the demographic
turnover rate, `gamma l` the recovery rate, `contact l` the contact rate and `noise l` the intensity
of its white-noise perturbation. `generator` is the generator of the regime chain.

Source: Tran--Yin, arXiv:2101.03261, Section 2, equation (2.4). -/
structure Parameters (m : ℕ) where
  /-- Demographic turnover rate in each regime. -/
  mu : Fin m → ℝ
  /-- Recovery rate in each regime. -/
  gamma : Fin m → ℝ
  /-- Contact rate in each regime. -/
  contact : Fin m → ℝ
  /-- Noise intensity in each regime. -/
  noise : Fin m → ℝ
  /-- Generator of the continuous-time regime chain. -/
  generator : Matrix (Fin m) (Fin m) ℝ

/-- The source's assumption (A): epidemiological rates are nonnegative, off-diagonal generator
entries are nonnegative, and every row of the generator sums to zero.

Source: Tran--Yin, arXiv:2101.03261, Section 2, assumption (A). -/
def Parameters.IsAdmissible {m : ℕ} (p : Parameters m) : Prop :=
  (∀ l, 0 ≤ p.mu l ∧ 0 ≤ p.gamma l ∧ 0 ≤ p.contact l) ∧
    (∀ l l', l ≠ l' → 0 ≤ p.generator l l') ∧
      ∀ l, ∑ l', p.generator l l' = 0

/-- Susceptible drift in regime `l` under treatment `c`. The term `+ c * I` restores the
conservation law asserted in the source: treated or isolated infectives return to `S`.

Source: Tran--Yin, arXiv:2101.03261, equation (2.4), with the correction derived in the module
docstring. -/
noncomputable def susceptibleDrift {m : ℕ} (p : Parameters m) (S I : ℝ) (l : Fin m)
    (c : ℝ) : ℝ :=
  p.mu l - p.contact l * S * I + (p.gamma l + c) * I - p.mu l * S

/-- Infected drift in regime `l` under treatment `c`.

Source: Tran--Yin, arXiv:2101.03261, equation (2.4). -/
noncomputable def infectedDrift {m : ℕ} (p : Parameters m) (S I : ℝ) (l : Fin m)
    (c : ℝ) : ℝ :=
  p.contact l * S * I - (p.mu l + p.gamma l + c) * I

/-- The two corrected population drifts sum to `mu l * (1 - S - I)`. -/
theorem susceptibleDrift_add_infectedDrift {m : ℕ} (p : Parameters m) (S I : ℝ)
    (l : Fin m) (c : ℝ) :
    susceptibleDrift p S I l c + infectedDrift p S I l c = p.mu l * (1 - S - I) := by
  rw [susceptibleDrift, infectedDrift]
  ring

/-- Drift `b(i,l,c) = i * (lambda_l - mu_l - gamma_l - lambda_l * i - c)` of the
controlled switching stochastic logistic equation for the infected fraction.

Source: Tran--Yin, arXiv:2101.03261, equation (2.5) and the display following it. -/
noncomputable def sisDrift {m : ℕ} (p : Parameters m) (i : ℝ) (l : Fin m) (c : ℝ) : ℝ :=
  i * (p.contact l - p.mu l - p.gamma l - p.contact l * i - c)

/-- On the invariant hyperplane `S + I = 1`, `infectedDrift` is `sisDrift`. -/
theorem infectedDrift_one_sub {m : ℕ} (p : Parameters m) (i : ℝ) (l : Fin m)
    (c : ℝ) : infectedDrift p (1 - i) i l c = sisDrift p i l c := by
  rw [infectedDrift, sisDrift]
  ring

/-- Infinitesimal variance `a(i,l) = sigma_l^2 * i^2 * (1-i)^2` of the infected fraction.

Source: Tran--Yin, arXiv:2101.03261, equation (2.5) and the display following it. -/
noncomputable def sisVariance {m : ℕ} (p : Parameters m) (i : ℝ) (l : Fin m) : ℝ :=
  p.noise l ^ 2 * i ^ 2 * (1 - i) ^ 2

/-- Positive part `r⁺ = max r 0`. -/
noncomputable def positivePart (r : ℝ) : ℝ := max r 0

/-- Negative part `r⁻ = max (-r) 0`. -/
noncomputable def negativePart (r : ℝ) : ℝ := max (-r) 0

/-- The normalizer
`Q_h(i,l,c) = a(i,l) + h * |b(i,l,c)| - h^2 * Lambda_ll + h`.

The source's display inconsistently writes an extra control argument on `a` and omits it on `b`;
this definition follows the transition probabilities printed immediately below that display.

Source: Tran--Yin, arXiv:2101.03261, Section 3.2, equation (3.5). -/
noncomputable def chainNormalizer {m : ℕ} (p : Parameters m) (h i : ℝ) (l : Fin m)
    (c : ℝ) : ℝ :=
  sisVariance p i l + h * |sisDrift p i l c| - h ^ 2 * p.generator l l + h

/-- Holding time `Delta t^h(i,l,c) = h^2 / Q_h(i,l,c)`.

Source: Tran--Yin, arXiv:2101.03261, Section 3.2, equation (3.5). -/
noncomputable def holdingTime {m : ℕ} (p : Parameters m) (h i : ℝ) (l : Fin m)
    (c : ℝ) : ℝ :=
  h ^ 2 / chainNormalizer p h i l c

/-- Probability of the transition `(i,l) -> (i+h,l)`.

Source: Tran--Yin, arXiv:2101.03261, Section 3.2, equation (3.5). -/
noncomputable def upProbability {m : ℕ} (p : Parameters m) (h i : ℝ) (l : Fin m)
    (c : ℝ) : ℝ :=
  (sisVariance p i l / 2 + positivePart (sisDrift p i l c) * h) /
    chainNormalizer p h i l c

/-- Probability of the transition `(i,l) -> (i-h,l)`.

Source: Tran--Yin, arXiv:2101.03261, Section 3.2, equation (3.5). -/
noncomputable def downProbability {m : ℕ} (p : Parameters m) (h i : ℝ) (l : Fin m)
    (c : ℝ) : ℝ :=
  (sisVariance p i l / 2 + negativePart (sisDrift p i l c) * h) /
    chainNormalizer p h i l c

/-- Probability of a regime transition `(i,l) -> (i,l')`, for `l' != l`.

Source: Tran--Yin, arXiv:2101.03261, Section 3.2, equation (3.5). -/
noncomputable def regimeProbability {m : ℕ} (p : Parameters m) (h i : ℝ) (l l' : Fin m)
    (c : ℝ) : ℝ :=
  h ^ 2 * p.generator l l' / chainNormalizer p h i l c

/-- Probability of the artificial self-loop `(i,l) -> (i,l)`.

Source: Tran--Yin, arXiv:2101.03261, Section 3.2, equation (3.5). -/
noncomputable def stayProbability {m : ℕ} (p : Parameters m) (h i : ℝ) (l : Fin m)
    (c : ℝ) : ℝ :=
  h / chainNormalizer p h i l c

/-- A prevalence belongs to the source's mesh `S_h` when it is `k h` for a nonnegative integer
`k` satisfying `k <= 1/h`.

Source: Tran--Yin, arXiv:2101.03261, Section 3.1, the definition of `S_h`. -/
def IsGridPoint (h i : ℝ) : Prop :=
  ∃ k : ℕ, i = (k : ℝ) * h ∧ (k : ℝ) ≤ 1 / h

/-- The right-hand side of the discrete dynamic programming equation at `(i,l)` under the
one-step control `c`: discounted expected next value plus running cost over the holding time.

Source: Tran--Yin, arXiv:2101.03261, Section 3.1, the display following equation (3.3). -/
noncomputable def bellmanValue {m : ℕ} (p : Parameters m) (F : ℝ → Fin m → ℝ → ℝ)
    (delta h : ℝ) (V : ℝ → Fin m → ℝ) (i : ℝ) (l : Fin m) (c : ℝ) : ℝ :=
  Real.exp (-delta * holdingTime p h i l c) *
      (upProbability p h i l c * V (i + h) l +
        downProbability p h i l c * V (i - h) l +
        ∑ l' : Fin m, if l' = l then stayProbability p h i l c * V i l
          else regimeProbability p h i l l' c * V i l') +
    F i l c * holdingTime p h i l c

/-- `V` satisfies the dynamic programming equation of the approximating chain on `S_h`: it
vanishes once the prevalence is at or below the eradication threshold `xi`, and at every other grid
point it minimizes `bellmanValue` over `U`.

Source: Tran--Yin, arXiv:2101.03261, Section 3.1, equation (3.3) and the display following it. -/
def IsChainValue {m : ℕ} (p : Parameters m) (U : Set ℝ)
    (F : ℝ → Fin m → ℝ → ℝ) (delta xi h : ℝ) (V : ℝ → Fin m → ℝ) : Prop :=
  (∀ i l, i ≤ xi → V i l = 0) ∧
    ∀ i l, IsGridPoint h i → xi < i →
      V i l = sInf ((fun c => bellmanValue p F delta h V i l c) '' U)

/-- The continuous value function `V(i,l)`: the infimum over adapted `U`-valued treatment controls
of
`E_{i,l} integral_0^tau exp(-delta*t) * F(I(t), alpha(t), C(t)) dt`, where `tau` is the first time
`I <= xi`, the regime process has generator `p.generator`, and
`dI = sisDrift p I alpha C dt + p.noise alpha * I * (1-I) dW` with Brownian motion independent of
the regime process.

Source: Tran--Yin, arXiv:2101.03261, equations (2.6)--(2.8). -/
public def_wanted continuousValueFunction {m : ℕ} (p : Parameters m) (U : Set ℝ)
    (F : ℝ → Fin m → ℝ → ℝ) (delta xi : ℝ) : ℝ → Fin m → ℝ

/-- The discrete value function `V^h(i,l)`: the infimum over admissible adapted `U`-valued chain
controls of
`E sum_{k=0}^{eta_h-1} exp(-delta*t_k) * F(I_k^h, alpha_k^h, C_k^h) * Delta t_k^h`,
where `t_k = sum_{j<k} Delta t_j^h` and
`eta_h = inf {n >= 0 | I_n^h <= xi}`, for the controlled chain with `upProbability`,
`downProbability`, `regimeProbability`, `stayProbability` and `holdingTime`. The source's equation
(3.2) prints the inconsistent range `k = 1, ..., eta_h`; the range here matches its dynamic
programming equation and its continuous-time integral representation (3.10).

Source: Tran--Yin, arXiv:2101.03261, Section 3.1,
equations (3.2) and (3.3), corrected as above using equation (3.10). -/
public def_wanted chainValueFunction {m : ℕ} (p : Parameters m) (U : Set ℝ)
    (F : ℝ → Fin m → ℝ → ℝ) (delta xi h : ℝ) : ℝ → Fin m → ℝ

/-- **Dynamic programming equation for the approximating chain** (Tran--Yin, Section 3.1).
Under the source's assumptions, on a mesh `h = 1 / N` with `N >= 1`, the discrete value function
vanishes at or below the eradication threshold and satisfies the Bellman equation `IsChainValue`.
The reciprocal-integer mesh makes `S_h` closed under every transition allowed at its endpoints.

Source: Tran--Yin, arXiv:2101.03261, equation (3.3) and the display following it. -/
public theorem_wanted chainValueFunction_isChainValue {m : ℕ} (p : Parameters m)
    (hp : p.IsAdmissible) (U : Set ℝ) (hUcompact : IsCompact U) (hU0 : 0 ∈ U)
    (hUnonneg : U ⊆ Ici 0) (F : ℝ → Fin m → ℝ → ℝ)
    (hFcont : Continuous fun x : ℝ × (Fin m × ℝ) => F x.1 x.2.1 x.2.2)
    (hFnonneg : ∀ i l c, 0 ≤ F i l c) (hFbounded : ∃ K, ∀ i l c, |F i l c| ≤ K)
    (delta xi : ℝ) (hdelta : 0 < delta) (hxi0 : 0 < xi) (hxi1 : xi < 1)
    (N : ℕ) (hN : 0 < N) :
    IsChainValue p U F delta xi (1 / (N : ℝ))
      (❰chainValueFunction❱ p U F delta xi (1 / (N : ℝ)))

/-- **Convergence of the Markov-chain approximation** (Tran--Yin, Theorem 3.6).
Assume (A), a compact nonnegative control set containing zero, a bounded continuous nonnegative
running cost, a positive discount, and an eradication threshold below the initial prevalence.
For positive reciprocal-integer meshes `h_n -> 0` on which the fixed initial prevalence `i` is a
grid point, the value of the locally consistent controlled chain converges to the value of the
controlled switching diffusion.

This is the sequential form of the source's fixed-grid-point statement `V^h(i,l) -> V(i,l)`. The
source proves it through tightness of interpolated chains, relaxed controls and stopping times, and
identification of weak limits in Theorem 3.5. -/
public theorem_wanted tendsto_chainValue {m : ℕ} (p : Parameters m) (hp : p.IsAdmissible)
    (U : Set ℝ) (hUcompact : IsCompact U) (hU0 : 0 ∈ U) (hUnonneg : U ⊆ Ici 0)
    (F : ℝ → Fin m → ℝ → ℝ)
    (hFcont : Continuous fun x : ℝ × (Fin m × ℝ) => F x.1 x.2.1 x.2.2)
    (hFnonneg : ∀ i l c, 0 ≤ F i l c) (hFbounded : ∃ K, ∀ i l c, |F i l c| ≤ K)
    (delta xi i : ℝ) (hdelta : 0 < delta) (hxi0 : 0 < xi) (hxii : xi < i) (hi1 : i < 1)
    (l : Fin m) (h : ℕ → ℝ) (hhpos : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hreciprocal : ∀ n, ∃ N : ℕ, 0 < N ∧ h n = 1 / (N : ℝ))
    (higrid : ∀ n, IsGridPoint (h n) i) :
    Tendsto (fun n => ❰chainValueFunction❱ p U F delta xi (h n) i l) atTop
      (𝓝 (❰continuousValueFunction❱ p U F delta xi i l))

end WantedExt.Biology.Epidemiology.SwitchingSISMarkovApproximationWanted
