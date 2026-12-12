/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The SIR epidemic on a graph and its time to infection

The discrete SIR model of Gairat and Shcherbakov: every vertex of a graph is initially infected
with probability $p$ and susceptible otherwise; a vertex infected for time $a$ emits germs towards
each neighbor at rate $\varepsilon_a$ until it recovers after a random time $H$; a susceptible
vertex is also infected from outside at rate $\lambda_t$; and a susceptible vertex that receives a
germ is infected.

The model is built from independent data (`SIRData`, `IsGraphSIR`): for each vertex its initial
state, its outside-infection time (the first point of a Poisson process of rate $\lambda_t$) and
its recovery time, and for each ordered pair of neighbors $(y,x)$ the infection age at which $y$
emits its first germ towards $x$ (the first point of a Poisson process of rate $\varepsilon_a$ in
the infection age $a$). Since the germ clocks run in the infection age and every vertex is
infected at most once, the infection time of a vertex is the first-passage time
(`infectionTime`): the least, over the walks $u=x_0\sim x_1\sim\dots\sim x_k=x$, of the time at
which $u$ is infected at the start or from outside plus the delays $D_{x_ix_{i+1}}$ of the
germs along the walk, where a germ counts only if it is emitted before its sender recovers
(`transmissionDelay`).

The file also defines the quantities of the source's equation (2) and Theorem 2
(`noTransmissionProb`, `noSelfInfectionProb`, `infectiousness`) and proves the deterministic parts
of the source's Appendix:

* `exponentialRecovery_integralEquation_iff`: with constant rates and $\varphi_t =
  \mu/(\mu+\varepsilon) + \varepsilon/(\mu+\varepsilon)\,e^{-(\mu+\varepsilon)t}$ (the value for an
  exponential recovery time of rate $\mu$), a function continuous on $[0,\infty)$ solves the
  integral equation $s_t=\varphi_t-(1-p)\int_0^t f_us_u^n\varphi'_{t-u}\,du$ if and only if
  $s_0=1$ and $s'_t=-(\mu+\varepsilon)s_t+\varepsilon(1-p)e^{-\lambda t}s_t^n+\mu$ for $t>0$;
* `noTransmissionProb_dirac_top`: with no recovery, $\varphi_t=e^{-\varepsilon t}$;
* `noRecoveryClosedForm_integralEquation`: with no recovery and $p=0$, the closed form of the
  source's Corollary 1 solves the integral equation;
* `masterEquation_kermackMcKendrick`: with no outside infection and $\gamma_t=\varepsilon
  e^{-\mu t}$ (`infectiousness_exponentialRecoveryLaw`), a solution $S$ of the master equation and
  the infected fraction `kermackMcKendrickInfected` solve the Kermack–McKendrick equations
  (`masterEquation_isSolution`, in the form `MathlibExt.Biology.Epidemiology.SIR.IsSolution`).

The statements about the model's probabilities are the wanted statements of
`WantedExt.Biology.Epidemiology.HomogeneousTreeSIRWanted`.

Source: A. Gairat and V. Shcherbakov, “Discrete SIR model on a homogeneous tree and its
continuous limit”, *Journal of Physics A: Mathematical and Theoretical* 55 (2022), 434004,
<https://doi.org/10.1088/1751-8121/ac9655>; locators refer to arXiv:2005.04743v5: Section 2 (the
model, assumptions (A1)–(A2), equation (2) and Theorem 1), Section 3 (Theorem 2, Section 3.2.2)
and Section 5 (Corollaries 1 and 3).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.HomogeneousTreeSIR

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {V Ω : Type*}

/-! ### The model -/

/-- **Data of the SIR model on a graph.** For each vertex $v$: whether $v$ is infected at time
$0$, the time at which $v$ would be infected from outside (the first point of the
outside-infection Poisson process; $\infty$ if there is none) and its recovery time $H_v$ (the
time it stays infected; $\infty$ for no recovery). For each ordered pair $(y,x)$: the infection
age $D_{yx}$ at which $y$ emits its first germ towards $x$ ($\infty$ if it never does). Times
take values in $[0,\infty]$. -/
structure SIRData (V Ω : Type*) where
  /-- Whether the vertex is infected at time $0$. -/
  infectedAtStart : V → Ω → Bool
  /-- The time at which the vertex would be infected from outside. -/
  selfInfectionTime : V → Ω → ℝ≥0∞
  /-- The recovery time of the vertex, counted from its infection. -/
  recoveryTime : V → Ω → ℝ≥0∞
  /-- `germDelay y x`: the infection age at which `y` emits its first germ towards `x`. -/
  germDelay : V → V → Ω → ℝ≥0∞

namespace SIRData

/-- **Seed time of a vertex.** $0$ if the vertex is infected at time $0$, and otherwise the time
at which it would be infected from outside. -/
def seedTime (d : SIRData V Ω) (u : V) (ω : Ω) : ℝ≥0∞ :=
  if d.infectedAtStart u ω then 0 else d.selfInfectionTime u ω

/-- **Transmission delay along an ordered pair.** The time from the infection of $y$ to the
infection of $x$ by a germ from $y$: the germ delay $D_{yx}$ if $y$ emits that germ while still
infected ($D_{yx}\le H_y$), and $\infty$ otherwise. -/
def transmissionDelay (d : SIRData V Ω) (y x : V) (ω : Ω) : ℝ≥0∞ :=
  if d.germDelay y x ω ≤ d.recoveryTime y ω then d.germDelay y x ω else ∞

/-- **Delay along a walk.** The sum of the transmission delays of the ordered pairs of
consecutive vertices of the walk; $0$ for the trivial walk. -/
def walkDelay (d : SIRData V Ω) {G : SimpleGraph V} {u v : V} (w : G.Walk u v) (ω : Ω) :
    ℝ≥0∞ :=
  (w.darts.map fun e => d.transmissionDelay e.fst e.snd ω).sum

/-- **Infection time of a vertex.** The time $\tau_x$ at which $x$ is infected ($0$ if it is
infected at the start, $\infty$ if it never is): the infimum, over all vertices $u$ and walks
from $u$ to $x$ in $G$, of the seed time of $u$ plus the delay along the walk. -/
def infectionTime (d : SIRData V Ω) (G : SimpleGraph V) (x : V) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (u : V) (w : G.Walk u x), d.seedTime u ω + d.walkDelay w ω

/-- **Time of infection through a neighbor.** For neighbors $y$ and $x$, the first time at which
a germ from $y$ would infect $x$ in the epidemic on the graph with $x$ removed: the infimum, over
the walks from a vertex $u$ to $y$ that avoid $x$, of the seed time of $u$, the delay along the
walk and the transmission delay from $y$ to $x$. -/
def branchInfectionTime (d : SIRData V Ω) (G : SimpleGraph V) (y x : V) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (u : V) (w : G.Walk u y) (_ : x ∉ w.support),
    d.seedTime u ω + d.walkDelay w ω + d.transmissionDelay y x ω

/-- **The σ-algebras of the data.** Indexed by the vertices (three times: initial state,
outside-infection time, recovery time) and by the darts (ordered pairs of neighbors) of `G`:
the σ-algebra generated by the corresponding datum. -/
@[instance_reducible]
def sigmaAlgebra (d : SIRData V Ω) (G : SimpleGraph V) :
    (V ⊕ V ⊕ V) ⊕ G.Dart → MeasurableSpace Ω
  | .inl (.inl v) => MeasurableSpace.comap (d.infectedAtStart v) inferInstance
  | .inl (.inr (.inl v)) => MeasurableSpace.comap (d.selfInfectionTime v) inferInstance
  | .inl (.inr (.inr v)) => MeasurableSpace.comap (d.recoveryTime v) inferInstance
  | .inr e => MeasurableSpace.comap (d.germDelay e.fst e.snd) inferInstance

end SIRData

/-- **The SIR model on a graph.** Under the measure $P$, the data `d` form the SIR model on `G`
with initial infection probability $p$, transmission rate $\varepsilon_a$ (as a function of the
infection age $a\ge0$), outside-infection rate $\lambda_t$ and recovery-time law $\rho$:

* every datum is measurable, and the initial states, the outside-infection times, the recovery
  times and the germ delays of the ordered pairs of neighbors are all independent;
* every vertex is infected at time $0$ with probability $p$;
* every outside-infection time $O$ has $P(O>t)=e^{-\int_0^t\lambda_u\,du}$ for $t\ge0$ (the first
  point of a Poisson process of rate $\lambda$);
* every recovery time has law $\rho$ on $[0,\infty]$;
* for every ordered pair of neighbors $(y,x)$ the germ delay $D$ has
  $P(D>a)=e^{-\int_0^a\varepsilon_u\,du}$ for $a\ge0$ (the first point of a Poisson process of
  rate $\varepsilon$ in the infection age).

The predicate imposes no condition on $p$, $\varepsilon$, $\lambda$ or $\rho$. -/
structure IsGraphSIR [MeasurableSpace Ω] (G : SimpleGraph V) (P : Measure Ω) (d : SIRData V Ω)
    (p : ℝ) (rate selfRate : ℝ → ℝ) (ρ : Measure ℝ≥0∞) : Prop where
  measurable_infectedAtStart : ∀ v, Measurable (d.infectedAtStart v)
  measurable_selfInfectionTime : ∀ v, Measurable (d.selfInfectionTime v)
  measurable_recoveryTime : ∀ v, Measurable (d.recoveryTime v)
  measurable_germDelay : ∀ y x, Measurable (d.germDelay y x)
  iIndep : ProbabilityTheory.iIndep (d.sigmaAlgebra G) P
  infectedAtStart_prob : ∀ v, P.real {ω | d.infectedAtStart v ω = true} = p
  selfInfectionTime_survival : ∀ v (t : ℝ), 0 ≤ t →
    P.real {ω | ENNReal.ofReal t < d.selfInfectionTime v ω} =
      Real.exp (-∫ u in (0 : ℝ)..t, selfRate u)
  map_recoveryTime : ∀ v, P.map (d.recoveryTime v) = ρ
  germDelay_survival : ∀ y x, G.Adj y x → ∀ a : ℝ, 0 ≤ a →
    P.real {ω | ENNReal.ofReal a < d.germDelay y x ω} = Real.exp (-∫ u in (0 : ℝ)..a, rate u)

/-- **Absolutely continuous plus discrete recovery law.** The restriction of a law $\rho$ on
$[0,\infty]$ to the finite values is the sum of a measure absolutely continuous with respect to
Lebesgue measure and a measure carried by a countable set: the singular part of its image on
$\mathbb R$ is carried by a countable set. Mass at $\infty$ (no recovery) is allowed. -/
def IsAbsContPlusDiscrete (ρ : Measure ℝ≥0∞) : Prop :=
  ∃ S : Set ℝ, S.Countable ∧
    ((ρ.restrict {∞}ᶜ).map ENNReal.toReal).singularPart volume Sᶜ = 0

/-- **Exponential recovery law.** The law on $[0,\infty]$ of an exponential random variable of
rate $\mu$. -/
def exponentialRecoveryLaw (μ : ℝ) : Measure ℝ≥0∞ :=
  (expMeasure μ).map ENNReal.ofReal

/-! ### The quantities of the integral equation -/

/-- **Probability of no outside infection by time $t$.** $f_t=e^{-\int_0^t\lambda_u\,du}$ for
$t\ge0$, and $f_t=1$ for $t<0$ (the source's equation (2)). -/
def noSelfInfectionProb (selfRate : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < 0 then 1 else Real.exp (-∫ u in (0 : ℝ)..t, selfRate u)

/-- **Probability of no germ by time $t$.** For a vertex infected at time $0$ and one of its
neighbors, $\varphi_t=\mathbb E\,e^{-\int_0^{t\wedge H}\varepsilon_u\,du}$ for $t\ge0$, where $H$
has law $\rho$, and $\varphi_t=1$ for $t<0$ (the source's equation (2)). The inner integral is
$\int_0^t\mathbf 1_{\{u<H\}}\varepsilon_u\,du$. -/
def noTransmissionProb (rate : ℝ → ℝ) (ρ : Measure ℝ≥0∞) (t : ℝ) : ℝ :=
  if t < 0 then 1 else
    ∫ h, Real.exp (-∫ u in (0 : ℝ)..t, {u : ℝ | ENNReal.ofReal u < h}.indicator rate u) ∂ρ

/-- **Infectiousness.** $\gamma_t=\varepsilon_t\,P(H>t)$, where $H$ has law $\rho$ (the source's
equation (14)). -/
def infectiousness (rate : ℝ → ℝ) (ρ : Measure ℝ≥0∞) (t : ℝ) : ℝ :=
  rate t * ρ.real {h | ENNReal.ofReal t < h}

/-- **The integral equation of the time to infection.** A function $s$ solves the equation with
$\varphi$, $f$, degree parameter $n$ and initial infection probability $p$ at $t$ when

$$s_t=\varphi_t-(1-p)\int_0^t f_u\,s_u^{\,n}\,\varphi'_{t-u}\,du,$$

with $\varphi'$ the derivative of $\varphi$ (the source's equation (4)). -/
def SolvesIntegralEquation (φ f : ℝ → ℝ) (n : ℕ) (p : ℝ) (s : ℝ → ℝ) (t : ℝ) : Prop :=
  s t = φ t - (1 - p) * ∫ u in (0 : ℝ)..t, f u * s u ^ n * deriv φ (t - u)

/-- **No-germ probability for an exponential recovery time.** For an exponential recovery time
of rate $\mu$ and a constant transmission rate $\varepsilon$,
$\varphi_t=\frac{\mu}{\mu+\varepsilon}+\frac{\varepsilon}{\mu+\varepsilon}e^{-(\mu+\varepsilon)t}$
(the source's equation (69), for $t\ge0$); with $\mu=0$ and $\varepsilon\ne0$ this is
$e^{-\varepsilon t}$, the value with no recovery. -/
def expRecoveryNoTransmission (μ ε t : ℝ) : ℝ :=
  μ / (μ + ε) + ε / (μ + ε) * Real.exp (-(μ + ε) * t)

/-- **Closed form with no recovery.** For constant rates $\varepsilon,\lambda>0$, no recovery
and no initial infection, a solution of the integral equation (the source's Corollary 1,
`noRecoveryClosedForm_integralEquation`):
$s_t=\exp\bigl(-\frac{\varepsilon}{\lambda}(e^{-\lambda t}-1+\lambda t)\bigr)$ for $n=1$, and
$s_t=\Bigl(\frac{\varepsilon(n-1)+\lambda}{\varepsilon(n-1)e^{-\lambda t}
+\lambda e^{\varepsilon(n-1)t}}\Bigr)^{1/(n-1)}$ for $n\ge2$. The source prints the factor
$2\varepsilon/\lambda$ for $n=1$, which is the exponent of $s_t^{\,2}$, the factor in its
$P(\tau>t)$. -/
def noRecoveryClosedForm (ε lam : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n = 1 then Real.exp (-(ε / lam) * (Real.exp (-lam * t) - 1 + lam * t)) else
    ((ε * (n - 1) + lam) / (ε * (n - 1) * Real.exp (-lam * t) + lam * Real.exp (ε * (n - 1) * t)))
      ^ (1 / ((n : ℝ) - 1))

/-! ### Elementary facts -/

/-- **Infection by the seed.** The infection time of a vertex is at most its seed time: $0$ if
it is infected at the start, and otherwise its outside-infection time. -/
theorem SIRData.infectionTime_le_seedTime (d : SIRData V Ω) (G : SimpleGraph V) (x : V)
    (ω : Ω) : d.infectionTime G x ω ≤ d.seedTime x ω := by
  have h := iInf₂_le (f := fun (u : V) (w : G.Walk u x) => d.seedTime u ω + d.walkDelay w ω) x
    SimpleGraph.Walk.nil
  simpa [SIRData.infectionTime, SIRData.walkDelay] using h

/-- **Initially infected vertices have infection time $0$.** -/
theorem SIRData.infectionTime_eq_zero (d : SIRData V Ω) (G : SimpleGraph V) {x : V} {ω : Ω}
    (h : d.infectedAtStart x ω = true) : d.infectionTime G x ω = 0 :=
  le_antisymm ((d.infectionTime_le_seedTime G x ω).trans (by simp [SIRData.seedTime, h]))
    zero_le

/-- **Infection through a neighbor.** For neighbors $y\sim x$, the infection time of $x$ is at
most the infection time of $y$ plus the transmission delay from $y$ to $x$. -/
theorem SIRData.infectionTime_le_add (d : SIRData V Ω) {G : SimpleGraph V} {x y : V}
    (hyx : G.Adj y x) (ω : Ω) :
    d.infectionTime G x ω ≤ d.infectionTime G y ω + d.transmissionDelay y x ω := by
  simp only [SIRData.infectionTime, ENNReal.iInf_add]
  refine le_iInf₂ fun (u : V) (w : G.Walk u y) => ?_
  have h := iInf₂_le (f := fun (u : V) (w : G.Walk u x) => d.seedTime u ω + d.walkDelay w ω) u
    (w.concat hyx)
  refine h.trans (le_of_eq ?_)
  simp [SIRData.walkDelay, SimpleGraph.Walk.darts_concat, add_assoc]

/-- **No germ when there is no recovery.** With no recovery ($\rho$ the point mass at $\infty$)
and a constant transmission rate $\varepsilon$, $\varphi_t=e^{-\varepsilon t}$ for $t\ge0$. -/
theorem noTransmissionProb_dirac_top (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    noTransmissionProb (fun _ => ε) (Measure.dirac ∞) t = Real.exp (-ε * t) := by
  have hind : ({u : ℝ | ENNReal.ofReal u < ∞}.indicator fun _ => ε) = fun _ => ε := by
    ext u
    simp
  simp only [noTransmissionProb, not_lt.mpr ht, ite_false, hind, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, integral_dirac]
  ring_nf

/-- **No germ at time $0$.** For $\mu+\varepsilon\ne0$, $\varphi_0=1$. -/
theorem expRecoveryNoTransmission_zero {μ ε : ℝ} (h : μ + ε ≠ 0) :
    expRecoveryNoTransmission μ ε 0 = 1 := by
  simp only [expRecoveryNoTransmission, mul_zero, Real.exp_zero, mul_one]
  field_simp

/-- **Derivative of the no-germ probability.** For $\mu+\varepsilon\ne0$ and every $t$,
$\varphi'_t=-\varepsilon e^{-(\mu+\varepsilon)t}$. -/
theorem hasDerivAt_expRecoveryNoTransmission {μ ε : ℝ} (h : μ + ε ≠ 0) (t : ℝ) :
    HasDerivAt (expRecoveryNoTransmission μ ε) (-ε * Real.exp (-(μ + ε) * t)) t := by
  have h1 : HasDerivAt (fun t => -(μ + ε) * t) (-(μ + ε)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(μ + ε))
  have h2 := ((h1.exp).const_mul (ε / (μ + ε))).const_add (μ / (μ + ε))
  refine h2.congr_deriv ?_
  field_simp

/-- **Derivative of the no-germ probability, as a value.** For $\mu+\varepsilon\ne0$ and every
$t$, $\varphi'_t=-\varepsilon e^{-(\mu+\varepsilon)t}$. -/
theorem deriv_expRecoveryNoTransmission {μ ε : ℝ} (h : μ + ε ≠ 0) (t : ℝ) :
    deriv (expRecoveryNoTransmission μ ε) t = -ε * Real.exp (-(μ + ε) * t) :=
  (hasDerivAt_expRecoveryNoTransmission h t).deriv

/-! ### Exponential recovery: the integral equation as a Bernoulli equation -/

private theorem integral_expRecovery_kernel {μ ε lam : ℝ} {n : ℕ} (h : μ + ε ≠ 0) (s : ℝ → ℝ)
    (t : ℝ) :
    (∫ u in (0 : ℝ)..t, Real.exp (-lam * u) * s u ^ n *
        deriv (expRecoveryNoTransmission μ ε) (t - u)) =
      -ε * Real.exp (-(μ + ε) * t) *
        ∫ u in (0 : ℝ)..t, Real.exp ((μ + ε - lam) * u) * s u ^ n := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  rw [deriv_expRecoveryNoTransmission h]
  have : Real.exp (-lam * u) * Real.exp (-(μ + ε) * (t - u)) =
      Real.exp (-(μ + ε) * t) * Real.exp ((μ + ε - lam) * u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  linear_combination (-ε * s u ^ n) * this

private theorem continuousOn_kernel {c lam : ℝ} {n : ℕ} {s : ℝ → ℝ}
    (hs : ContinuousOn s (Ici 0)) :
    ContinuousOn (fun u => Real.exp ((c - lam) * u) * s u ^ n) (Ici 0) :=
  ((continuous_const.mul continuous_id).rexp.continuousOn).mul (hs.pow n)

private theorem hasDerivAt_kernel_primitive {c lam : ℝ} {n : ℕ} {s : ℝ → ℝ}
    (hs : ContinuousOn s (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, Real.exp ((c - lam) * u) * s u ^ n)
      (Real.exp ((c - lam) * t) * s t ^ n) t := by
  have hg := continuousOn_kernel (c := c) (lam := lam) (n := n) hs
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · refine (hg.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact Icc_subset_Ici_self
  · exact (hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  · exact hg.continuousAt (Ici_mem_nhds ht)

private theorem continuousOn_kernel_primitive {c lam : ℝ} {n : ℕ} {s : ℝ → ℝ}
    (hs : ContinuousOn s (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, Real.exp ((c - lam) * u) * s u ^ n) (Icc 0 t) := by
  have hg := continuousOn_kernel (c := c) (lam := lam) (n := n) hs
  rw [← uIcc_of_le ht]
  refine intervalIntegral.continuousOn_primitive_interval ?_
  rw [uIcc_of_le ht]
  exact (hg.mono Icc_subset_Ici_self).integrableOn_Icc

/-- **Exponential recovery: the integral equation is a Bernoulli equation.** Let
$\mu+\varepsilon>0$, let $\varphi_t=\frac{\mu}{\mu+\varepsilon}+\frac{\varepsilon}{\mu+\varepsilon}
e^{-(\mu+\varepsilon)t}$ (the no-germ probability for a constant transmission rate $\varepsilon$
and an exponential recovery time of rate $\mu$, or no recovery for $\mu=0$) and
$f_t=e^{-\lambda t}$. A function $s$ continuous on $[0,\infty)$ satisfies
$s_t=\varphi_t-(1-p)\int_0^tf_us_u^n\varphi'_{t-u}\,du$ for every $t\ge0$ if and only if $s_0=1$
and, for every $t>0$,

$$s'_t=-(\mu+\varepsilon)s_t+\varepsilon(1-p)e^{-\lambda t}s_t^{\,n}+\mu.$$

Source: Gairat and Shcherbakov, arXiv:2005.04743v5, Section 5, Corollary 3 (stated for $p=0$,
which proves the forward direction); the general $p$ and the converse are derived here. -/
theorem exponentialRecovery_integralEquation_iff {μ ε lam p : ℝ} {n : ℕ} (hc : 0 < μ + ε)
    {s : ℝ → ℝ} (hs : ContinuousOn s (Ici 0)) :
    (∀ t, 0 ≤ t → SolvesIntegralEquation (expRecoveryNoTransmission μ ε)
        (fun u => Real.exp (-lam * u)) n p s t) ↔
      (s 0 = 1 ∧ ∀ t, 0 < t →
        HasDerivAt s (-(μ + ε) * s t + ε * (1 - p) * Real.exp (-lam * t) * s t ^ n + μ) t) := by
  have hc0 : μ + ε ≠ 0 := hc.ne'
  have hcφ : ∀ t, (μ + ε) * expRecoveryNoTransmission μ ε t =
      μ + ε * Real.exp (-(μ + ε) * t) := by
    intro t
    simp only [expRecoveryNoTransmission]
    field_simp
  have hφc : Continuous (expRecoveryNoTransmission μ ε) := by
    unfold expRecoveryNoTransmission
    fun_prop
  set c := μ + ε with hc_def
  set φ := expRecoveryNoTransmission μ ε with hφ_def
  set A := (1 - p) * ε with hA
  set K : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, Real.exp ((c - lam) * u) * s u ^ n with hK
  -- The equation in closed form.
  have hIE : ∀ t, SolvesIntegralEquation φ (fun u => Real.exp (-lam * u)) n p s t ↔
      s t = φ t + A * Real.exp (-c * t) * K t := by
    intro t
    simp only [SolvesIntegralEquation, hφ_def, integral_expRecovery_kernel hc0, hK, hA, hc_def]
    constructor <;> intro h <;> linear_combination h
  have hφ' : ∀ t, HasDerivAt φ (-ε * Real.exp (-c * t)) t := fun t =>
    hasDerivAt_expRecoveryNoTransmission hc0 t
  have hexp : ∀ (a : ℝ) t, HasDerivAt (fun t => Real.exp (a * t)) (Real.exp (a * t) * a) t :=
    fun a t => by simpa using ((hasDerivAt_id t).const_mul a).exp
  have hK' : ∀ t, 0 < t → HasDerivAt K (Real.exp ((c - lam) * t) * s t ^ n) t := fun t ht =>
    hasDerivAt_kernel_primitive hs ht
  have hE : ∀ t, Real.exp (-c * t) * Real.exp ((c - lam) * t) = Real.exp (-lam * t) := by
    intro t
    rw [← Real.exp_add]
    ring_nf
  constructor
  · intro h
    refine ⟨?_, fun t ht => ?_⟩
    · have h0 := h 0 le_rfl
      simp only [SolvesIntegralEquation, intervalIntegral.integral_same, mul_zero, sub_zero] at h0
      rw [h0, hφ_def, expRecoveryNoTransmission_zero hc0]
    · have hsR : s t = φ t + A * Real.exp (-c * t) * K t := (hIE t).1 (h t ht.le)
      have heq : (fun t => φ t + A * Real.exp (-c * t) * K t) =ᶠ[𝓝 t] s := by
        filter_upwards [Ici_mem_nhds ht] with u hu
        exact ((hIE u).1 (h u hu)).symm
      have hR := (hφ' t).add (((hexp (-c) t).const_mul A).mul (hK' t ht))
      refine (hR.congr_of_eventuallyEq heq.symm).congr_deriv ?_
      linear_combination c * hsR + hcφ t + A * s t ^ n * hE t
  · rintro ⟨h0, hderiv⟩ t ht
    rw [hIE]
    rcases ht.eq_or_lt with rfl | ht
    · simp [hK, h0, hφ_def, expRecoveryNoTransmission_zero hc0]
    -- `w` is constant on `[0, t]`.
    set w : ℝ → ℝ := fun t => Real.exp (c * t) * (s t - φ t) - A * K t with hw
    have hw' : ∀ x ∈ Ioo 0 t, HasDerivAt w 0 x := by
      intro x hx
      have hd := (((hexp c x).mul ((hderiv x hx.1).sub (hφ' x))).sub ((hK' x hx.1).const_mul A))
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply]
      have h1 : Real.exp (c * x) * Real.exp (-lam * x) = Real.exp ((c - lam) * x) := by
        rw [← Real.exp_add]
        ring_nf
      linear_combination (-Real.exp (c * x)) * hcφ x + A * s x ^ n * h1
    have hwc : ContinuousOn w (Icc 0 t) := by
      refine ContinuousOn.sub ?_ ((continuousOn_kernel_primitive hs ht.le).const_smul A)
      exact ((continuous_const.mul continuous_id).rexp.continuousOn).mul
        ((hs.mono Icc_subset_Ici_self).sub hφc.continuousOn)
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope w (fun _ => 0) ht hwc hw'
    have hw0 : w 0 = 0 := by
      simp [hw, hK, h0, hφ_def, expRecoveryNoTransmission_zero hc0]
    have hwt : w t = 0 := by
      have : (w t - w 0) / (t - 0) = 0 := hξ.symm
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · linarith
      · exact absurd h (by linarith)
    have hpos : 0 < Real.exp (c * t) := Real.exp_pos _
    have hinv : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
      rw [← Real.exp_add]
      simp
    simp only [hw] at hwt
    linear_combination Real.exp (-c * t) * hwt - (s t - φ t) * hinv

/-! ### No recovery: the closed form -/

/-- **Changing $\varphi$ and $f$ off $[0,\infty)$.** The integral equation at $t\ge0$ only sees
$\varphi$ and $f$ on $[0,\infty)$. -/
theorem solvesIntegralEquation_congr {φ₁ φ₂ f₁ f₂ : ℝ → ℝ} {n : ℕ} {p : ℝ} {s : ℝ → ℝ} {t : ℝ}
    (hφ : ∀ u, 0 ≤ u → φ₁ u = φ₂ u) (hf : ∀ u, 0 ≤ u → f₁ u = f₂ u) (ht : 0 ≤ t) :
    SolvesIntegralEquation φ₁ f₁ n p s t ↔ SolvesIntegralEquation φ₂ f₂ n p s t := by
  have hint : (∫ u in (0 : ℝ)..t, f₁ u * s u ^ n * deriv φ₁ (t - u)) =
      ∫ u in (0 : ℝ)..t, f₂ u * s u ^ n * deriv φ₂ (t - u) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t := by
      simp [ae_iff, measure_singleton]
    filter_upwards [hne] with u hut hu
    rw [uIoc_of_le ht] at hu
    have hpos : 0 < t - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hut)
    have hderiv : deriv φ₁ (t - u) = deriv φ₂ (t - u) := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioi_mem_nhds hpos] with v hv
      exact hφ v (le_of_lt hv)
    rw [hf u hu.1.le, hderiv]
  simp only [SolvesIntegralEquation, hint, hφ t ht]

/-- **No outside infection, constant rate.** For a constant outside-infection rate $\lambda$,
$f_t=e^{-\lambda t}$ for $t\ge0$. -/
theorem noSelfInfectionProb_const (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    noSelfInfectionProb (fun _ => lam) t = Real.exp (-lam * t) := by
  simp [noSelfInfectionProb, not_lt.mpr ht, intervalIntegral.integral_const, mul_comm]

private theorem hasDerivAt_noRecoveryClosedForm_one {ε lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    HasDerivAt (noRecoveryClosedForm ε lam 1)
      (-(0 + ε) * noRecoveryClosedForm ε lam 1 t +
        ε * (1 - 0) * Real.exp (-lam * t) * noRecoveryClosedForm ε lam 1 t ^ 1 + 0) t := by
  have hin : HasDerivAt (fun t => -(ε / lam) * (Real.exp (-lam * t) - 1 + lam * t))
      (-(ε / lam) * (Real.exp (-lam * t) * -lam + lam)) t := by
    have h1 : HasDerivAt (fun t => -lam * t) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have h2 : HasDerivAt (fun t => lam * t) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    exact (((h1.exp).sub_const 1).add h2).const_mul (-(ε / lam))
  have hfun : noRecoveryClosedForm ε lam 1 =
      fun t => Real.exp (-(ε / lam) * (Real.exp (-lam * t) - 1 + lam * t)) := by
    funext t
    simp [noRecoveryClosedForm]
  rw [hfun]
  refine hin.exp.congr_deriv ?_
  field_simp
  ring

private theorem hasDerivAt_noRecoveryClosedForm {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (noRecoveryClosedForm ε lam n)
      (-(0 + ε) * noRecoveryClosedForm ε lam n t +
        ε * (1 - 0) * Real.exp (-lam * t) * noRecoveryClosedForm ε lam n t ^ n + 0) t := by
  set m : ℝ := (n : ℝ) - 1 with hm
  have hm1 : 1 ≤ m := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm0 : 0 < m := by linarith
  set B : ℝ := ε * m + lam with hB
  have hB0 : 0 < B := by positivity
  set D : ℝ → ℝ := fun t => ε * m * Real.exp (-lam * t) + lam * Real.exp (ε * m * t) with hD
  have hD0 : ∀ t, 0 < D t := fun t => by positivity
  have hfun : noRecoveryClosedForm ε lam n = fun t => (B / D t) ^ (1 / m) := by
    funext t
    have : n ≠ 1 := by omega
    simp [noRecoveryClosedForm, this, hB, hD, hm]
  have hD' : HasDerivAt D (ε * m * (Real.exp (-lam * t) * -lam) +
      lam * (Real.exp (ε * m * t) * (ε * m))) t := by
    have h1 : HasDerivAt (fun t => -lam * t) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have h2 : HasDerivAt (fun t => ε * m * t) (ε * m) t := by
      simpa using (hasDerivAt_id t).const_mul (ε * m)
    exact ((h1.exp).const_mul (ε * m)).add ((h2.exp).const_mul lam)
  have hq : HasDerivAt (fun t => B / D t)
      (-(B * (ε * m * (Real.exp (-lam * t) * -lam) + lam * (Real.exp (ε * m * t) * (ε * m)))) /
        D t ^ 2) t := by
    refine ((hasDerivAt_const t B).div hD' (hD0 t).ne').congr_deriv ?_
    ring
  have hpow := hq.rpow_const (p := 1 / m) (Or.inl (div_pos hB0 (hD0 t)).ne')
  rw [hfun]
  refine hpow.congr_deriv ?_
  have hx0 : 0 < B / D t := div_pos hB0 (hD0 t)
  have hsub : (B / D t) ^ (1 / m - 1) = (B / D t) ^ (1 / m) / (B / D t) :=
    Real.rpow_sub_one hx0.ne' _
  have hnat : ((B / D t) ^ (1 / m)) ^ n = (B / D t) ^ (1 / m) * (B / D t) := by
    have hn' : n = (n - 1) + 1 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = m := by
      rw [hm, Nat.cast_sub (by omega : 1 ≤ n)]
      simp
    rw [hn', pow_succ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, hcast,
      one_div_mul_cancel hm0.ne', Real.rpow_one, mul_comm]
  rw [hsub, hnat]
  have hDt := (hD0 t).ne'
  field_simp
  simp only [hD, hB]
  ring_nf

/-- **No recovery: the closed form solves the integral equation.** For constant rates
$\varepsilon,\lambda>0$, no recovery ($\varphi_t=e^{-\varepsilon t}$), no initial infection
($p=0$) and $n\ge1$, the closed form of `noRecoveryClosedForm` solves
$s_t=\varphi_t-\int_0^tf_us_u^n\varphi'_{t-u}\,du$ with $f_t=e^{-\lambda t}$ for every $t\ge0$.

Source: Gairat and Shcherbakov, arXiv:2005.04743v5, Section 5, Corollary 1, equation (59); for
$n=1$ the source prints the exponent of $s_t^{\,2}$. -/
theorem noRecoveryClosedForm_integralEquation {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {n : ℕ} (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    SolvesIntegralEquation (noTransmissionProb (fun _ => ε) (Measure.dirac ∞))
      (noSelfInfectionProb (fun _ => lam)) n 0 (noRecoveryClosedForm ε lam n) t := by
  rw [solvesIntegralEquation_congr (φ₂ := expRecoveryNoTransmission 0 ε)
    (f₂ := fun u => Real.exp (-lam * u)) ?_ (fun u hu => noSelfInfectionProb_const lam hu) ht]
  swap
  · intro u hu
    rw [noTransmissionProb_dirac_top ε hu]
    simp [expRecoveryNoTransmission, hε.ne']
  have hc : 0 < 0 + ε := by simpa using hε
  have hderiv : ∀ t, HasDerivAt (noRecoveryClosedForm ε lam n)
      (-(0 + ε) * noRecoveryClosedForm ε lam n t +
        ε * (1 - 0) * Real.exp (-lam * t) * noRecoveryClosedForm ε lam n t ^ n + 0) t := by
    intro t
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · exact hasDerivAt_noRecoveryClosedForm_one hlam.ne' t
    · exact hasDerivAt_noRecoveryClosedForm hε hlam h2 t
  refine (exponentialRecovery_integralEquation_iff (lam := lam) (p := 0) (n := n) hc
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)).2 ⟨?_, fun t _ => hderiv t⟩ t ht
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · simp [noRecoveryClosedForm]
  · have : n ≠ 1 := by omega
    have hden : ε * ((n : ℝ) - 1) + lam ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast h2
      nlinarith
    simp [noRecoveryClosedForm, this, div_self hden]

/-! ### The master equation and the Kermack–McKendrick equations -/

/-- **Infectiousness for an exponential recovery time.** For a constant transmission rate
$\varepsilon$ and an exponential recovery time of rate $\mu>0$, $\gamma_t=\varepsilon e^{-\mu t}$
for $t\ge0$. -/
theorem infectiousness_exponentialRecoveryLaw (ε : ℝ) {μ : ℝ} (hμ : 0 < μ) {t : ℝ} (ht : 0 ≤ t) :
    infectiousness (fun _ => ε) (exponentialRecoveryLaw μ) t = ε * Real.exp (-μ * t) := by
  have := isProbabilityMeasure_expMeasure hμ
  have hset : ENNReal.ofReal ⁻¹' {h : ℝ≥0∞ | ENNReal.ofReal t < h} = (Iic t)ᶜ := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_compl_iff, mem_Iic, not_le,
      ENNReal.ofReal_lt_ofReal_iff']
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, ht.trans_lt h⟩
  have hmeas : MeasurableSet {h : ℝ≥0∞ | ENNReal.ofReal t < h} := measurableSet_Ioi
  simp only [infectiousness, exponentialRecoveryLaw]
  rw [map_measureReal_apply ENNReal.measurable_ofReal hmeas, hset,
    probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq hμ]
  simp only [ht, ↓reduceIte]
  ring_nf

/-- **Infected fraction of the continuous SIR model with exponential recovery.** For a
susceptible fraction $S$ and recovery rate $\mu$,

$$I_t=e^{-\mu t}-S_t+\mu\int_0^tS_u\,e^{-\mu(t-u)}\,du .$$

When $S$ is differentiable this is, after an integration by parts, the source's
$I_t=I_0e^{-\mu t}-\int_0^tS'_ue^{-\mu(t-u)}\,du$ with $I_0=1-S_0$ (its equation (30) for
$\beta_t=e^{-\mu t}$); the recovered fraction is $R_t=1-S_t-I_t$. -/
def kermackMcKendrickInfected (μ : ℝ) (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-μ * t) - S t + μ * ∫ u in (0 : ℝ)..t, S u * Real.exp (-μ * (t - u))

private theorem integral_exp_kernel (μ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, g u * Real.exp (-μ * (t - u))) =
      Real.exp (-μ * t) * ∫ u in (0 : ℝ)..t, Real.exp ((μ - 0) * u) * g u := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  rw [show Real.exp (-μ * (t - u)) = Real.exp (-μ * t) * Real.exp ((μ - 0) * u) by
    rw [← Real.exp_add]; ring_nf]
  ring

private theorem mul_integral_exp (μ t : ℝ) :
    μ * ∫ u in (0 : ℝ)..t, Real.exp ((μ - 0) * u) = Real.exp (μ * t) - 1 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · rw [sub_zero, intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hμ, integral_exp]
    simp only [mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp

/-- **The master equation with exponential recovery is the Kermack–McKendrick system.** Let
$S$ be continuous and positive on $[0,\infty)$ and satisfy the master equation with no outside
infection and $\gamma_t=\varepsilon e^{-\mu t}$:

$$\log\frac{S_t}{S_0}=-\int_0^t(1-S_u)\,\varepsilon e^{-\mu(t-u)}\,du\qquad(t\ge0).$$

Then, with the infected fraction $I$ of `kermackMcKendrickInfected` and the recovered fraction
$R=1-S-I$, $S_0+I_0=1$, $R_0=0$, and for every $t\ge0$ (derivatives within $[0,\infty)$, so
right derivatives at $t=0$ and ordinary derivatives for $t>0$)

$$S'_t=-\varepsilon S_tI_t,\qquad I'_t=\varepsilon S_tI_t-\mu I_t,\qquad R'_t=\mu I_t .$$

This is the direction the source derives, from the master equation to the Kermack–McKendrick
equations; the converse and the general recovery kernels $\beta$ of the source's Section 3.2.2
are not stated here.

Source: Gairat and Shcherbakov, arXiv:2005.04743v5, Section 3.2.2, Example 2 and Remark 10,
equations (30) and (36)–(39); the proof here differentiates the closed forms of $S$ and $I$
directly. -/
theorem masterEquation_kermackMcKendrick {ε μ : ℝ} {S : ℝ → ℝ} (hS : ContinuousOn S (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < S t)
    (hmaster : ∀ t, 0 ≤ t → Real.log (S t / S 0) =
      -∫ u in (0 : ℝ)..t, (1 - S u) * (ε * Real.exp (-μ * (t - u)))) :
    S 0 + kermackMcKendrickInfected μ S 0 = 1 ∧
      1 - S 0 - kermackMcKendrickInfected μ S 0 = 0 ∧
      ∀ t, 0 ≤ t →
        HasDerivWithinAt S (-ε * S t * kermackMcKendrickInfected μ S t) (Ici 0) t ∧
        HasDerivWithinAt (kermackMcKendrickInfected μ S)
          (ε * S t * kermackMcKendrickInfected μ S t - μ * kermackMcKendrickInfected μ S t)
          (Ici 0) t ∧
        HasDerivWithinAt (fun t => 1 - S t - kermackMcKendrickInfected μ S t)
          (μ * kermackMcKendrickInfected μ S t) (Ici 0) t := by
  set I := kermackMcKendrickInfected μ S with hI
  set K₁ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, Real.exp ((μ - 0) * u) * (1 - S u) with hK₁
  set K₂ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, Real.exp ((μ - 0) * u) * S u ^ 1 with hK₂
  have hS0 : 0 < S 0 := hpos 0 le_rfl
  have hI0 : I 0 = 1 - S 0 := by simp [hI, kermackMcKendrickInfected]
  -- Closed forms of `S` and `I` on `[0, ∞)`.
  have hIeq : ∀ t, I t = Real.exp (-μ * t) - S t + μ * (Real.exp (-μ * t) * K₂ t) := by
    intro t
    simp only [hI, kermackMcKendrickInfected, hK₂, pow_one]
    rw [integral_exp_kernel μ S t]
  have hSeq : ∀ t, 0 ≤ t → S t = S 0 * Real.exp (-ε * (Real.exp (-μ * t) * K₁ t)) := by
    intro t ht
    have h := hmaster t ht
    have hint : (∫ u in (0 : ℝ)..t, (1 - S u) * (ε * Real.exp (-μ * (t - u)))) =
        ε * (Real.exp (-μ * t) * K₁ t) := by
      rw [show (fun u => (1 - S u) * (ε * Real.exp (-μ * (t - u)))) =
          fun u => ε * ((1 - S u) * Real.exp (-μ * (t - u))) by funext u; ring,
        intervalIntegral.integral_const_mul, integral_exp_kernel μ (fun u => 1 - S u) t]
    rw [hint] at h
    have := Real.exp_log (div_pos (hpos t ht) hS0)
    rw [h] at this
    field_simp at this ⊢
    linarith [this]
  -- Continuity and derivatives of the primitives.
  have hc₁ : ContinuousOn (fun u => Real.exp ((μ - 0) * u) * (1 - S u)) (Ici 0) :=
    ((continuous_const.mul continuous_id).rexp.continuousOn).mul (continuousOn_const.sub hS)
  have hK₁' : ∀ t, 0 < t → HasDerivAt K₁ (Real.exp ((μ - 0) * t) * (1 - S t)) t := by
    intro t ht
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hc₁.continuousAt (Ici_mem_nhds ht))
    · refine (hc₁.mono ?_).intervalIntegrable
      rw [uIcc_of_le ht.le]
      exact Icc_subset_Ici_self
    · exact (hc₁.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
  have hK₂' : ∀ t, 0 < t → HasDerivAt K₂ (Real.exp ((μ - 0) * t) * S t ^ 1) t := fun t ht =>
    hasDerivAt_kernel_primitive (c := μ) (lam := 0) (n := 1) hS ht
  have hsum : ∀ t, 0 ≤ t → μ * (K₁ t + K₂ t) = Real.exp (μ * t) - 1 := by
    intro t ht
    have hi₁ : IntervalIntegrable (fun u => Real.exp ((μ - 0) * u) * (1 - S u)) volume 0 t := by
      refine (hc₁.mono ?_).intervalIntegrable
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    have hi₂ : IntervalIntegrable (fun u => Real.exp ((μ - 0) * u) * S u ^ 1) volume 0 t := by
      refine ((continuousOn_kernel (c := μ) (lam := 0) (n := 1) hS).mono ?_).intervalIntegrable
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    simp only [hK₁, hK₂]
    rw [← intervalIntegral.integral_add hi₁ hi₂, ← mul_integral_exp μ t]
    congr 2
    funext u
    ring
  have hexp : ∀ (a t : ℝ), HasDerivAt (fun t => Real.exp (a * t)) (Real.exp (a * t) * a) t :=
    fun a t => by simpa using ((hasDerivAt_id t).const_mul a).exp
  have hinv : ∀ t, Real.exp (-μ * t) * Real.exp ((μ - 0) * t) = 1 := by
    intro t
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  -- The derivative of `S`.
  have hSd : ∀ t, 0 < t → HasDerivAt S (-ε * S t * I t) t := by
    intro t ht
    have heq : (fun t => S 0 * Real.exp (-ε * (Real.exp (-μ * t) * K₁ t))) =ᶠ[𝓝 t] S := by
      filter_upwards [Ici_mem_nhds ht] with u hu
      exact (hSeq u hu).symm
    have hd := (((((hexp (-μ) t).mul (hK₁' t ht)).const_mul (-ε)).exp).const_mul (S 0))
    refine (hd.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    have hSt := hSeq t ht.le
    have hs : μ * (K₁ t + K₂ t) = Real.exp ((μ - 0) * t) - 1 := by
      rw [sub_zero]
      exact hsum t ht.le
    rw [hIeq t]
    linear_combination (ε * (Real.exp (-μ * t) * -μ * K₁ t +
        Real.exp (-μ * t) * (Real.exp ((μ - 0) * t) * (1 - S t)))) * hSt +
      (ε * S t ^ 2) * hinv t + (ε * S t * Real.exp (-μ * t)) * hs
  have hfun : I = fun t => Real.exp (-μ * t) - S t + μ * (Real.exp (-μ * t) * K₂ t) :=
    funext hIeq
  have hId : ∀ t, 0 < t → HasDerivAt I (ε * S t * I t - μ * I t) t := by
    intro t ht
    rw [hfun]
    have hd := (((hexp (-μ) t).sub (hSd t ht)).add
      (((hexp (-μ) t).mul (hK₂' t ht)).const_mul μ))
    refine hd.congr_deriv ?_
    rw [hIeq t]
    linear_combination μ * S t * hinv t
  -- Right derivatives at `0`.
  have hK₁0 : HasDerivWithinAt K₁ (Real.exp ((μ - 0) * 0) * (1 - S 0)) (Ici 0) 0 := by
    refine intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0)
      IntervalIntegrable.refl ?_ ((hc₁ 0 self_mem_Ici).mono Ioi_subset_Ici_self)
    exact (hc₁.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
  have hK₂0 : HasDerivWithinAt K₂ (Real.exp ((μ - 0) * 0) * S 0 ^ 1) (Ici 0) 0 := by
    have hc₂ := continuousOn_kernel (c := μ) (lam := 0) (n := 1) hS
    refine intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0)
      IntervalIntegrable.refl ?_ ((hc₂ 0 self_mem_Ici).mono Ioi_subset_Ici_self)
    exact (hc₂.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0
  have hSd0 : HasDerivWithinAt S (-ε * S 0 * I 0) (Ici 0) 0 := by
    have hd := (((((hexp (-μ) 0).hasDerivWithinAt.mul hK₁0).const_mul (-ε)).exp).const_mul (S 0))
    refine (hd.congr (fun x hx => hSeq x hx) (hSeq 0 le_rfl)).congr_deriv ?_
    have hSt := hSeq 0 le_rfl
    have hs : μ * (K₁ 0 + K₂ 0) = Real.exp ((μ - 0) * 0) - 1 := by
      rw [sub_zero]
      exact hsum 0 le_rfl
    rw [hIeq 0]
    linear_combination (ε * (Real.exp (-μ * 0) * -μ * K₁ 0 +
        Real.exp (-μ * 0) * (Real.exp ((μ - 0) * 0) * (1 - S 0)))) * hSt +
      (ε * S 0 ^ 2) * hinv 0 + (ε * S 0 * Real.exp (-μ * 0)) * hs
  have hId0 : HasDerivWithinAt I (ε * S 0 * I 0 - μ * I 0) (Ici 0) 0 := by
    rw [hfun]
    have hd := (((hexp (-μ) 0).hasDerivWithinAt.sub hSd0).add
      (((hexp (-μ) 0).hasDerivWithinAt.mul hK₂0).const_mul μ))
    refine hd.congr_deriv ?_
    rw [hIeq 0]
    linear_combination μ * S 0 * hinv 0
  refine ⟨by rw [hI0]; ring, by rw [hI0]; ring, fun t ht => ?_⟩
  have key : HasDerivWithinAt S (-ε * S t * I t) (Ici 0) t ∧
      HasDerivWithinAt I (ε * S t * I t - μ * I t) (Ici 0) t := by
    rcases ht.eq_or_lt with rfl | ht'
    · exact ⟨hSd0, hId0⟩
    · exact ⟨(hSd t ht').hasDerivWithinAt, (hId t ht').hasDerivWithinAt⟩
  refine ⟨key.1, key.2, ?_⟩
  refine (((hasDerivWithinAt_const t (Ici 0) (1 : ℝ)).sub key.1).sub key.2).congr_deriv ?_
  ring

/-- **The master equation with exponential recovery solves the Kermack–McKendrick system.**
Under the hypotheses of `masterEquation_kermackMcKendrick`, for every $a>0$ the susceptible,
infected and recovered fractions observed from time $a$ on, $t\mapsto(S_{t+a},I_{t+a},R_{t+a})$,
solve the Kermack–McKendrick SIR system (`MathlibExt.Biology.Epidemiology.SIR.IsSolution`) with
transmission rate $\varepsilon$, removal rate $\mu$ and population size $1$. The shift is needed
because `IsSolution` asks for two-sided derivatives at every $t\ge0$, while $S$ is only
constrained on $[0,\infty)$; `masterEquation_kermackMcKendrick` gives the equations on all of
$[0,\infty)$, with right derivatives at $0$.

Source: Gairat and Shcherbakov, arXiv:2005.04743v5, Section 3.2.2, Example 2, equations
(36)–(38). -/
theorem masterEquation_isSolution {ε μ : ℝ} {S : ℝ → ℝ} (hS : ContinuousOn S (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < S t)
    (hmaster : ∀ t, 0 ≤ t → Real.log (S t / S 0) =
      -∫ u in (0 : ℝ)..t, (1 - S u) * (ε * Real.exp (-μ * (t - u))))
    {a : ℝ} (ha : 0 < a) :
    MathlibExt.Biology.Epidemiology.SIR.IsSolution ε μ 1 (fun t => S (t + a))
      (fun t => kermackMcKendrickInfected μ S (t + a))
      (fun t => 1 - S (t + a) - kermackMcKendrickInfected μ S (t + a)) := by
  have h := (masterEquation_kermackMcKendrick hS hpos hmaster).2.2
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩ <;>
    have hn : Ici (0 : ℝ) ∈ 𝓝 (t + a) := Ici_mem_nhds (by linarith)
  · refine (((h (t + a) (by linarith)).1.hasDerivAt hn).comp_add_const t a).congr_deriv ?_
    ring
  · refine (((h (t + a) (by linarith)).2.1.hasDerivAt hn).comp_add_const t a).congr_deriv ?_
    ring
  · exact ((h (t + a) (by linarith)).2.2.hasDerivAt hn).comp_add_const t a

end Domains.Biology.Epidemiology.HomogeneousTreeSIR
