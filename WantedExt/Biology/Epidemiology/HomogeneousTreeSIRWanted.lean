/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HomogeneousTreeSIR
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Time to infection on a regular tree and the high-degree master equation

Statement targets for Gairat and Shcherbakov, “Discrete SIR model on a homogeneous tree and its
continuous limit”, *Journal of Physics A: Mathematical and Theoretical* 55 (2022), 434004,
<https://doi.org/10.1088/1751-8121/ac9655> (locators refer to arXiv:2005.04743v5): Theorem 1
(the time to infection on the $(n+1)$-regular tree), Corollaries 1 and 3 (no recovery and
exponential recovery) and Theorem 2 (the master equation of high-degree limits). The model is
`Domains.Biology.Epidemiology.HomogeneousTreeSIR.IsGraphSIR`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HomogeneousTreeSIRWanted

open MeasureTheory Filter Set
open Domains.Biology.Epidemiology.HomogeneousTreeSIR
open scoped ENNReal Topology

/-- **Time to infection on a homogeneous tree** (Gairat and Shcherbakov, Theorem 1). Let $G$ be
a tree in which every vertex has $n+1$ neighbors, $n\ge1$. Under $P$ let the data `d` form the SIR
model on $G$ (`IsGraphSIR`): every vertex is infected at time $0$ with probability
$p\in[0,1]$, independently; an infected vertex emits germs towards each neighbor at rate
$\varepsilon_a$ at infection age $a$ until it recovers after an independent recovery time with
law $\rho$; and a susceptible vertex is infected from outside at rate $\lambda_t$. The rates are
nonnegative, bounded and measurable, and the restriction of $\rho$ to the finite times is the sum
of an absolutely continuous and a discrete law (assumptions (A1)–(A2)). Write
$f_t=e^{-\int_0^t\lambda_u\,du}$ and $\varphi_t=\mathbb E\,e^{-\int_0^{t\wedge H}\varepsilon_u\,du}$
with $H\sim\rho$. Let $x$ be a vertex with infection time $\tau$ ($\tau=0$ if $x$ is infected at
time $0$), let $y$ be a neighbor of $x$, and let $s_t$ be the probability that a germ from $y$
has not infected $x$ by time $t$ in the epidemic on the tree with $x$ removed
(`branchInfectionTime`). Then for every $t\ge0$

$$P(\tau>t)=(1-p)\,f_t\,s_t^{\,n+1}\quad\text{and}\quad
s_t=\varphi_t-(1-p)\int_0^tf_u\,s_u^{\,n}\,\varphi'_{t-u}\,du .$$

Source: Gairat and Shcherbakov, arXiv:2005.04743v5, Section 2.1 (the model, (A1)–(A2)),
Section 2.2 (equation (2), Theorem 1 and its proof, equations (5)–(10)). -/
theorem_wanted infectionTime_survival {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [G.LocallyFinite] {n : ℕ} (hn : 1 ≤ n) (hG : G.IsTree) (hreg : G.IsRegularOfDegree (n + 1))
    {P : Measure Ω} [IsProbabilityMeasure P] {d : SIRData V Ω} {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) {rate selfRate : ℝ → ℝ} (hrate : Measurable rate) (hrate₀ : ∀ t, 0 ≤ rate t)
    (hrate₁ : BddAbove (range rate)) (hself : Measurable selfRate)
    (hself₀ : ∀ t, 0 ≤ selfRate t) (hself₁ : BddAbove (range selfRate)) {ρ : Measure ℝ≥0∞}
    [IsProbabilityMeasure ρ] (hρ : IsAbsContPlusDiscrete ρ)
    (h : IsGraphSIR G P d p rate selfRate ρ) {x y : V} (hxy : G.Adj x y) :
    (∀ t : ℝ, 0 ≤ t → P.real {ω | ENNReal.ofReal t < d.infectionTime G x ω} =
      (1 - p) * noSelfInfectionProb selfRate t *
        P.real {ω | ENNReal.ofReal t < d.branchInfectionTime G y x ω} ^ (n + 1)) ∧
    ∀ t : ℝ, 0 ≤ t → SolvesIntegralEquation (noTransmissionProb rate ρ)
      (noSelfInfectionProb selfRate) n p
      (fun t => P.real {ω | ENNReal.ofReal t < d.branchInfectionTime G y x ω}) t

/-- **Exponential recovery: the integral equation as a Bernoulli equation** (Gairat and
Shcherbakov, Corollary 3). For constant rates $\varepsilon,\lambda>0$ and an
exponential recovery time of rate $\mu>0$, a function $s$ continuous on $[0,\infty)$ solves the
integral equation of `infectionTime_survival` for every $t\ge0$ if and only if $s_0=1$ and, for
every $t>0$,

$$s'_t=-(\mu+\varepsilon)s_t+\varepsilon(1-p)e^{-\lambda t}s_t^{\,n}+\mu .$$

For $p=0$ this is the source's equation (68); the source does not state the case $p\ne0$. The
deterministic part, with $\varphi_t$ replaced
by $\frac{\mu}{\mu+\varepsilon}+\frac{\varepsilon}{\mu+\varepsilon}e^{-(\mu+\varepsilon)t}$, is
`exponentialRecovery_integralEquation_iff`; this statement also needs that value of $\varphi$
for the exponential law (the source's equation (69)).

Source: Gairat and Shcherbakov, arXiv:2005.04743v5, Section 5, Corollary 3. -/
theorem_wanted exponentialRecovery_integralEquation_iff_bernoulli {ε lam μ p : ℝ} {n : ℕ}
    (hε : 0 < ε) (hlam : 0 < lam) (hμ : 0 < μ) {s : ℝ → ℝ} (hs : ContinuousOn s (Ici 0)) :
    (∀ t : ℝ, 0 ≤ t → SolvesIntegralEquation
        (noTransmissionProb (fun _ => ε) (exponentialRecoveryLaw μ))
        (noSelfInfectionProb (fun _ => lam)) n p s t) ↔
      (s 0 = 1 ∧ ∀ t : ℝ, 0 < t →
        HasDerivAt s (-(μ + ε) * s t + ε * (1 - p) * Real.exp (-lam * t) * s t ^ n + μ) t)

/-- **No recovery: the time to infection in closed form** (Gairat and Shcherbakov,
Corollary 1). On a tree in which every vertex has $n+1$ neighbors, $n\ge1$, take no initial
infection ($p=0$), no recovery ($H=\infty$) and constant rates $\varepsilon,\lambda>0$. Then for
every neighbor $y$ of a vertex $x$ and every $t\ge0$, the probability $s_t$ that a germ from $y$
has not infected $x$ by time $t$ (in the epidemic on the tree with $x$ removed) is the closed form
`noRecoveryClosedForm`, and the infection time $\tau$ of $x$ has
$P(\tau>t)=e^{-\lambda t}s_t^{\,n+1}$:

$$P(\tau>t)=e^{-\lambda t}e^{-\frac{2\varepsilon}{\lambda}(e^{-\lambda t}-1+\lambda t)}
\ (n=1),\qquad P(\tau>t)=e^{-\lambda t}\Bigl(\frac{\varepsilon(n-1)+\lambda}{\varepsilon(n-1)
e^{-\lambda t}+\lambda e^{\varepsilon(n-1)t}}\Bigr)^{\frac{n+1}{n-1}}\ (n\ge2).$$

That the closed form solves the integral equation is `noRecoveryClosedForm_integralEquation`.
For $n=1$ the source's equation (59) prints $s_t^{\,2}$ in place of $s_t$; its equation (60)
for $P(\tau>t)$ agrees with this statement.

Source: Gairat and Shcherbakov, arXiv:2005.04743v5, Section 5, Corollary 1, equations
(59)–(61). -/
theorem_wanted noRecovery_closedForm {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
    [G.LocallyFinite] {n : ℕ} (hn : 1 ≤ n) (hG : G.IsTree) (hreg : G.IsRegularOfDegree (n + 1))
    {P : Measure Ω} [IsProbabilityMeasure P] {d : SIRData V Ω} {ε lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) (h : IsGraphSIR G P d 0 (fun _ => ε) (fun _ => lam) (Measure.dirac ∞))
    {x y : V} (hxy : G.Adj x y) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | ENNReal.ofReal t < d.branchInfectionTime G y x ω} =
        noRecoveryClosedForm ε lam n t ∧
      P.real {ω | ENNReal.ofReal t < d.infectionTime G x ω} =
        Real.exp (-lam * t) * noRecoveryClosedForm ε lam n t ^ (n + 1)

/-- **The master equation of high-degree limits** (Gairat and Shcherbakov, Theorem 2). For each
$n\ge1$ let $G_n$ be a tree in which every vertex has $n+1$ neighbors, carrying the SIR model with
the same initial infection probability $p\in[0,1]$, outside-infection rate $\lambda$ and
recovery-time law $\rho$, and with transmission rate $\varepsilon_a/(n+1)$; the rates are
nonnegative, bounded and measurable, and $\rho$ is as in `infectionTime_survival`. Let
$S_{t,n}=P(\tau>t)$ for the infection time $\tau$ of a vertex $x_n$ of $G_n$ (the expected
susceptible fraction at time $t$), and let $S$ be a pointwise limit point of the sequence
$(S_{\cdot,n})$: the pointwise limit on $[0,\infty)$ of a subsequence. Then $S_0=1-p$ and, for every
$t\ge0$,

$$S_t=S_0\exp\Bigl(-\int_0^t\lambda_u\,du-\int_0^t(1-S_u)\,\gamma_{t-u}\,du\Bigr),
\qquad\gamma_t=\varepsilon_t\,P(H>t),\ H\sim\rho ;$$

for $p<1$, so that $S_0>0$, this is the source's form

$$\log\frac{S_t}{S_0}=-\int_0^t\lambda_u\,du-\int_0^t(1-S_u)\,\gamma_{t-u}\,du .$$

For $p=1$ every vertex is infected at the start, $S\equiv0$, and only the exponential form is
meaningful; the source says nothing about this case.

The infected and recovered fractions are explicit functionals of $S$ (`infectedFraction` and
`recoveredFraction`, the source's equations (45)–(46), with $\beta_t=P(H>t)$): $I_0=1-S_0$,
$R_0=0$ and, for $t>0$,

$$I_t=I_0\beta_t-\int_0^tS'_u\beta_{t-u}\,du,\qquad
R_t=I_0(1-\beta_t)-\int_0^tS'_u(1-\beta_{t-u})\,du ,$$

and for every $t\ge0$, $S_t+I_t+R_t=1$, $I_t\ge0$ and $R_t\ge0$. Here $S'$ is the derivative of $S$
almost everywhere: $S$ is absolutely continuous on every interval $[0,T]$, a conclusion derived
here from the exponential form, and given absolute continuity the identity $S+I+R=1$ is
`susceptible_add_infectedFraction_add_recoveredFraction`. The source states these functionals
and $S+I+R=1$ in its Section 3.2.3, and $I,R\ge0$ in its Section 3.2.2 (skipping the details),
under no outside infection and a positive recovery time; the functionals do not involve
$\lambda$, and they keep the source's values $I_0=1-S_0$ and $R_0=0$ at $t=0$ when $H$ has an atom
at $0$.

For constant $\varepsilon$, an exponential recovery time and $\lambda=0$,
`masterEquation_kermackMcKendrick` proves that any positive continuous solution of this equation,
with the infected fraction `kermackMcKendrickInfected` (equal to `infectedFraction` by
`infectedFraction_exponentialRecoveryLaw`) and the recovered fraction $1-S-I$, solves the
Kermack–McKendrick equations (`masterEquation_isSolution` for the system
`MathlibExt.Biology.Epidemiology.SIR.IsSolution`).

Source: Gairat and Shcherbakov, arXiv:2005.04743v5, Section 3.1, Theorem 2, equations (13)–(14),
and Sections 3.2.2–3.2.3, equations (30)–(32) and (44)–(46). -/
theorem_wanted masterEquation {V Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {G : ∀ n, SimpleGraph (V n)} [∀ n, (G n).LocallyFinite] (hG : ∀ n, 1 ≤ n → (G n).IsTree)
    (hreg : ∀ n, 1 ≤ n → (G n).IsRegularOfDegree (n + 1)) {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {d : ∀ n, SIRData (V n) (Ω n)} {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) {rate selfRate : ℝ → ℝ} (hrate : Measurable rate) (hrate₀ : ∀ t, 0 ≤ rate t)
    (hrate₁ : BddAbove (range rate)) (hself : Measurable selfRate)
    (hself₀ : ∀ t, 0 ≤ selfRate t) (hself₁ : BddAbove (range selfRate)) {ρ : Measure ℝ≥0∞}
    [IsProbabilityMeasure ρ] (hρ : IsAbsContPlusDiscrete ρ)
    (h : ∀ n, 1 ≤ n → IsGraphSIR (G n) (P n) (d n) p (fun a => rate a / (n + 1)) selfRate ρ)
    (x : ∀ n, V n) {S : ℝ → ℝ} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hS : ∀ t : ℝ, 0 ≤ t → Tendsto
      (fun k => (P (σ k)).real
        {ω | ENNReal.ofReal t < (d (σ k)).infectionTime (G (σ k)) (x (σ k)) ω})
      atTop (𝓝 (S t))) :
    S 0 = 1 - p ∧
      (∀ t : ℝ, 0 ≤ t → S t = S 0 * Real.exp (-(∫ u in (0 : ℝ)..t, selfRate u) -
        ∫ u in (0 : ℝ)..t, (1 - S u) * infectiousness rate ρ (t - u))) ∧
      (p < 1 → ∀ t : ℝ, 0 ≤ t →
        Real.log (S t / S 0) = -(∫ u in (0 : ℝ)..t, selfRate u) -
          ∫ u in (0 : ℝ)..t, (1 - S u) * infectiousness rate ρ (t - u)) ∧
      (∀ T : ℝ, 0 ≤ T → AbsolutelyContinuousOnInterval S 0 T) ∧
      ∀ t : ℝ, 0 ≤ t → S t + infectedFraction ρ S t + recoveredFraction ρ S t = 1 ∧
        0 ≤ infectedFraction ρ S t ∧ 0 ≤ recoveredFraction ρ S t

end WantedExt.Biology.Epidemiology.HomogeneousTreeSIRWanted
