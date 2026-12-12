/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace WantedExt.Biology.NonadherentBolusDosingWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

abbrev Adherence := ℤ → Bool
abbrev MemoryState (m : ℕ) := Fin (m + 1) → Bool

noncomputable def adherenceLaw (p : unitInterval) : Measure Adherence :=
  Measure.infinitePi (fun _ : ℤ => bernoulliMeasure true false p)

instance (p : unitInterval) : IsProbabilityMeasure (adherenceLaw p) := by
  unfold adherenceLaw
  infer_instance

def memoryHistory (m : ℕ) (ξ : Adherence) (n : ℤ) : MemoryState m :=
  fun j => ξ (n - (m : ℤ) + (j.val : ℤ))

def successes (m : ℕ) (x : MemoryState m) : ℕ :=
  ∑ j : Fin (m + 1), if x j then 1 else 0

noncomputable def memoryMass (p : ℝ) (m : ℕ) (x : MemoryState m) : ℝ :=
  p ^ successes m x * (1 - p) ^ (m + 1 - successes m x)

noncomputable def memoryTransition (p : ℝ) (m : ℕ)
    (x y : MemoryState m) : ℝ := by
  classical
  exact if ∀ j : Fin m, x j.succ = y j.castSucc then
    if y (Fin.last m) then p else 1 - p
  else 0

/-- Distance to the most recent success at or before `n`; `none` means there is none. -/
noncomputable def lastSuccess (ξ : Adherence) (n : ℤ) : Option ℕ := by
  classical
  exact if h : ∃ k : ℕ, ξ (n - (k : ℤ)) = true then some (Nat.find h) else none

/-- A successful dose records preceding misses; a missed dose records the negative
current run length. Without an earlier success use `0` at a success and `-1` at a miss.
This convention applies also in the deterministic worst-case supremum. -/
noncomputable def missHistory (ξ : Adherence) (n : ℤ) : ℤ :=
  if ξ n then ((lastSuccess ξ (n - 1)).getD 0 : ℤ)
  else -((lastSuccess ξ n).getD 1 : ℤ)

noncomputable def missMass (p : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then p ^ 2 * (1 - p) ^ k.toNat
  else p * (1 - p) ^ k.natAbs

def missStep (k : ℤ) (taken : Bool) : ℤ :=
  if taken then if k < 0 then -k else 0
  else if k < 0 then k - 1 else -1

noncomputable def missTransition (p : ℝ) (x y : ℤ) : ℝ :=
  (if y = missStep x true then p else 0) +
    (if y = missStep x false then 1 - p else 0)

/-- Stationary masses, stochastic rows, stationarity, and the Markov factorization
of every consecutive finite cylinder, starting at any integer time. -/
def historyChain (S : Type*) [MeasurableSpace S] (μ : Measure Adherence)
    (X : Adherence → ℤ → S) (π : S → ℝ) (P : S → S → ℝ) : Prop :=
  (∀ n : ℤ, Measurable (fun ξ => X ξ n)) ∧
  (∀ x, 0 ≤ π x) ∧ Summable π ∧ (∑' x, π x) = 1 ∧
  (∀ x y, 0 ≤ P x y) ∧
  (∀ x, Summable (P x) ∧ (∑' y, P x y) = 1) ∧
  (∀ y, Summable (fun x => π x * P x y) ∧ (∑' x, π x * P x y) = π y) ∧
  (∀ n x, μ {ξ | X ξ n = x} = ENNReal.ofReal (π x)) ∧
  (∀ (n : ℤ) (r : ℕ) (h : ℕ → S),
    μ {ξ | ∀ j ≤ r + 1, X ξ (n + (j : ℤ)) = h j} =
      μ {ξ | ∀ j ≤ r, X ξ (n + (j : ℤ)) = h j} *
        ENNReal.ofReal (P (h r) (h (r + 1))))

inductive Protocol where
  | memory (m : ℕ) (f : MemoryState m → ℝ)
  | misses (f : ℤ → ℝ)

def admissible : Protocol → Prop
  | .memory _ f => ∀ x, 0 ≤ f x
  | .misses f => ∃ B₀ B₁ : ℝ, 0 < B₀ ∧ 0 < B₁ ∧
      ∀ k : ℤ, 0 ≤ f k ∧ f k ≤ B₀ * |(k : ℝ)| + B₁

noncomputable def dose : Protocol → Adherence → ℤ → ℝ
  | .memory m f, ξ, n => f (memoryHistory m ξ n)
  | .misses f, ξ, n => f (missHistory ξ n)

def single : Protocol := .memory 0 (fun x => if x 0 then 1 else 0)

noncomputable def boost (b : ℝ) : Protocol :=
  .memory 1 (fun x => if x 1 then if x 0 then 1 else 1 + b else 0)

def triple : Protocol :=
  .memory 2 (fun x => if x 2 then if x 1 then 1 else if x 0 then 2 else 3 else 0)

def allDose : Protocol := .misses (fun k => if 0 ≤ k then (k : ℝ) + 1 else 0)

/-- The pullback amplitude of protocol `q` under the adherence record `ξ`, with per-interval
survival fraction $\alpha$: the real series
$\sum_{n \in \mathbb N} \alpha^n \operatorname{dose}(q, \xi, -n)$, the doses at times
$0, -1, -2, \dots$ weighted by $\alpha^n$. As a `tsum` it is $0$ when the series is not summable;
`nonadherent_bolus_dosing` states almost-sure summability for admissible protocols, and
`extendedExposure` keeps divergent sums. -/
noncomputable def amplitude (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ :=
  ∑' n : ℕ, α ^ n * dose q ξ (-(n : ℤ))

noncomputable def perfectAmplitude (α : ℝ) : ℝ := ∑' n : ℕ, α ^ n

noncomputable def concentration (α D F V τ a t : ℝ) : ℝ :=
  α ^ (t / τ) * (D * F / V) * a

/-- For per-interval survival fraction $\alpha$, dose size $D$, bioavailability $F$ and distribution
volume $V$, the concentration just after dose `N`:
$c_0 \alpha^N + \frac{DF}{V} \sum_{j=0}^{N} \alpha^{N-j} \operatorname{dose}(q, \xi, j)$, where the
deterministic `c₀` is the concentration immediately before the dose at time zero and
$\operatorname{dose}(q, \xi, j)$ is the amount protocol `q` gives at time `j` under the adherence
record `ξ`; the sum includes both doses zero and `N`. -/
noncomputable def postBolus (α D F V c₀ : ℝ) (q : Protocol)
    (N : ℕ) (ξ : Adherence) : ℝ :=
  c₀ * α ^ N + D * F / V *
    ∑ j ∈ Finset.range (N + 1), α ^ (N - j) * dose q ξ (j : ℤ)

noncomputable def forwardConcentration (α D F V τ c₀ : ℝ) (q : Protocol)
    (N : ℕ) (t : ℝ) (ξ : Adherence) : ℝ :=
  α ^ (t / τ) * postBolus α D F V c₀ q N ξ

noncomputable def intervalExposure (α D F V τ a : ℝ) : ℝ :=
  ∫ t in (0)..τ, concentration α D F V τ a t

noncomputable def relativeExposure (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ :=
  (1 - α) * amplitude α q ξ

noncomputable def meanExposure (μ : Measure Adherence) (α : ℝ) (q : Protocol) : ℝ :=
  ∫ ξ, relativeExposure α q ξ ∂μ

noncomputable def rmsDeviation (μ : Measure Adherence) (α : ℝ) (q : Protocol) : ℝ :=
  Real.sqrt (∫ ξ, (relativeExposure α q ξ - 1) ^ 2 ∂μ)

/-- For protocol `q` and per-interval survival fraction $\alpha$, the coefficient of variation of
the relative exposure $\operatorname{relativeExposure}(\alpha, q)$ under the adherence law `μ`:
$\sqrt{\operatorname{variance}(\operatorname{relativeExposure}(\alpha, q), \mu)}$ divided by
$\operatorname{meanExposure}(\mu, \alpha, q)$, with Mathlib's `variance` and
$\operatorname{meanExposure}(\mu, \alpha, q)$ equal to
$\int \operatorname{relativeExposure}(\alpha, q, \xi)\, d\mu(\xi)$. It is read as a coefficient of
variation only when that mean is positive. -/
noncomputable def coefficientVariation (μ : Measure Adherence) (α : ℝ)
    (q : Protocol) : ℝ :=
  Real.sqrt (variance (relativeExposure α q) μ) / meanExposure μ α q

/-- For protocol `q`, adherence record `ξ` and per-interval survival fraction $\alpha$, the relative
exposure as a series in $[0, \infty]$: the sum over $n \in \mathbb N$ of
$\operatorname{ENNReal.ofReal}((1 - \alpha) \alpha^n \operatorname{dose}(q, \xi, -n))$, each term
taken through `ENNReal.ofReal` (negative terms count as $0$); a divergent series has value $\infty$,
so divergent exposures are retained. -/
noncomputable def extendedExposure (α : ℝ) (q : Protocol) (ξ : Adherence) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((1 - α) * α ^ n * dose q ξ (-(n : ℤ)))

noncomputable def worstExposure (α : ℝ) (q : Protocol) : ℝ≥0∞ :=
  ⨆ ξ : Adherence, extendedExposure α q ξ

/-- The large-time properties of protocol `q` under the adherence law `μ`, with parameters `α`, `D`,
`F`, `V`, `kₑ`, `τ` and `c₀`: every dose $\operatorname{dose}(q, \cdot, n)$ is measurable; for
`μ`-almost every adherence record $\xi$, $\sum_n \alpha^n \operatorname{dose}(q, \xi, -n)$ is
summable; $\operatorname{amplitude}(\alpha, q)$ is almost everywhere measurable and almost surely
nonnegative, and $|\operatorname{amplitude}(\alpha, q)|^r$ is integrable for every real $r > 0$; for
every `t` with $0 \le t < \tau$,
$\operatorname{forwardConcentration}(\alpha, D, F, V, \tau, c_0, q, N, t)$ converges in distribution
as $N \to \infty$ to
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi), t)$,
and for every real $r > 0$ the `r`-th powers of the absolute values of all of them are integrable
and the integrals for the forward concentrations converge to that of the limit (convergence of
moments of laws, not $L^r$ convergence of the forward process); for every `ξ`,
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$ is
interval integrable on $[0, \tau]$,
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$
equals $\frac{DF}{V k_e} \operatorname{relativeExposure}(\alpha, q, \xi)$, and
$\operatorname{relativeExposure}(\alpha, q, \xi)$ equals $\operatorname{amplitude}(\alpha, q, \xi)$
divided by $\operatorname{perfectAmplitude}(\alpha)$,
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$
divided by
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{perfectAmplitude}(\alpha))$
and, for $0 \le t < \tau$,
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi), t)$
divided by
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{perfectAmplitude}(\alpha), t)$;
almost surely $\operatorname{extendedExposure}(\alpha, q, \xi)$ equals
$\operatorname{ENNReal.ofReal}(\operatorname{relativeExposure}(\alpha, q, \xi))$; and
$\operatorname{relativeExposure}(\alpha, q)$, $(\operatorname{relativeExposure}(\alpha, q) - 1)^2$
and $\operatorname{relativeExposure}(\alpha, q)^2$ are integrable. -/
def protocolLimit (μ : Measure Adherence) [IsProbabilityMeasure μ]
    (α D F V kₑ τ c₀ : ℝ) (q : Protocol) : Prop :=
  (∀ n : ℤ, Measurable (fun ξ => dose q ξ n)) ∧
  (∀ᵐ ξ ∂μ, Summable (fun n : ℕ => α ^ n * dose q ξ (-(n : ℤ)))) ∧
  AEMeasurable (amplitude α q) μ ∧
  (∀ᵐ ξ ∂μ, 0 ≤ amplitude α q ξ) ∧
  (∀ r : ℝ, 0 < r → Integrable (fun ξ => |amplitude α q ξ| ^ r) μ) ∧
  (∀ t ∈ Set.Ico 0 τ,
    TendstoInDistribution (fun N => forwardConcentration α D F V τ c₀ q N t)
      atTop (fun ξ => concentration α D F V τ (amplitude α q ξ) t)
      (fun _ => μ) μ ∧
    ∀ r : ℝ, 0 < r →
      (∀ N, Integrable (fun ξ => |forwardConcentration α D F V τ c₀ q N t ξ| ^ r) μ) ∧
      Integrable (fun ξ => |concentration α D F V τ (amplitude α q ξ) t| ^ r) μ ∧
      Tendsto (fun N => ∫ ξ, |forwardConcentration α D F V τ c₀ q N t ξ| ^ r ∂μ)
        atTop (𝓝 (∫ ξ, |concentration α D F V τ (amplitude α q ξ) t| ^ r ∂μ))) ∧
  (∀ ξ, IntervalIntegrable (concentration α D F V τ (amplitude α q ξ)) volume 0 τ ∧
    intervalExposure α D F V τ (amplitude α q ξ) =
      D * F / (V * kₑ) * relativeExposure α q ξ) ∧
  (∀ ξ, amplitude α q ξ / perfectAmplitude α = relativeExposure α q ξ ∧
    intervalExposure α D F V τ (amplitude α q ξ) /
      intervalExposure α D F V τ (perfectAmplitude α) = relativeExposure α q ξ ∧
    ∀ t ∈ Set.Ico 0 τ,
      concentration α D F V τ (amplitude α q ξ) t /
        concentration α D F V τ (perfectAmplitude α) t = relativeExposure α q ξ) ∧
  (∀ᵐ ξ ∂μ, extendedExposure α q ξ = ENNReal.ofReal (relativeExposure α q ξ)) ∧
  Integrable (relativeExposure α q) μ ∧
  Integrable (fun ξ => (relativeExposure α q ξ - 1) ^ 2) μ ∧
  Integrable (fun ξ => (relativeExposure α q ξ) ^ 2) μ

/-- A one-compartment first-order elimination model with periodic scheduled bolus doses and
independent Bernoulli adherence defines finite-memory and consecutive-miss dosing protocols, their
large-time random pullback concentration, and dimensionless exposure statistics relative to perfect
adherence.

**One-compartment elimination and perfect adherence.** Fix dose size $D > 0$, bioavailability
$F \in (0, 1]$, distribution volume $V > 0$, elimination rate $k_e > 0$, and dosing interval
$\tau > 0$. Define the per-interval survival fraction

$$
\alpha = e^{-k_e \tau} \in (0, 1).
$$

The impulsive one-compartment model is represented by exponential washout between scheduled boluses
and concentration jumps of $DF f_n/V$ at times $n\tau$. Fix a finite deterministic concentration
$c_0 \ge 0$ immediately before the bolus at time zero. Writing $c_N^+$ for concentration
immediately after dose $N$, the model satisfies

$$
c_0^+ = c_0 + \frac{DF}{V}f_0,\qquad
c_{N+1}^+ = \alpha c_N^+ + \frac{DF}{V}f_{N+1},
$$

and

$$
c(N\tau+t)=\alpha^{t/\tau}c_N^+,\qquad
\frac{d}{dt}c(N\tau+t)=-k_e c(N\tau+t),\qquad 0\le t<\tau.
$$

A perfectly adherent patient ($f_n \equiv 1$) approaches the periodic limit

$$
C^{\mathrm{perf}}(t) = \alpha^{t/\tau} \frac{DF}{V} A^{\mathrm{perf}}, \qquad
A^{\mathrm{perf}} = \sum_{n=0}^\infty \alpha^n = \frac{1}{1 - \alpha}, \qquad
t \in [0, \tau),
$$

with single-interval exposure

$$
\mathrm{AUC}^{\mathrm{perf}} = \int_0^\tau C^{\mathrm{perf}}(t)\,dt = \frac{DF}{V k_e}.
$$

**Adherence process and Markov history chains.** Fix adherence probability $p \in (0, 1)$, and let
$\{\xi_n\}_{n \in \mathbb{Z}}$ be i.i.d. $\mathrm{Bernoulli}(p)$ random variables ($\xi_n = 1$
with probability $p$ if the $n$th dose is taken; $\xi_n = 0$ with probability $1 - p$ if
missed). Their law is the product of Bernoulli measures on $\{0,1\}^{\mathbb Z}$. Two stationary
Markov history chains are used:

1. _Finite-memory history chain (__$m \ge 0$__)._ Set
$X_n = (\xi_{n-m}, \dots, \xi_n) \in \{0, 1\}^{m+1}$ and index states as
$x = (x_{-m}, \dots, x_0) \in \{0, 1\}^{m+1}$. The transition matrix
$P \in \mathbb{R}^{2^{m+1} \times 2^{m+1}}$ has entries $P(x, y) = p$ if $y_0 = 1$, $1 - p$
if $y_0 = 0$, whenever $(x_{-m+1}, \dots, x_0) = (y_{-m}, \dots, y_{-1})$, and $0$ otherwise.
Its stationary distribution is

$$
\pi(x) = p^{s(x)}(1 - p)^{m + 1 - s(x)}, \qquad s(x) = \sum_{j=-m}^0 x_j.
$$

A finite-memory **dosing protocol** is a map $f : \{0, 1\}^{m+1} \to [0, \infty)$, with dose
multiplier $f_n = f(X_n)$.

2. _Consecutive-miss history chain on_ _$\mathbb{Z}$__._ Define $X_n \in \mathbb{Z}$ by
$X_n = 0$ if $\xi_n = \xi_{n-1} = 1$, $X_n = k \ge 1$ if $\xi_n = 1$,
$\xi_{n-1} = \dots = \xi_{n-k} = 0$, $\xi_{n-k-1} = 1$, and $X_n = -k \le -1$ if
$\xi_n = \dots = \xi_{n-k+1} = 0$, $\xi_{n-k} = 1$. If there is no preceding success, set
$X_n=0$ at a successful dose and $X_n=-1$ at a missed dose. Almost surely every integer time has
a success at or before it. The same conventions apply to deterministic sequences in the worst-case
supremum.

Its stationary law on $\mathbb{Z}$ is $\pi(k) = p^2(1 - p)^k$ for $k \ge 0$ and
$\pi(-k) = p(1 - p)^k$ for $k \ge 1$. A linearly bounded protocol is
$f : \mathbb{Z} \to [0, \infty)$ satisfying $0 \le f(k) \le B_0 |k| + B_1$ for constants
$B_0, B_1 > 0$.

**Canonical protocols.** Each protocol sets $f_n = 0$ whenever $\xi_n = 0$, and when
$\xi_n = 1$ specifies:

- _single dose_ ($m = 0$): $f_n^{\mathrm{single}} = 1$;
- _boost_ ($m = 1$, parameter $b \ge 0$): $f_n^{\mathrm{boost}} = 1$ if $\xi_{n-1} = 1$, and
$1 + b$ if $\xi_{n-1} = 0$ (specializing to _single_ at $b = 0$, _double_ at $b = 1$,
_fractional_ at $b = \alpha$, and _$1.5$__-dose_ at $b = 1/2$);
- _triple dose_ ($m = 2$): $f_n^{\mathrm{triple}} = 1$ if $\xi_{n-1} = 1$, $2$ if
$\xi_{n-1} = 0, \xi_{n-2} = 1$, and $3$ if $\xi_{n-1} = \xi_{n-2} = 0$;
- _all dose_ (consecutive-miss chain): $f^{\mathrm{all}}(k) = k + 1$ for $k \ge 0$ and $0$ for
$k < 0$.

These canonical protocols satisfy their respective nonnegativity and boundedness conditions.

**Large-time concentration and relative exposure.** For any finite-memory or linearly bounded
protocol, the random pullback series

$$
A = \sum_{n=0}^\infty \alpha^n f(X_{-n})
$$

converges almost surely. Its real-valued definition is assigned zero on nonsummable sequences. Doses
are measurable, $A$ is almost-everywhere measurable and nonnegative, and every positive absolute
moment of $A$ is finite.

With the deterministic initialization and post-bolus convention above, the finite-horizon
concentration is

$$
c(N\tau+t)
=
\alpha^{t/\tau}
\left(
c_0\alpha^N+\frac{DF}{V}\sum_{j=0}^{N}\alpha^{N-j}f(X_j)
\right).
$$

It converges in distribution as $N\to\infty$ to $C(t) = \alpha^{t/\tau} \frac{DF}{V} A$ for
$t \in [0, \tau)$. For every real $r>0$, both finite-horizon and limiting absolute moments are
finite, and

$$
\mathbb E\!\left[|c(N\tau+t)|^r\right]
\longrightarrow
\mathbb E\!\left[|C(t)|^r\right].
$$

This is convergence of moments of the laws, not convergence in $L^r$ on the original
forward-process coupling. The limiting concentration is interval integrable, with interval exposure
$\mathrm{AUC} = \int_0^\tau C(t)\,dt$ satisfying

$$
\mathrm{AUC}=\frac{DF}{Vk_e}(1-\alpha)A.
$$

The **relative exposure** random variable is

$$
Z = \frac{\mathrm{AUC}}{\mathrm{AUC}^{\mathrm{perf}}} = \frac{C(t)}{C^{\mathrm{perf}}(t)}
= \frac{A}{A^{\mathrm{perf}}} = (1 - \alpha) A,
$$

independent of $t \in [0, \tau)$ and of $D, F, V$, with the protocol and $\alpha$ fixed. Its
mean and second moment, and the second moment of $Z-1$, are finite.

The extended sum
$Z_{\mathrm{ext}}(\xi) = \sum_{n \ge 0} (1-\alpha)\alpha^n f(X_{-n}(\xi)) \in [0, \infty]$
(`extendedExposure`) equals $Z$ almost surely. The mean, relative root-mean-square deviation,
coefficient of variation and worst-case relative exposure are the separate definitions
`meanExposure`, `rmsDeviation`, `coefficientVariation` and `worstExposure`; this declaration states
none of their values.

Sources: Elijah D. Counterman and Sean D. Lawley, "What should patients do if they
miss a dose of medication? A theoretical approach", Journal of Pharmacokinetics
and Pharmacodynamics 48 (2021), 873–892, https://doi.org/10.1007/s10928-021-09777-6;
arXiv:2102.05442, https://doi.org/10.48550/arXiv.2102.05442, Section 2.1,
Eqs. (3), (7)–(20); Section 3, Eq. (24); Section 3.5, Eqs. (32)–(33);
Appendix A.1–A.2, Eqs. (34)–(47), (59)–(62), and A.4, Eq. (69). -/
public theorem_wanted nonadherent_bolus_dosing
    (D F V kₑ τ c₀ : ℝ) (p : unitInterval)
    (hD : 0 < D) (hF : 0 < F) (hF₁ : F ≤ 1) (hV : 0 < V)
    (hkₑ : 0 < kₑ) (hτ : 0 < τ) (hc₀ : 0 ≤ c₀)
    (hp : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    let α := Real.exp (-kₑ * τ)
    let μ := adherenceLaw p
    0 < α ∧ α < 1 ∧
    HasSum (fun n : ℕ => α ^ n) (1 / (1 - α)) ∧
    perfectAmplitude α = 1 / (1 - α) ∧
    (∀ t ∈ Set.Ico 0 τ,
      concentration α D F V τ (perfectAmplitude α) t =
        α ^ (t / τ) * (D * F / V) / (1 - α) ∧
      Tendsto (fun N => forwardConcentration α D F V τ c₀ single N t (fun _ => true))
        atTop (𝓝 (concentration α D F V τ (perfectAmplitude α) t))) ∧
    IntervalIntegrable (concentration α D F V τ (perfectAmplitude α)) volume 0 τ ∧
    intervalExposure α D F V τ (perfectAmplitude α) = D * F / (V * kₑ) ∧
    iIndepFun (fun n : ℤ => fun ξ : Adherence => ξ n) μ ∧
    (∀ n : ℤ, HasLaw (fun ξ : Adherence => ξ n) (bernoulliMeasure true false p) μ) ∧
    (∀ m : ℕ, historyChain (MemoryState m) μ (memoryHistory m)
      (memoryMass (p : ℝ) m) (memoryTransition (p : ℝ) m)) ∧
    historyChain ℤ μ missHistory (missMass (p : ℝ)) (missTransition (p : ℝ)) ∧
    (∀ᵐ ξ ∂μ, ∀ n : ℤ, ∃ k : ℕ, ξ (n - (k : ℤ)) = true) ∧
    admissible single ∧ admissible triple ∧ admissible allDose ∧
    (∀ b : ℝ, 0 ≤ b → admissible (boost b)) ∧
    (∀ ξ n, dose (boost 0) ξ n = dose single ξ n) ∧
    (∀ b : ℝ, ∀ ξ n, dose (boost b) ξ n =
      if ξ n then if ξ (n - 1) then 1 else 1 + b else 0) ∧
    (∀ ξ n, dose triple ξ n =
      if ξ n then if ξ (n - 1) then 1 else if ξ (n - 2) then 2 else 3 else 0) ∧
    (∀ ξ n, dose allDose ξ n =
      if 0 ≤ missHistory ξ n then (missHistory ξ n : ℝ) + 1 else 0) ∧
    (∀ q : Protocol, ∀ ξ,
      postBolus α D F V c₀ q 0 ξ = c₀ + D * F / V * dose q ξ 0 ∧
      (∀ N, postBolus α D F V c₀ q (N + 1) ξ =
        α * postBolus α D F V c₀ q N ξ + D * F / V * dose q ξ (N + 1 : ℤ)) ∧
      ∀ N t, HasDerivAt (fun s => forwardConcentration α D F V τ c₀ q N s ξ)
        (-kₑ * forwardConcentration α D F V τ c₀ q N t ξ) t) ∧
    (∀ q : Protocol, admissible q → protocolLimit μ α D F V kₑ τ c₀ q)

end WantedExt.Biology.NonadherentBolusDosingWanted
