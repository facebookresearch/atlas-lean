/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.HeatKernel
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Matrix

/-!
# Cellular noise, feedback and switches

Formal target statements for eight theorems on feedback, noise and switching in cellular
networks:

1. **Goodwin–Griffith secant threshold and the Mallet-Paret–Smith Poincaré–Bendixson theorem:**
   the `m`-stage Goodwin repression loop has a unique positive equilibrium, which is linearly
   stable whenever the Hill coefficient is at most `sec (π / m) ^ m` (`8` for three stages); with
   equal decay rates it loses stability exactly when the loop gain exceeds that threshold, and
   then a nonconstant periodic solution exists. Every compact forward orbit of a monotone cyclic
   feedback system has an ω-limit set that is a periodic orbit or consists of equilibria and
   orbits connecting them.
2. **Lestas–Vinnicombe–Paulsson bound (open for the exact jump process):** for a molecule `X₁`
   signalling through the births of `X₂` to an arbitrary causal controller, the stationary
   normalized variance of `X₁` is at least `2 / (⟨x₁⟩ (1 + √(1 + 4 α τ₁)))`; the source derives
   this bound with a continuous stochastic differential equation for `X₁`.
3. **Paulsson's fluctuation–dissipation decomposition:** the closed-form solution of the
   two-species Lyapunov equation `M η + η Mᵀ + D = 0`, with the open-loop decomposition into
   intrinsic and time-averaged propagated noise, and its exactness for the linear two-stage
   gene-expression master equation.
4. **Berg–Purcell and Bialek–Setayeshgar chemoreception limits:** the `3 / (5 π D a c T)` relative
   variance of a perfectly monitoring sphere, and the `2 / (k₊ c (1 - n̄) T)` binding noise of a
   single two-state receptor.
5. **Barkai–Leibler robust exact adaptation:** with CheR working at saturation and CheB
   demethylating only active receptors, total methylation obeys the integral-feedback law
   `d/dt ∑ m x_m = V_R - V_B A / (K_B + A)`, so the adapted activity is `K_B V_R / (V_B - V_R)`
   for every ligand level.
6. **Derrida–Pomeau annealed approximation:** the exact one-step mismatch probability
   `2 p (1 - p) (1 - (1 - d) ^ K)` of annealed random Boolean networks, and the order–chaos
   transition of its iteration at `2 p (1 - p) K = 1`.
7. **Tyson–Novák hysteresis:** with the source's parameter values, the CycB–Cdh1 model is
   bistable exactly for cell masses between two saddle-node values near `0.11` and `0.53`, and
   monostable outside that interval.
8. **Peskin–Odell–Oster Brownian ratchets:** the mean first-passage time and velocity of the
   ideal ratchet, and the fast-diffusion force–velocity law `δ (α e^{-f δ / k_B T} - β)` of the
   polymerization ratchet with stall force `(k_B T / δ) log (α / β)`.

Sources:
- B. C. Goodwin, *Oscillatory behavior in enzymatic control processes*, Adv. Enzyme Regul. 3
  (1965), 425–438.
- J. S. Griffith, *Mathematics of cellular control processes I. Negative feedback to one gene*,
  J. Theor. Biol. 20 (1968), 202–208.
- J. J. Tyson and H. G. Othmer, *The dynamics of feedback control circuits in biochemical
  pathways*, Prog. Theor. Biol. 5 (1978), 1–62.
- C. D. Thron, *The secant condition for instability in biochemical feedback control I. The role
  of cooperativity and saturability*, Bull. Math. Biol. 53 (1991), 383–401.
- S. Hastings, J. Tyson and D. Webster, *Existence of periodic solutions for negative feedback
  cellular control systems*, J. Differential Equations 25 (1977), 39–64.
- J. Mallet-Paret and H. L. Smith, *The Poincaré–Bendixson theorem for monotone cyclic feedback
  systems*, J. Dynam. Differential Equations 2 (1990), 367–421.
- I. Lestas, G. Vinnicombe and J. Paulsson, *Fundamental limits on the suppression of molecular
  fluctuations*, Nature 467 (2010), 174–178.
- J. Paulsson, *Summing up the noise in gene networks*, Nature 427 (2004), 415–418.
- M. Thattai and A. van Oudenaarden, *Intrinsic noise in gene regulatory networks*, Proc. Natl.
  Acad. Sci. USA 98 (2001), 8614–8619.
- H. C. Berg and E. M. Purcell, *Physics of chemoreception*, Biophys. J. 20 (1977), 193–219.
- W. Bialek and S. Setayeshgar, *Physical limits to biochemical signaling*, Proc. Natl. Acad.
  Sci. USA 102 (2005), 10040–10045.
- N. Barkai and S. Leibler, *Robustness in simple biochemical networks*, Nature 387 (1997),
  913–917.
- T.-M. Yi, Y. Huang, M. I. Simon and J. Doyle, *Robust perfect adaptation in bacterial
  chemotaxis through integral feedback control*, Proc. Natl. Acad. Sci. USA 97 (2000), 4649–4653.
- S. A. Kauffman, *Metabolic stability and epigenesis in randomly constructed genetic nets*,
  J. Theor. Biol. 22 (1969), 437–467.
- B. Derrida and Y. Pomeau, *Random networks of automata: a simple annealed approximation*,
  Europhys. Lett. 1 (1986), 45–49.
- J. J. Tyson and B. Novák, *Regulation of the eukaryotic cell cycle: molecular antagonism,
  hysteresis, and irreversible transitions*, J. Theor. Biol. 210 (2001), 249–263.
- C. S. Peskin, G. M. Odell and G. F. Oster, *Cellular motions and thermal fluctuations: the
  Brownian ratchet*, Biophys. J. 65 (1993), 316–324.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.CellularNoiseFeedbackSwitchesWanted

/-! ## Linearization of vector fields -/

/-- The Jacobian matrix of a vector field `F` on `Fin k → ℝ` at `x`: the standard-basis matrix
`LinearMap.toMatrix'` of the Fréchet derivative `fderiv ℝ F x`. -/
noncomputable def fieldJacobian {k : ℕ} (F : (Fin k → ℝ) → Fin k → ℝ) (x : Fin k → ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ F x).toLinearMap

/-- A real square matrix `A` has an unstable eigenvalue: some complex eigenvalue `μ` of `A`, that
is, some `μ` in the spectrum of the complexified matrix, has positive real part. -/
def HasUnstableEigenvalue {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re

/-! ## Goodwin–Griffith secant threshold and Mallet-Paret–Smith -/

/-- The `m`-stage Goodwin cyclic repression loop with unit synthesis gains, Hill repression of
coefficient `n` and decay rates `α` (Goodwin 1965; Griffith 1968; Tyson–Othmer 1978):
`ẋ₀ = 1 / (1 + x_{m-1} ^ n) - α₀ x₀` and `ẋᵢ = x_{i-1} - αᵢ xᵢ` for `1 ≤ i < m`, with indices read
modulo `m`, so that the input of stage `i` is `x (i - 1)`. The power is `Real.rpow`; the model
lives on the open positive orthant. -/
noncomputable def goodwinField {m : ℕ} [NeZero m] (n : ℝ) (α : Fin m → ℝ) (x : Fin m → ℝ) :
    Fin m → ℝ :=
  fun i => (if i = 0 then 1 / (1 + x (i - 1) ^ n) else x (i - 1)) - α i * x i

/-- The loop gain `n y ^ n / (1 + y ^ n)` of the Goodwin loop at an equilibrium whose last stage
has level `y > 0`. At a positive equilibrium of `goodwinField n α` with last stage `y`, it equals
`|g'(y)| / ∏ i, α i` for the repression function `g y = 1 / (1 + y ^ n)`. -/
noncomputable def goodwinLoopGain (n y : ℝ) : ℝ :=
  n * y ^ n / (1 + y ^ n)

/-- The secant threshold `sec (π / m) ^ m` of an `m`-stage cyclic negative-feedback loop
(Tyson–Othmer 1978); it equals `8` for `m = 3`. -/
noncomputable def secantThreshold (m : ℕ) : ℝ :=
  (Real.cos (Real.pi / m))⁻¹ ^ m

/-- **Griffith's secant threshold for the Goodwin oscillator** (Griffith 1968; Tyson–Othmer
1978; Thron 1991; Hastings–Tyson–Webster 1977). Let `m ≥ 3` and `n > 0`, and write
`S = secantThreshold m = sec (π / m) ^ m` (`S = 8` for the three-stage loop). Then:

1. for all positive decay rates `α`, `goodwinField n α` has exactly one equilibrium in the open
   positive orthant; at every positive equilibrium the field is differentiable, and if `n ≤ S`
   its Jacobian is Hurwitz (Griffith's bound: no Hopf instability for `n ≤ 8` when `m = 3`,
   whatever the decay rates);
2. for equal decay rates `α i = a > 0` and every positive equilibrium `x`, with loop gain
   `G = goodwinLoopGain n (x (0 - 1))`: the Jacobian at `x` is Hurwitz if and only if `G < S`;
   it has an eigenvalue with positive real part if and only if `S < G`; and if `S < G` there is
   a nonconstant periodic solution `p` of some period `T > 0` that stays in the open positive
   orthant (Hastings–Tyson–Webster 1977);
3. if `S < n`, there is `a₀ > 0` such that for all equal decay rates `a ∈ (0, a₀)` the Jacobian
   at the positive equilibrium has an eigenvalue with positive real part. With part 1, the
   threshold `n > S` is sharp. -/
theorem_wanted goodwin_griffith_secant_threshold {m : ℕ} [NeZero m] (hm : 3 ≤ m) (n : ℝ)
    (hn : 0 < n) :
    (∀ α : Fin m → ℝ, (∀ i, 0 < α i) →
      (∃! x : Fin m → ℝ, (∀ i, 0 < x i) ∧ goodwinField n α x = 0) ∧
      ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → goodwinField n α x = 0 →
        DifferentiableAt ℝ (goodwinField n α) x ∧
        (n ≤ secantThreshold m → (fieldJacobian (goodwinField n α) x).IsHurwitz)) ∧
    (∀ a : ℝ, 0 < a → ∀ x : Fin m → ℝ, (∀ i, 0 < x i) →
      goodwinField n (fun _ => a) x = 0 →
      ((fieldJacobian (goodwinField n (fun _ => a)) x).IsHurwitz ↔
          goodwinLoopGain n (x (0 - 1)) < secantThreshold m) ∧
      (HasUnstableEigenvalue (fieldJacobian (goodwinField n (fun _ => a)) x) ↔
          secantThreshold m < goodwinLoopGain n (x (0 - 1))) ∧
      (secantThreshold m < goodwinLoopGain n (x (0 - 1)) →
        ∃ p : ℝ → Fin m → ℝ, ∃ T : ℝ, 0 < T ∧
          (∀ t, HasDerivAt p (goodwinField n (fun _ => a) (p t)) t) ∧
          (∀ t, p (t + T) = p t) ∧ (∀ t i, 0 < p t i) ∧ ∃ t, p t ≠ p 0)) ∧
    (secantThreshold m < n → ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
      ∀ x : Fin m → ℝ, (∀ i, 0 < x i) → goodwinField n (fun _ => a) x = 0 →
        HasUnstableEigenvalue (fieldJacobian (goodwinField n (fun _ => a)) x))

/-- A cyclic feedback vector field on `Fin m → ℝ` (Mallet-Paret–Smith 1990): component `i` is
`f i (x i) (x (i - 1))`, so it depends only on its own coordinate and on the cyclically preceding
one. -/
def cyclicFeedbackField {m : ℕ} [NeZero m] (f : Fin m → ℝ → ℝ → ℝ) (x : Fin m → ℝ) :
    Fin m → ℝ :=
  fun i => f i (x i) (x (i - 1))

/-- **Poincaré–Bendixson theorem for monotone cyclic feedback systems** (Mallet-Paret–Smith 1990).
Let `O ⊆ ℝ^m` be open and convex, and let `F = cyclicFeedbackField f` be `C¹` on `O` with
monotone feedback: for each `i`, the partial derivative `∂f_i/∂x_{i-1}` (taken as `deriv` in the
second argument) is positive at every point of `O` or negative at every point of `O`; this is the
source's condition `δ_i ∂f_i/∂x_{i-1} > 0` with signs `δ_i ∈ {1, -1}`. Let `x` solve `ẋ = F x`
for `t > 0` with `x t` in a compact set `K ⊆ O` for all `t > 0`, and let
`ω(x) = {y | MapClusterPt y atTop x}` be its ω-limit set. Then either

1. `ω(x)` is a single nonconstant periodic orbit: the range of a solution `p` of `ṗ = F p` on all
   of `ℝ` with a period `T > 0` and `p t ≠ p 0` for some `t`; or
2. every solution `y` of `ẏ = F y` on all of `ℝ` that stays in `ω(x)` has all of its forward and
   backward limit points (`MapClusterPt` at `atTop` and `atBot`) among the equilibria of `F`, so
   that `ω(x)` consists of equilibria and orbits connecting them.

In particular, bounded solutions of monotone cyclic feedback systems are never chaotic, in any
dimension `m`. -/
theorem_wanted mallet_paret_smith_poincare_bendixson {m : ℕ} [NeZero m]
    (f : Fin m → ℝ → ℝ → ℝ) (O : Set (Fin m → ℝ)) (hO : IsOpen O) (hOc : Convex ℝ O)
    (hf : ContDiffOn ℝ 1 (cyclicFeedbackField f) O)
    (hmono : ∀ i, (∀ x ∈ O, 0 < deriv (fun s => f i (x i) s) (x (i - 1))) ∨
      ∀ x ∈ O, deriv (fun s => f i (x i) s) (x (i - 1)) < 0)
    (x : ℝ → Fin m → ℝ) (hx : ∀ t, 0 < t → HasDerivAt x (cyclicFeedbackField f (x t)) t)
    (K : Set (Fin m → ℝ)) (hK : IsCompact K) (hKO : K ⊆ O) (hxK : ∀ t, 0 < t → x t ∈ K) :
    (∃ p : ℝ → Fin m → ℝ, ∃ T : ℝ, 0 < T ∧
        (∀ t, HasDerivAt p (cyclicFeedbackField f (p t)) t) ∧ (∀ t, p (t + T) = p t) ∧
        (∃ t, p t ≠ p 0) ∧ {y | MapClusterPt y atTop x} = Set.range p) ∨
      ∀ y : ℝ → Fin m → ℝ, (∀ t, HasDerivAt y (cyclicFeedbackField f (y t)) t) →
        (∀ t, MapClusterPt (y t) atTop x) →
        ∀ z, (MapClusterPt z atTop y ∨ MapClusterPt z atBot y) → cyclicFeedbackField f z = 0

/-! ## Lestas–Vinnicombe–Paulsson fluctuation bound -/

/-- A counting path on the real line: integer valued, normalized by `N 0 = 0`, nondecreasing and
right-continuous (constant on some `[t, t + ε)` for every `t`). For `s ≤ t`, `N t - N s` counts
the events in `(s, t]`. -/
def IsCountingPath (N : ℝ → ℤ) : Prop :=
  N 0 = 0 ∧ Monotone N ∧ ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ico t (t + ε), N s = N t

/-- The counting process `N` has `ℱ`-intensity `rate` under `P`: `N` and `rate` are adapted to
`ℱ`, `rate` is jointly measurable and nonnegative, and for all `s ≤ t` the increment `N t - N s`
and the compensator increment `∫ r in s..t, rate r` are integrable and have equal integrals over
every `ℱ s`-measurable event; that is, `N - ∫ rate` is an `ℱ`-martingale. -/
def HasIntensity {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (N : ℝ → Ω → ℤ) (rate : ℝ → Ω → ℝ) : Prop :=
  (∀ t, Measurable[ℱ t] (N t)) ∧ (∀ t, Measurable[ℱ t] (rate t)) ∧
    Measurable (Function.uncurry rate) ∧ (∀ t ω, 0 ≤ rate t ω) ∧
    ∀ s t, s ≤ t →
      Integrable (fun ω => ((N t ω - N s ω : ℤ) : ℝ)) P ∧
      Integrable (fun ω => ∫ r in s..t, rate r ω) P ∧
      ∀ A, MeasurableSet[ℱ s] A →
        ∫ ω in A, ((N t ω - N s ω : ℤ) : ℝ) ∂P = ∫ ω in A, (∫ r in s..t, rate r ω) ∂P

/-- The Lestas–Vinnicombe–Paulsson signalling-feedback scheme (Lestas–Vinnicombe–Paulsson 2010,
reaction scheme (1)) on the whole time line. The copy number `x₁` of species `X₁` changes only by
the births `B₁` and deaths `D₁`; `B₂` counts the births of the signal `X₂`. Along every sample
path `B₁`, `D₁` and `B₂` are counting paths with jumps of size one and no two jumps at the same
time (the total count rises by at most one at any instant), and `x₁ t - x₁ s` equals the births
minus the deaths in `(s, t]`. With respect to the filtration `ℱ`, to which `x₁` is adapted:

* `X₁` is born with the intensity `u`, the control signal, which at each time `t` is measurable
  with respect to the birth history `σ(B₂ s : s ≤ t)` of `X₂`: an arbitrary causal functional of
  the `X₂` birth history (in scheme (1) `X₂` is not degraded, so its level changes only at these
  births);
* each `X₁` molecule dies at rate `1 / τ₁`, so deaths have intensity `x₁ / τ₁`;
* `X₂` is born with intensity `α x₁`, the signalling step `x₂ → x₂ + 1` at rate `α x₁`. -/
def IsSignalingFeedbackSystem {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℝ mΩ) (τ₁ α : ℝ) (x₁ : ℝ → Ω → ℕ) (B₁ D₁ B₂ : ℝ → Ω → ℤ)
    (u : ℝ → Ω → ℝ) : Prop :=
  (∀ ω, IsCountingPath (fun t => B₁ t ω) ∧ IsCountingPath (fun t => D₁ t ω) ∧
      IsCountingPath (fun t => B₂ t ω)) ∧
    (∀ ω t, ∃ ε > 0, ∀ s ∈ Set.Ioo (t - ε) t,
      B₁ t ω + D₁ t ω + B₂ t ω ≤ B₁ s ω + D₁ s ω + B₂ s ω + 1) ∧
    (∀ ω s t, (x₁ t ω : ℤ) - (x₁ s ω : ℤ) = (B₁ t ω - B₁ s ω) - (D₁ t ω - D₁ s ω)) ∧
    (∀ t, Measurable[ℱ t] (x₁ t)) ∧
    HasIntensity P ℱ B₁ u ∧
    HasIntensity P ℱ D₁ (fun t ω => (x₁ t ω : ℝ) / τ₁) ∧
    HasIntensity P ℱ B₂ (fun t ω => α * (x₁ t ω : ℝ)) ∧
    ∀ t, Measurable[⨆ s ≤ t, MeasurableSpace.comap (B₂ s) (inferInstance : MeasurableSpace ℤ)]
      (u t)

/-- **Lestas–Vinnicombe–Paulsson bound for the exact jump process** (open target; reaction scheme
(1) and the bound of Eq. (2) of Lestas–Vinnicombe–Paulsson 2010). Let `x₁, B₁, D₁, B₂, u` form an
`IsSignalingFeedbackSystem` with `X₁` lifetime `τ₁ > 0` and signalling rate constant `α ≥ 0`. Let
the system be stationary: for every shift `h`, the joint law of the paths
`t ↦ (x₁ (t + h), B₂ (t + h) - B₂ h, u (t + h))` equals that of `t ↦ (x₁ t, B₂ t, u t)`. Let
`x₁ 0` have a finite second moment and positive mean `⟨x₁⟩`. Then, for every controller `u`
measurable with respect to the birth history of `X₂`,

  `Var(x₁) / ⟨x₁⟩ ^ 2 ≥ 2 / (⟨x₁⟩ (1 + √(1 + 4 α τ₁)))`.

The right side is the bound of Eq. (2), `(2 / N₁) / (1 + √(1 + 4 N₂ / N₁))`, with `N₁ = ⟨x₁⟩` and
`N₂ = α ⟨x₁⟩ τ₁` the mean numbers of `X₁` and `X₂` births per `X₁` lifetime. For `N₂ ≫ N₁` it
behaves like `1 / √(N₁ N₂)`: the relative standard deviation could then fall at most with the
quartic root of the number of signalling events.

Status (Lestas–Vinnicombe–Paulsson 2010): the paper derives Eq. (2) from the capacity of the
Poisson channel from `X₁` to `X₂` with the `X₁` dynamics described by a continuous stochastic
differential equation, keeping the signalling and control events discrete (Box 1 and
Supplementary Information). It gives no proof for the exact jump process stated here, so this
statement is an open target, not the paper's proved result.

The hypotheses `α ≥ 0` and `⟨x₁⟩ > 0` are retained from the biological setting: a nonnegative
`X₂` birth intensity `α x₁` with `α < 0` forces `x₁ = 0`, and when `⟨x₁⟩ = 0` both sides are `0`
under Lean's division by zero. -/
theorem_wanted lestas_vinnicombe_paulsson_bound_jump_process {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ mΩ) (τ₁ α : ℝ) (hτ₁ : 0 < τ₁)
    (_hα : 0 ≤ α) (x₁ : ℝ → Ω → ℕ) (B₁ D₁ B₂ : ℝ → Ω → ℤ) (u : ℝ → Ω → ℝ)
    (hsys : IsSignalingFeedbackSystem P ℱ τ₁ α x₁ B₁ D₁ B₂ u)
    (hstat : ∀ h : ℝ, P.map (fun ω t => (x₁ (t + h) ω, B₂ (t + h) ω - B₂ h ω, u (t + h) ω)) =
      P.map (fun ω t => (x₁ t ω, B₂ t ω, u t ω)))
    (hsq : Integrable (fun ω => (x₁ 0 ω : ℝ) ^ 2) P)
    (_hmean : 0 < ∫ ω, (x₁ 0 ω : ℝ) ∂P) :
    2 / ((∫ ω, (x₁ 0 ω : ℝ) ∂P) * (1 + Real.sqrt (1 + 4 * α * τ₁))) ≤
      variance (fun ω => (x₁ 0 ω : ℝ)) P / (∫ ω, (x₁ 0 ω : ℝ) ∂P) ^ 2

/-! ## Paulsson's fluctuation–dissipation decomposition -/

/-- **Paulsson's fluctuation–dissipation theorem for two species** (Paulsson 2004). For two
species with mean levels `x₁, x₂ > 0`, lifetimes `τ₁, τ₂ > 0` and logarithmic gains
`Hᵢⱼ = ∂ ln (Rᵢ⁻ / Rᵢ⁺) / ∂ ln xⱼ` (birth and death rates `Rᵢ⁺`, `Rᵢ⁻`), Paulsson's
fluctuation–dissipation theorem gives the normalized covariances
`ηᵢⱼ = Cov(xᵢ, xⱼ) / (⟨xᵢ⟩ ⟨xⱼ⟩)` of the linearized stationary fluctuations as the solution of
the Lyapunov equation `M η + η Mᵀ + D = 0`, with drift `Mᵢⱼ = -Hᵢⱼ / τᵢ` and diffusion
`D = diag (2 / (τ₁ x₁), 2 / (τ₂ x₂))`. This statement solves that equation when `H₁₁, H₂₂ > 0`
and `H₁₂ H₂₁ < H₁₁ H₂₂` (so that `M` is Hurwitz):

1. the equation has exactly one solution `η`;
2. it is symmetric, with `η₁₂ = η₂₁ = -(H₂₁ H₂₂ τ₁ / x₁ + H₁₁ H₁₂ τ₂ / x₂) /
   ((H₁₁ τ₂ + H₂₂ τ₁) (H₁₁ H₂₂ - H₁₂ H₂₁))`, `η₁₁ = (1 / x₁ - H₁₂ η₁₂) / H₁₁` and
   `η₂₂ = (1 / x₂ - H₂₁ η₁₂) / H₂₂` (the feedback case);
3. without feedback (`H₁₂ = 0`), `η₁₁ = 1 / (x₁ H₁₁)` and
   `η₂₂ = 1 / (x₂ H₂₂) + η₁₁ (H₂₁ / H₂₂) ^ 2 τ₁ / (τ₁ + τ₂ H₁₁ / H₂₂)`: intrinsic noise of the
   second species plus upstream noise propagated through the gain ratio `H₂₁ / H₂₂` and
   time-averaged by the factor `τ₁ / (τ₁ + τ₂ H₁₁ / H₂₂)` (`τ₁ / (τ₁ + τ₂ / H₂₂)` for `H₁₁ = 1`).

Indices `1, 2` of the source are the matrix indices `0, 1`. The hypotheses `x₁, x₂ > 0` are
retained from the biological setting (mean levels); under Lean's division by zero the identities
also hold without them. -/
theorem_wanted paulsson_fluctuation_dissipation_two_species
    (τ₁ τ₂ x₁ x₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (_hx₁ : 0 < x₁)
    (_hx₂ : 0 < x₂) (hH₁₁ : 0 < H₁₁) (hH₂₂ : 0 < H₂₂) (hdet : H₁₂ * H₂₁ < H₁₁ * H₂₂) :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![-H₁₁ / τ₁, -H₁₂ / τ₁; -H₂₁ / τ₂, -H₂₂ / τ₂]
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![2 / (τ₁ * x₁), 0; 0, 2 / (τ₂ * x₂)]
    let η₁₂ : ℝ := -(H₂₁ * H₂₂ * τ₁ / x₁ + H₁₁ * H₁₂ * τ₂ / x₂) /
      ((H₁₁ * τ₂ + H₂₂ * τ₁) * (H₁₁ * H₂₂ - H₁₂ * H₂₁))
    (∃! η : Matrix (Fin 2) (Fin 2) ℝ, M * η + η * M.transpose + D = 0) ∧
    ∀ η : Matrix (Fin 2) (Fin 2) ℝ, M * η + η * M.transpose + D = 0 →
      η 0 1 = η₁₂ ∧ η 1 0 = η₁₂ ∧ η 0 0 = (1 / x₁ - H₁₂ * η₁₂) / H₁₁ ∧
      η 1 1 = (1 / x₂ - H₂₁ * η₁₂) / H₂₂ ∧
      (H₁₂ = 0 → η 0 0 = 1 / (x₁ * H₁₁) ∧
        η 1 1 = 1 / (x₂ * H₂₂) + η 0 0 * (H₂₁ / H₂₂) ^ 2 * (τ₁ / (τ₁ + τ₂ * H₁₁ / H₂₂)))

/-- Stationary distributions of the two-stage gene-expression master equation: `q` is a
probability distribution on states `(r, p)` (mRNA and protein copy numbers) satisfying global
balance for transcription `r → r + 1` at rate `kr`, mRNA decay `r → r - 1` at rate `r / τ₁`,
translation `p → p + 1` at rate `kp r` and protein decay `p → p - 1` at rate `p / τ₂`. -/
def IsTwoStageStationary (kr kp τ₁ τ₂ : ℝ) (q : ℕ × ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ q s) ∧ HasSum q 1 ∧ ∀ r p : ℕ,
    (kr + (r : ℝ) / τ₁ + kp * r + (p : ℝ) / τ₂) * q (r, p) =
      (if 0 < r then kr * q (r - 1, p) else 0) + ((r : ℝ) + 1) / τ₁ * q (r + 1, p) +
        (if 0 < p then kp * r * q (r, p - 1) else 0) + ((p : ℝ) + 1) / τ₂ * q (r, p + 1)

/-- **Exact noise decomposition for two-stage gene expression** (Thattai–van Oudenaarden 2001;
Paulsson 2004). For transcription rate `kr > 0`, translation rate `kp > 0` and lifetimes
`τ₁, τ₂ > 0`, let `x₁ = kr τ₁` and `x₂ = kr kp τ₁ τ₂`. Then:

1. the master equation has exactly one stationary distribution;
2. for it, the mean mRNA and protein numbers are `x₁` and `x₂`, the mRNA variance is `x₁`, and
   the protein variance is `x₂ ^ 2 (1 / x₂ + (1 / x₁) τ₁ / (τ₁ + τ₂))`, each moment sum
   converging.

In normalized form, `η₁₁ = 1 / x₁` and `η₂₂ = 1 / x₂ + η₁₁ τ₁ / (τ₁ + τ₂)`: Paulsson's
fluctuation–dissipation decomposition with `H₁₁ = H₂₂ = 1` and `H₂₁ = -1` holds exactly for
these linear rates. -/
theorem_wanted two_stage_gene_expression_noise (kr kp τ₁ τ₂ : ℝ) (hkr : 0 < kr) (hkp : 0 < kp)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    (∃! q : ℕ × ℕ → ℝ, IsTwoStageStationary kr kp τ₁ τ₂ q) ∧
    ∀ q : ℕ × ℕ → ℝ, IsTwoStageStationary kr kp τ₁ τ₂ q →
      let x₁ := kr * τ₁
      let x₂ := kr * kp * τ₁ * τ₂
      HasSum (fun s => q s * (s.1 : ℝ)) x₁ ∧ HasSum (fun s => q s * (s.2 : ℝ)) x₂ ∧
      HasSum (fun s => q s * ((s.1 : ℝ) - x₁) ^ 2) x₁ ∧
      HasSum (fun s => q s * ((s.2 : ℝ) - x₂) ^ 2)
        (x₂ ^ 2 * (1 / x₂ + 1 / x₁ * (τ₁ / (τ₁ + τ₂))))

/-! ## Berg–Purcell and Bialek–Setayeshgar chemoreception limits -/

/-- The autocovariance at lag `t > 0` of the number of ligand molecules inside the ball of radius
`a` about the origin of `ℝ³`, for a stationary Poisson field of density `c` of independent
Brownian molecules with diffusion coefficient `D` (Berg–Purcell 1977):
`c ∫_B ∫_B heatKernel (D t) (x - y) dy dx`. Here `heatKernel s`
(`MathlibExt.Analysis.PDE.HeatKernel.heatKernel`) is the Gaussian density with covariance
`2 s I`, so `heatKernel (D t) (x - y)` is the transition density of Brownian motion with
diffusion coefficient `D` over the time `t`. -/
noncomputable def occupancyCovariance (D a c t : ℝ) : ℝ :=
  c * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) a,
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) a,
      MathlibExt.Analysis.PDE.HeatKernel.heatKernel (EuclideanSpace ℝ (Fin 3)) (D * t) (x - y)

/-- The variance of the time average over `[0, T]` of a stationary signal with autocovariance
`C`: `T⁻² ∫₀ᵀ ∫₀ᵀ C |t - s| ds dt`. -/
noncomputable def timeAverageVariance (C : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T, C |t - s|) / T ^ 2

/-- **Berg–Purcell limit for a perfectly monitoring sphere** (Berg–Purcell 1977). A cell counts
the ligand molecules inside the ball of radius `a > 0`; the molecules form a stationary Poisson
field of density `c > 0` of independent Brownian particles with diffusion coefficient `D > 0`, so
the count has mean `⟨N⟩ = c (4 / 3) π a ^ 3` and autocovariance `occupancyCovariance D a c`.
Then:

1. the autocovariance tends to the Poisson variance `⟨N⟩` as the lag tends to `0⁺`;
2. the time-averaged count `N̄_T` over `[0, T]` satisfies
   `T Var(N̄_T) / ⟨N⟩ ^ 2 → 3 / (5 π D a c)` as `T → ∞`. Estimating `c` by `N̄_T` divided by the
   ball's volume thus has fractional error `(δc / c) ^ 2 ≈ 3 / (5 π D a c T)` for long averaging
   times.

The hypothesis `c > 0` is retained from the biological setting (a ligand density); since the
autocovariance is linear in `c`, both limits also hold for `c ≤ 0` under Lean's conventions. -/
theorem_wanted berg_purcell_monitoring_sphere_limit (D a c : ℝ) (hD : 0 < D) (ha : 0 < a)
    (_hc : 0 < c) :
    Tendsto (occupancyCovariance D a c) (𝓝[>] 0) (𝓝 (c * (4 / 3 * Real.pi * a ^ 3))) ∧
    Tendsto (fun T : ℝ => T * timeAverageVariance (occupancyCovariance D a c) T /
        (c * (4 / 3 * Real.pi * a ^ 3)) ^ 2) atTop
      (𝓝 (3 / (5 * Real.pi * D * a * c)))

/-- The generator of a single receptor's occupancy, a two-state continuous-time Markov chain with
state `0` unbound and state `1` bound: binding at rate `k₊ c` at ligand concentration `c` and
unbinding at rate `k₋`. -/
def receptorGenerator (kplus kminus c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(kplus * c), kplus * c; kminus, -kminus]

/-- The mean occupancy `n̄ = k₊ c / (k₊ c + k₋)` of a receptor in equilibrium with ligand at
concentration `c`. -/
noncomputable def receptorOccupancy (kplus kminus c : ℝ) : ℝ :=
  kplus * c / (kplus * c + kminus)

/-- The stationary autocovariance at lag `t ≥ 0` of the occupancy indicator of the two-state
receptor: `n̄ (P₁₁(t) - n̄)`, where `P₁₁(t)` is the bound-to-bound entry of the transition matrix
`NormedSpace.exp (t • receptorGenerator k₊ k₋ c)`. -/
noncomputable def receptorCovariance (kplus kminus c t : ℝ) : ℝ :=
  receptorOccupancy kplus kminus c *
    (NormedSpace.exp (t • receptorGenerator kplus kminus c) 1 1 -
      receptorOccupancy kplus kminus c)

/-- **Binding noise of a single receptor** (Berg–Purcell 1977; Bialek–Setayeshgar 2005). Let a
receptor bind ligand at rate `k₊ c` and release it at rate `k₋`, with `k₊, k₋, c > 0`, in a
well-mixed ligand bath, and let `n̄ = receptorOccupancy k₊ k₋ c`. Then:

1. `n̄` has derivative `n̄ (1 - n̄) / c` in the concentration, so a change `δc` shifts the
   occupancy by `n̄ (1 - n̄) δc / c`;
2. the time-averaged occupancy `n̄_T` over `[0, T]` satisfies
   `T Var(n̄_T) / (n̄ (1 - n̄)) ^ 2 → 2 / (k₊ c (1 - n̄))` as `T → ∞`, so inferring `c` from `n̄_T`
   has fractional error `(δc / c) ^ 2 ≈ 2 / (k₊ c (1 - n̄) T)`.

This is the binding–unbinding term of Bialek and Setayeshgar's limit
`(δc / c) ^ 2 = 2 / (k₊ c (1 - n̄) T) + 1 / (π D a c T)`, whose diffusion term they compute with
a cutoff at the receptor size `a`; that term is not stated here. -/
theorem_wanted bialek_setayeshgar_receptor_binding_noise (kplus kminus c : ℝ) (hkplus : 0 < kplus)
    (hkminus : 0 < kminus) (hc : 0 < c) :
    let nbar := receptorOccupancy kplus kminus c
    HasDerivAt (receptorOccupancy kplus kminus) (nbar * (1 - nbar) / c) c ∧
    Tendsto (fun T : ℝ => T * timeAverageVariance (receptorCovariance kplus kminus c) T /
        (nbar * (1 - nbar)) ^ 2) atTop (𝓝 (2 / (kplus * c * (1 - nbar))))

/-! ## Barkai–Leibler robust exact adaptation -/

/-- The total receptor activity `A = ∑ m, a_m x_m` of receptor complexes with concentrations `x`
and active fractions `a` at the methylation levels `0, …, M`. -/
def receptorActivity (M : ℕ) (a x : Fin (M + 1) → ℝ) : ℝ :=
  ∑ m, a m * x m

/-- The net methylation flux from level `j` to level `j + 1` in the Barkai–Leibler model. CheR
works at saturation and methylates level `j` at the rate `V_R w_j`, where `w` allocates its
maximal velocity `V_R` among the levels `0, …, M - 1`. CheB demethylates only active receptors,
all at the same Michaelis–Menten rate with maximal velocity `V_B` and constant `K_B`, so the active
receptors at level `j + 1` are demethylated at the rate `V_B a_{j+1} x_{j+1} / (K_B + A)`. -/
noncomputable def methylationFlux (M : ℕ) (VR VB KB : ℝ) (w : Fin M → ℝ)
    (a x : Fin (M + 1) → ℝ) (j : Fin M) : ℝ :=
  VR * w j - VB * a j.succ * x j.succ / (KB + receptorActivity M a x)

/-- The Barkai–Leibler methylation dynamics: level `m` gains the net flux from level `m - 1` and
loses the net flux to level `m + 1`. -/
noncomputable def methylationField (M : ℕ) (VR VB KB : ℝ) (w : Fin M → ℝ)
    (a x : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun m => ∑ j : Fin M, ((if j.succ = m then methylationFlux M VR VB KB w a x j else 0) -
    (if j.castSucc = m then methylationFlux M VR VB KB w a x j else 0))

/-- **Robust exact adaptation in bacterial chemotaxis** (Barkai–Leibler 1997, Box 1 and Fig. 1b;
Yi–Huang–Simon–Doyle 2000, Eq. (1)). Receptor complexes at methylation levels `0, …, M` have
concentrations `x` and active fractions `a L m ≥ 0` at ligand level `L`, and the unmethylated
form is inactive (`a L 0 = 0`). CheR works at saturation: in every nonnegative state with some
receptor below level `M`, it methylates at the total rate `V_R`, allocated among the levels below
`M` by `w L x` with `∑ j, w L x j = 1`; no other property of `w` is used. CheB demethylates only
active receptors, all at the same Michaelis–Menten rate with maximal velocity `V_B` and constant
`K_B > 0`, and `V_R < V_B`. Then, for every ligand level `L`:

1. every nonnegative equilibrium `x` of `methylationField` with some receptor below level `M`
   has activity `K_B V_R / (V_B - V_R)`;
2. along every solution `x` on `[0, ∞)` that stays nonnegative with some receptor below level
   `M`: the total methylation obeys the integral-feedback law
   `d/dt ∑ m, m x m = V_R - V_B A / (K_B + A)`; the receptor total `∑ m, x m` stays constant;
   the time average `T⁻¹ ∫₀ᵀ A / (K_B + A) dt` tends to `V_R / V_B`; and if the activity `A`
   converges, its limit is `K_B V_R / (V_B - V_R)`.

The adapted activity `K_B V_R / (V_B - V_R)` depends neither on the ligand level, nor on the
active fractions `a`, nor on the allocation `w`: adaptation is exact and robust. The hypothesis
`V_R > 0` is retained from the biological setting; the conclusions also hold without it. -/
theorem_wanted barkai_leibler_robust_perfect_adaptation (M : ℕ) (VR VB KB : ℝ) (_hVR : 0 < VR)
    (hVRB : VR < VB) (hKB : 0 < KB) (a : ℝ → Fin (M + 1) → ℝ) (ha₀ : ∀ L, a L 0 = 0)
    (ha : ∀ L m, 0 ≤ a L m) (w : ℝ → (Fin (M + 1) → ℝ) → Fin M → ℝ)
    (hw : ∀ L (x : Fin (M + 1) → ℝ), (∀ m, 0 ≤ x m) → 0 < ∑ j : Fin M, x j.castSucc →
      ∑ j, w L x j = 1) :
    ∀ L : ℝ,
      (∀ x : Fin (M + 1) → ℝ, (∀ m, 0 ≤ x m) → 0 < ∑ j : Fin M, x j.castSucc →
        methylationField M VR VB KB (w L x) (a L) x = 0 →
        receptorActivity M (a L) x = KB * VR / (VB - VR)) ∧
      ∀ x : ℝ → Fin (M + 1) → ℝ,
        (∀ t, 0 ≤ t → HasDerivWithinAt x
          (methylationField M VR VB KB (w L (x t)) (a L) (x t)) (Set.Ici 0) t) →
        (∀ t, 0 ≤ t → (∀ m, 0 ≤ x t m) ∧ 0 < ∑ j : Fin M, x t j.castSucc) →
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun s => ∑ m : Fin (M + 1), (m.1 : ℝ) * x s m)
          (VR - VB * receptorActivity M (a L) (x t) / (KB + receptorActivity M (a L) (x t)))
          (Set.Ici 0) t) ∧
        (∀ t, 0 ≤ t → ∑ m, x t m = ∑ m, x 0 m) ∧
        Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, receptorActivity M (a L) (x t) /
            (KB + receptorActivity M (a L) (x t))) / T) atTop (𝓝 (VR / VB)) ∧
        ∀ Ainf : ℝ, Tendsto (fun t => receptorActivity M (a L) (x t)) atTop (𝓝 Ainf) →
          Ainf = KB * VR / (VB - VR)

/-! ## Kauffman and Derrida–Pomeau random Boolean networks -/

/-- The Derrida–Pomeau annealed map `d ↦ 2 p (1 - p) (1 - (1 - d) ^ K)` of the normalized
Hamming distance in a random Boolean network with in-degree `K` and output bias `p`. -/
def derridaPomeauMap (p : ℝ) (K : ℕ) (d : ℝ) : ℝ :=
  2 * p * (1 - p) * (1 - (1 - d) ^ K)

/-- **Exact one-step annealed mismatch probability** (Derrida–Pomeau 1986). In the annealed
Kauffman network on `N` genes, a gene draws its `K` inputs `I : Fin K → Fin N` uniformly and
independently and a fresh Boolean function `F` whose truth-table entries are independent with
`P(F v = true) = p`. For any two configurations `x, y : Fin N → Bool`, the probability that the
gene's next states `F (x ∘ I)` and `F (y ∘ I)` differ, the sum over `I` and `F` of the weight
`N⁻ᴷ ∏ v, (p if F v else 1 - p)` of the mismatch events, equals
`derridaPomeauMap p K (hammingDist x y / N)`. As an algebraic identity it holds for every real
`p`. Since the genes update independently, the expected normalized Hamming distance after one
annealed step is this value. -/
theorem_wanted derrida_pomeau_annealed_one_step {N : ℕ} (K : ℕ) (p : ℝ) (x y : Fin N → Bool) :
    (∑ I : Fin K → Fin N, ∑ F : (Fin K → Bool) → Bool,
        (∏ v : Fin K → Bool, if F v then p else 1 - p) *
          (if F (x ∘ I) = F (y ∘ I) then (0 : ℝ) else 1)) / (N : ℝ) ^ K =
      derridaPomeauMap p K ((hammingDist x y : ℝ) / N)

/-- **Order–chaos transition of the Derrida–Pomeau map** (Derrida–Pomeau 1986; Kauffman 1969).
For bias `p ∈ (0, 1)` and in-degree `K ≥ 1`, let `s = 2 p (1 - p) K` be the sensitivity. Then:

1. `derridaPomeauMap p K` has derivative `s` at `d = 0`;
2. (ordered phase) if `s ≤ 1`, the iterates from every `d₀ ∈ [0, 1]` converge to `0`;
3. (chaotic phase) if `s > 1`, the map has a fixed point `d* ∈ (0, 1)`, the only fixed points
   in `[0, 1]` are `0` and `d*`, and the iterates from every `d₀ ∈ (0, 1]` converge to `d*`.

The critical in-degree is `K_c = 1 / (2 p (1 - p))`, equal to `2` for `p = 1 / 2`. The
hypothesis `K ≥ 1` is retained from the network setting; for `K = 0` the map is `0` and the
statement holds trivially. -/
theorem_wanted derrida_pomeau_phase_transition (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (K : ℕ)
    (_hK : 0 < K) :
    HasDerivAt (derridaPomeauMap p K) (2 * p * (1 - p) * K) 0 ∧
    (2 * p * (1 - p) * K ≤ 1 → ∀ d₀ ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun t : ℕ => (derridaPomeauMap p K)^[t] d₀) atTop (𝓝 0)) ∧
    (1 < 2 * p * (1 - p) * K →
      ∃ dstar : ℝ, 0 < dstar ∧ dstar < 1 ∧ derridaPomeauMap p K dstar = dstar ∧
        (∀ d ∈ Set.Icc (0 : ℝ) 1, derridaPomeauMap p K d = d → d = 0 ∨ d = dstar) ∧
        ∀ d₀ ∈ Set.Ioc (0 : ℝ) 1,
          Tendsto (fun t : ℕ => (derridaPomeauMap p K)^[t] d₀) atTop (𝓝 dstar))

/-! ## Tyson–Novák cell-cycle hysteresis -/

/-- The Tyson–Novák CycB/Cdk–Cdh1/APC antagonism (Tyson–Novák 2001, Eqs. (1)–(2)) at cell mass
`m`, with `z 0 = [CycB]` and `z 1 = [Cdh1]`:
`d[CycB]/dt = k₁ - (k₂' + k₂'' [Cdh1]) [CycB]` and
`d[Cdh1]/dt = k₃ (1 - [Cdh1]) / (J₃ + 1 - [Cdh1]) - k₄ m [CycB] [Cdh1] / (J₄ + [Cdh1])`, where
`k₃ = k₃' + k₃'' A` is the Cdh1 activation rate. -/
noncomputable def tysonNovakField (k₁ k₂' k₂'' k₃ k₄ J₃ J₄ m : ℝ) (z : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ![k₁ - (k₂' + k₂'' * z 1) * z 0,
    k₃ * (1 - z 1) / (J₃ + 1 - z 1) - k₄ * m * z 0 * z 1 / (J₄ + z 1)]

/-- **Bistability and hysteresis of the G1/S switch** (Tyson–Novák 2001). With the parameter
values of Tyson–Novák 2001, Table 1, and no Cdh1 activator (`A = 0`): `k₁ = 0.04`,
`k₂' = 0.04`, `k₂'' = 1`, `k₃ = k₃' = 1`, `k₄ = 35` and `J₃ = J₄ = 0.04`, write `F m` for the
field at cell mass `m` and `box = {z | 0 < z 0 ∧ 0 < z 1 < 1}`. There are saddle-node masses
`0.10 < m_low < 0.11` and `0.52 < m_high < 0.53` such that:

1. for `0 < m < m_low`, `F m` has exactly one equilibrium `z` in `box`; it is a G1 state
   (`z 1 > 1 / 2`) with Hurwitz Jacobian, and every solution on `[0, ∞)` starting in `box`
   converges to it;
2. for `m_low < m < m_high`, `F m` has exactly three equilibria in `box`, a G1 state `zG`, a
   saddle `zS` and an S/G2/M state `zM` with `zM 1 < zS 1 < zG 1`; the Jacobians at `zG` and
   `zM` are Hurwitz and the Jacobian at `zS` has negative determinant;
3. for `m > m_high`, `F m` has exactly one equilibrium `z` in `box`; it is an S/G2/M state
   (`z 1 < 1 / 2`) with Hurwitz Jacobian, and every solution on `[0, ∞)` starting in `box`
   converges to it.

As the cell grows past `m_high` the G1 state is lost and the control system moves to S/G2/M,
where it stays as long as `m > m_low`: the Start transition is irreversible. -/
theorem_wanted tyson_novak_cdk1_cdh1_hysteresis :
    let F : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun m => tysonNovakField 0.04 0.04 1 1 35 0.04 0.04 m
    let box : Set (Fin 2 → ℝ) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 1 < 1}
    ∃ mlow mhigh : ℝ, 0.10 < mlow ∧ mlow < 0.11 ∧ 0.52 < mhigh ∧ mhigh < 0.53 ∧
      (∀ m : ℝ, 0 < m → m < mlow → ∃ z ∈ box, F m z = 0 ∧ (∀ w ∈ box, F m w = 0 → w = z) ∧
        1 / 2 < z 1 ∧ (fieldJacobian (F m) z).IsHurwitz ∧
        ∀ x : ℝ → Fin 2 → ℝ, x 0 ∈ box →
          (∀ t, 0 ≤ t → HasDerivWithinAt x (F m (x t)) (Set.Ici 0) t) →
          Tendsto x atTop (𝓝 z)) ∧
      (∀ m : ℝ, mlow < m → m < mhigh → ∃ zG zS zM : Fin 2 → ℝ,
        zG ∈ box ∧ zS ∈ box ∧ zM ∈ box ∧ F m zG = 0 ∧ F m zS = 0 ∧ F m zM = 0 ∧
        zM 1 < zS 1 ∧ zS 1 < zG 1 ∧ (∀ w ∈ box, F m w = 0 → w = zG ∨ w = zS ∨ w = zM) ∧
        (fieldJacobian (F m) zG).IsHurwitz ∧ (fieldJacobian (F m) zM).IsHurwitz ∧
        (fieldJacobian (F m) zS).det < 0) ∧
      (∀ m : ℝ, mhigh < m → ∃ z ∈ box, F m z = 0 ∧ (∀ w ∈ box, F m w = 0 → w = z) ∧
        z 1 < 1 / 2 ∧ (fieldJacobian (F m) z).IsHurwitz ∧
        ∀ x : ℝ → Fin 2 → ℝ, x 0 ∈ box →
          (∀ t, 0 ≤ t → HasDerivWithinAt x (F m (x t)) (Set.Ici 0) t) →
          Tendsto x atTop (𝓝 z))

/-! ## Peskin–Odell–Oster Brownian ratchets -/

/-- The mean time `T x` for the gap between a filament tip and a load diffusing with coefficient
`D` against the force `f` at thermal energy `kT` to grow from `x` to the monomer size `δ`
(Peskin–Odell–Oster 1993):
`T x = (kT / f) ^ 2 (e^{f δ / kT} - e^{f x / kT}) / D - (kT / f) (δ - x) / D`. -/
noncomputable def ratchetPassageTime (D δ f kT x : ℝ) : ℝ :=
  (kT / f) ^ 2 * (Real.exp (f * δ / kT) - Real.exp (f * x / kT)) / D - kT / f * (δ - x) / D

/-- **The ideal Brownian ratchet** (Peskin–Odell–Oster 1993). The gap `x ∈ [0, δ]` between a
rigid filament tip and a load with diffusion coefficient `D > 0`, pushed back by the force
`f > 0` at thermal energy `kT > 0`, diffuses with drift `-D f / kT`, reflected at `0`; a monomer
of size `δ > 0` is added as soon as the gap reaches `δ`. For every `f > 0`, with
`T = ratchetPassageTime D δ f kT`, `T' x = (kT / f) (1 - e^{f x / kT}) / D` and `ω = f δ / kT`:

1. `T` has derivative `T' x` and `T'` has derivative `(f / kT) T' x - 1 / D` at every `x`, that
   is, `D T'' - (D f / kT) T' = -1`;
2. `T' 0 = 0` (reflecting tip) and `T δ = 0` (absorption at `δ`);
3. every `g` on `[0, δ]` with derivative `g'` such that `g'` solves the same equation on
   `[0, δ]`, `g' 0 = 0` and `g δ = 0` equals `T` on `[0, δ]`: `T` is the mean first-passage
   time;
4. `T 0 = δ ^ 2 (e^ω - 1 - ω) / (D ω ^ 2)`, so the ratchet velocity is
   `δ / T 0 = (D / δ) ω ^ 2 / (e^ω - 1 - ω)`;
5. as a function of the force, the velocity `f ↦ δ / T 0` is strictly decreasing on `(0, ∞)` and
   tends to the free-diffusion value `2 D / δ` as `f → 0⁺`. -/
theorem_wanted peskin_odell_oster_ideal_brownian_ratchet (D δ kT : ℝ) (hD : 0 < D)
    (hδ : 0 < δ) (hkT : 0 < kT) :
    (∀ f : ℝ, 0 < f →
      let T := ratchetPassageTime D δ f kT
      let T' : ℝ → ℝ := fun x => kT / f * (1 - Real.exp (f * x / kT)) / D
      (∀ x, HasDerivAt T (T' x) x ∧ HasDerivAt T' (f / kT * T' x - 1 / D) x) ∧
      T' 0 = 0 ∧ T δ = 0 ∧
      (∀ g g' : ℝ → ℝ,
        (∀ x ∈ Set.Icc 0 δ, HasDerivWithinAt g (g' x) (Set.Icc 0 δ) x) →
        (∀ x ∈ Set.Icc 0 δ, HasDerivWithinAt g' (f / kT * g' x - 1 / D) (Set.Icc 0 δ) x) →
        g' 0 = 0 → g δ = 0 → ∀ x ∈ Set.Icc 0 δ, g x = T x) ∧
      T 0 = δ ^ 2 * (Real.exp (f * δ / kT) - 1 - f * δ / kT) / (D * (f * δ / kT) ^ 2) ∧
      δ / T 0 = D / δ * (f * δ / kT) ^ 2 / (Real.exp (f * δ / kT) - 1 - f * δ / kT)) ∧
    StrictAntiOn (fun f => δ / ratchetPassageTime D δ f kT 0) (Set.Ioi 0) ∧
    Tendsto (fun f => δ / ratchetPassageTime D δ f kT 0) (𝓝[>] 0) (𝓝 (2 * D / δ))

/-- The stationary gap density `(f / kT) e^{-f x / kT}` of the polymerization ratchet in the
fast-diffusion limit: the Boltzmann density of the gap `x > 0` against the force `f`. -/
noncomputable def ratchetGapDensity (f kT x : ℝ) : ℝ :=
  f / kT * Real.exp (-(f * x / kT))

/-- The fast-diffusion polymerization-ratchet velocity `δ (α e^{-f δ / kT} - β)` for monomer size
`δ`, polymerization rate `α`, depolymerization rate `β`, load force `f` and thermal energy `kT`
(Peskin–Odell–Oster 1993). -/
noncomputable def polymerizationRatchetVelocity (δ α β f kT : ℝ) : ℝ :=
  δ * (α * Real.exp (-(f * δ / kT)) - β)

/-- The polymerization-ratchet stall force `(kT / δ) log (α / β)` (Peskin–Odell–Oster 1993). -/
noncomputable def ratchetStallForce (δ α β kT : ℝ) : ℝ :=
  kT / δ * Real.log (α / β)

/-- **Force–velocity law of the polymerization ratchet** (Peskin–Odell–Oster 1993). A rigid
filament adds monomers of size `δ > 0` at rate `α > 0` when the gap to the load is at least `δ`
and loses them at rate `β > 0`; the load is pushed back by the force `f` at thermal energy
`kT > 0`. In the fast-diffusion limit the gap relaxes to its stationary density between monomer
events. Then:

1. for every `f > 0`, every density `ρ` on `(0, ∞)` with derivative `ρ'` such that `ρ'` has
   derivative `-(f / kT) ρ'` (the stationary Smoluchowski equation `ρ'' + (f / kT) ρ' = 0`),
   that is integrable on `(0, ∞)` with integral `1`, equals `ratchetGapDensity f kT` there;
   `ratchetGapDensity f kT` has integral `1` over `(0, ∞)` and integral `e^{-f δ / kT}` over
   `(δ, ∞)`, so the velocity `δ (α P(gap ≥ δ) - β)` equals
   `polymerizationRatchetVelocity δ α β f kT`;
2. the velocity is strictly decreasing in `f`;
3. it vanishes exactly at the stall force `(kT / δ) log (α / β)`, which is positive when
   `β < α`. -/
theorem_wanted peskin_odell_oster_polymerization_ratchet (δ α β kT : ℝ) (hδ : 0 < δ)
    (hα : 0 < α) (hβ : 0 < β) (hkT : 0 < kT) :
    (∀ f : ℝ, 0 < f →
      (∀ ρ ρ' : ℝ → ℝ,
        (∀ x, 0 < x → HasDerivAt ρ (ρ' x) x ∧ HasDerivAt ρ' (-(f / kT) * ρ' x) x) →
        IntegrableOn ρ (Set.Ioi 0) → ∫ x in Set.Ioi 0, ρ x = 1 →
        ∀ x, 0 < x → ρ x = ratchetGapDensity f kT x) ∧
      ∫ x in Set.Ioi 0, ratchetGapDensity f kT x = 1 ∧
      ∫ x in Set.Ioi δ, ratchetGapDensity f kT x = Real.exp (-(f * δ / kT)) ∧
      δ * (α * (∫ x in Set.Ioi δ, ratchetGapDensity f kT x) - β) =
        polymerizationRatchetVelocity δ α β f kT) ∧
    StrictAnti (fun f => polymerizationRatchetVelocity δ α β f kT) ∧
    (∀ f : ℝ, polymerizationRatchetVelocity δ α β f kT = 0 ↔
      f = ratchetStallForce δ α β kT) ∧
    (β < α → 0 < ratchetStallForce δ α β kT)

end WantedExt.Biology.CellularNoiseFeedbackSwitchesWanted
