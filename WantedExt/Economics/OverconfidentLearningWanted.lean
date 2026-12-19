/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators

namespace WantedExt.Economics.OverconfidentLearningWanted

noncomputable section

def fundSet (phiLower phiUpper : EReal) : Set ℝ :=
  {φ | (φ : EReal) ∈ Ioo phiLower phiUpper}

def effortSet (eLower eUpper : EReal) : Set ℝ :=
  {e | (e : EReal) ∈ Ioo eLower eUpper}

def Qe (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => Q x a φ) e

def Qee (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => Q y a φ) x) e

def Qa (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => Q e x φ) a

def Qphi (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => Q e a x) φ

def Qephi (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => Q y a x) e) φ

def Qea (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => Q y x φ) e) a

def Qphiphi (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => Q e a y) x) φ

def Qaa (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => Q e y φ) x) a

def Qaphi (Q : ℝ → ℝ → ℝ → ℝ) (e a φ : ℝ) : ℝ :=
  deriv (fun x => deriv (fun y => Q e y x) a) φ

def PolyGrowth (J : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ e a, ∃ κ k b : ℝ, 0 < κ ∧ 0 < k ∧ 0 < b ∧
    ∀ φ, |J e a φ| ≤ κ * |φ| ^ k + b

def logDensDeriv2 (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun u => deriv (fun y => Real.log (f y)) u) x

def likelihood {Ω : Type*} (Q : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ) (aTilde : ℝ)
    (act out : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) (φ : ℝ) : ℝ :=
  ∏ s ∈ Finset.range (t + 1), f (out s ω - Q (act s ω) aTilde φ)

def surprise (Q : ℝ → ℝ → ℝ → ℝ) (eStar : ℝ → ℝ) (A Φ aTilde φ : ℝ) : ℝ :=
  Q (eStar φ) A Φ - Q (eStar φ) aTilde φ

def IsStableBelief (Q : ℝ → ℝ → ℝ → ℝ) (eStar : ℝ → ℝ) (A Φ aTilde : ℝ)
    (phiLower phiUpper : EReal) (φInf : ℝ) : Prop :=
  φInf ∈ fundSet phiLower phiUpper ∧ surprise Q eStar A Φ aTilde φInf = 0

structure OverconfidentLearning (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] where
  eLower : EReal
  eUpper : EReal
  phiLower : EReal
  phiUpper : EReal
  A : ℝ
  aTilde : ℝ
  Φ : ℝ
  Q : ℝ → ℝ → ℝ → ℝ
  f : ℝ → ℝ
  priorDensity : ℝ → ℝ
  prior : Measure ℝ
  noise : ℕ → Ω → ℝ
  act : ℕ → Ω → ℝ
  out : ℕ → Ω → ℝ
  belief : ℕ → Ω → Measure ℝ
  lt_e : eLower < eUpper
  lt_phi : phiLower < phiUpper
  overconfident : A < aTilde
  mem_Phi : Φ ∈ fundSet phiLower phiUpper
  hQ_smooth : ContDiffOn ℝ 2 (fun p : ℝ × ℝ × ℝ => Q p.1 p.2.1 p.2.2)
    (effortSet eLower eUpper ×ˢ univ ×ˢ fundSet phiLower phiUpper)
  hQ_growth : PolyGrowth Q ∧ PolyGrowth (Qe Q) ∧ PolyGrowth (Qee Q) ∧
    PolyGrowth (Qa Q) ∧ PolyGrowth (Qphi Q) ∧ PolyGrowth (Qephi Q) ∧
    PolyGrowth (Qea Q) ∧ PolyGrowth (Qphiphi Q) ∧ PolyGrowth (Qaa Q) ∧
    PolyGrowth (Qaphi Q)
  hQee : ∀ e ∈ effortSet eLower eUpper, ∀ a, ∀ φ ∈ fundSet phiLower phiUpper,
    Qee Q e a φ < 0
  hQe_lower : ∀ a, ∀ φ ∈ fundSet phiLower phiUpper, ∀ r : ℝ,
    eLower = (r : EReal) → 0 < Qe Q r a φ
  hQe_lower_inf : eLower = ⊥ → ∀ a, ∀ φ ∈ fundSet phiLower phiUpper,
    ∀ᶠ e in atBot, 0 < Qe Q e a φ
  hQe_upper : ∀ a, ∀ φ ∈ fundSet phiLower phiUpper, ∀ r : ℝ,
    eUpper = (r : EReal) → Qe Q r a φ < 0
  hQe_upper_inf : eUpper = ⊤ → ∀ a, ∀ φ ∈ fundSet phiLower phiUpper,
    ∀ᶠ e in atTop, Qe Q e a φ < 0
  hQa : ∀ e ∈ effortSet eLower eUpper, ∀ a, ∀ φ ∈ fundSet phiLower phiUpper,
    0 < Qa Q e a φ
  hQphi : ∀ e ∈ effortSet eLower eUpper, ∀ a, ∀ φ ∈ fundSet phiLower phiUpper,
    0 < Qphi Q e a φ
  hQephi : ∀ e ∈ effortSet eLower eUpper, ∀ a, ∀ φ ∈ fundSet phiLower phiUpper,
    0 < Qephi Q e a φ
  f_meas : Measurable f
  f_pos : ∀ x, 0 < f x
  hlog_diff : Differentiable ℝ (fun x => Real.log (f x)) ∧
    Differentiable ℝ (deriv (fun x => Real.log (f x)))
  hlog_concave : ∀ x, logDensDeriv2 f x < 0
  hlog_lower : ∃ c, ∀ x, c ≤ logDensDeriv2 f x
  noise_meas : ∀ t, Measurable (noise t)
  noise_indep : iIndepFun noise P
  noise_ident : ∀ t, IdentDistrib (noise t) (noise 0) P P
  noise_mean : Integrable (noise 0) P ∧ ∫ ω, noise 0 ω ∂P = 0
  noise_law : P.map (noise 0) = volume.withDensity fun x => ENNReal.ofReal (f x)
  priorDensity_meas : Measurable priorDensity
  priorDensity_bound : ∃ M, ∀ φ, |priorDensity φ| ≤ M
  priorDensity_pos : ∀ φ ∈ fundSet phiLower phiUpper, 0 < priorDensity φ
  prior_eq : prior =
    (volume.restrict (fundSet phiLower phiUpper)).withDensity
      fun φ => ENNReal.ofReal (priorDensity φ)
  priorProb : IsProbabilityMeasure prior
  prior_moments : ∀ n : ℕ, Integrable (fun φ => φ ^ n) prior
  act_meas : ∀ t, Measurable (act t)
  out_meas : ∀ t, Measurable (out t)
  belief_prob : ∀ t ω, IsProbabilityMeasure (belief t ω)
  out_eq : ∀ t ω, out t ω = Q (act t ω) A Φ + noise t ω
  belief_init : ∀ ω, belief 0 ω = prior
  bayes : ∀ t ω,
    IntegrableOn (fun φ => priorDensity φ * likelihood Q f aTilde act out t ω φ)
      (fundSet phiLower phiUpper) volume ∧
    0 < ∫ φ in fundSet phiLower phiUpper,
      priorDensity φ * likelihood Q f aTilde act out t ω φ ∧
    belief (t + 1) ω = (volume.restrict (fundSet phiLower phiUpper)).withDensity
      fun φ => ENNReal.ofReal ((priorDensity φ * likelihood Q f aTilde act out t ω φ) /
        ∫ ψ in fundSet phiLower phiUpper, priorDensity ψ * likelihood Q f aTilde act out t ω ψ)
  myopic_int : ∀ t ω e, Integrable (fun φ => Q e aTilde φ) (belief t ω)
  myopic : ∀ t ω, act t ω ∈ effortSet eLower eUpper ∧
    ∀ e ∈ effortSet eLower eUpper,
      (∫ φ, Q e aTilde φ ∂(belief t ω)) ≤ ∫ φ, Q (act t ω) aTilde φ ∂(belief t ω)
  match_phi : ∀ e ∈ effortSet eLower eUpper,
    ∃ p ∈ fundSet phiLower phiUpper, Q e A Φ = Q e aTilde p

/-- **Learning by an overconfident agent converges to the stable belief.** In each period the
agent chooses an action in the action interval `effortSet eLower eUpper` and observes output
`Q` of his action, his fixed ability `A` and the fixed fundamental `Φ`, plus i.i.d. mean-zero
noise with a strictly positive density `f` whose log is twice differentiable with a strictly
negative second derivative that is bounded below. The agent believes his ability is
`aTilde > A`, starts from the prior on the fundamental interval `fundSet phiLower phiUpper`
with finite moments and a bounded everywhere-positive density, updates by Bayes' rule given
that belief, and always chooses the action maximizing expected output under his current belief.
`Q` is twice continuously differentiable on the action-ability-fundamental domain with
polynomial growth in the fundamental for `Q` and each of its partial derivatives of order at
most two (`Qe`, `Qee`, `Qa`, `Qphi`, `Qephi`, `Qea`, `Qphiphi`, `Qaa`, `Qaphi`), is strictly
concave in effort on the domain with the marginal-output endpoint conditions, and is increasing
in ability, in the fundamental, and jointly in effort and the fundamental on the domain; every
action in the interval is rationalized by some interior fundamental.

Both intervals have extended-real endpoints, so either may be unbounded; at an infinite action
endpoint the marginal-output endpoint condition is read as a one-sided limit, eventual strict
positivity of `Qe Q` towards `-∞` at the lower end and eventual strict negativity towards `∞`
at the upper end.

Let `eStar φ` be the action taken when certain the fundamental is `φ`, `surprise` the function
`Γ(φ) = Q(eStar φ, A, Φ) - Q(eStar φ, aTilde, φ)`, and a stable belief a Dirac measure at
`φInf` with `Γ(φInf) = 0`, assumed unique. Under Assumption 1 (`Qea ≤ 0` on the domain) and
Assumption 2 (uniform bounds on `Qe`, `Qa`, `Qphi` and `Qphiphi` on the domain), beliefs almost
surely converge in distribution to the Dirac measure at `φInf` and actions almost surely
converge to `eStar φInf`.

Periods are indexed from `0`. The true fundamental is fixed in the interval. Convergence in
distribution is stated through expectations of bounded continuous test functions. Derivative
sign and bound conditions are quantified over the action interval, all of `ℝ` for ability, and
the fundamental interval. Measurability and integrability side conditions make the updating and
expectations well defined.

Source: P. Heidhues, B. Kőszegi and P. Strack, "Unrealistic expectations and misguided
learning", Econometrica 86(4) (2018), 1159–1214, https://doi.org/10.3982/ECTA14084,
Sections 2.1 (setup, Assumption 1), 2.3 (optimal actions, surprise function, stable beliefs)
and 5.1 (Assumption 2, Theorem 1), pp. 1163–1167, 1175–1176. -/
theorem_wanted overconfidentLearningConvergesToStableBelief
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : OverconfidentLearning Ω P)
    (eStar : ℝ → ℝ)
    (hStar : ∀ φ ∈ fundSet M.phiLower M.phiUpper,
      eStar φ ∈ effortSet M.eLower M.eUpper ∧
      ∀ e ∈ effortSet M.eLower M.eUpper, M.Q e M.aTilde φ ≤ M.Q (eStar φ) M.aTilde φ)
    (φInf : ℝ)
    (hStable : IsStableBelief M.Q eStar M.A M.Φ M.aTilde M.phiLower M.phiUpper φInf)
    (hUnique : ∀ ψ, IsStableBelief M.Q eStar M.A M.Φ M.aTilde M.phiLower M.phiUpper ψ →
      ψ = φInf)
    (hAssump1 : ∀ e ∈ effortSet M.eLower M.eUpper, ∀ a,
      ∀ φ ∈ fundSet M.phiLower M.phiUpper, Qea M.Q e a φ ≤ 0)
    (hAssump2 : ∃ κe κaBar κphiLo κphiHi κphiphiBar : ℝ,
      (∀ e ∈ effortSet M.eLower M.eUpper, ∀ a,
        ∀ φ ∈ fundSet M.phiLower M.phiUpper, |Qe M.Q e a φ| < κe) ∧
      (∀ e ∈ effortSet M.eLower M.eUpper, ∀ a,
        ∀ φ ∈ fundSet M.phiLower M.phiUpper, Qa M.Q e a φ ≤ κaBar) ∧
      0 < κphiLo ∧
      (∀ e ∈ effortSet M.eLower M.eUpper, ∀ a,
        ∀ φ ∈ fundSet M.phiLower M.phiUpper, κphiLo ≤ Qphi M.Q e a φ) ∧
      (∀ e ∈ effortSet M.eLower M.eUpper, ∀ a,
        ∀ φ ∈ fundSet M.phiLower M.phiUpper, Qphi M.Q e a φ ≤ κphiHi) ∧
      (∀ e ∈ effortSet M.eLower M.eUpper, ∀ a,
        ∀ φ ∈ fundSet M.phiLower M.phiUpper, |Qphiphi M.Q e a φ| ≤ κphiphiBar)) :
    (∀ᵐ ω ∂P, ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun t => ∫ φ, g φ ∂(M.belief t ω)) atTop (𝓝 (g φInf))) ∧
    ∀ᵐ ω ∂P, Tendsto (fun t => M.act t ω) atTop (𝓝 (eStar φInf))

end

end WantedExt.Economics.OverconfidentLearningWanted
