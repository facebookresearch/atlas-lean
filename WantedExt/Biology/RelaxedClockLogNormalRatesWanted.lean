/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.LogNormal
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Independent and autocorrelated log-normal relaxed clocks -/

@[expose] public section

namespace WantedExt.Biology.RelaxedClockLogNormalRatesWanted

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal Topology

noncomputable section

/-- Nonnegative node ages decrease strictly from parent to child off the root. -/
def ValidAges {V : Type*} (parent : V → V) (root : V) (age : V → ℝ) : Prop :=
  (∀ v, 0 ≤ age v) ∧ ∀ v, v ≠ root → age v < age (parent v)

/-- The root-to-node path lists the non-root nodes at the ends of its branches. -/
def RootedPaths {V : Type*} (parent : V → V) (root : V) (path : V → List V) : Prop :=
  parent root = root ∧ path root = [] ∧
    ∀ v, v ≠ root → path v = path (parent v) ++ [v]

/-- AR node rates obtained from the root rate and accumulated Gaussian log increments. -/
def nodeRate {V Ω : Type*} (μ : ℝ) (path : V → List V) (Z : V → Ω → ℝ)
    (v : V) (ω : Ω) : ℝ :=
  μ * Real.exp ((path v).map (fun w => Z w ω)).sum

/-- An AR branch rate obtained by applying the endpoint rule to its parent and child rates. -/
def branchRate {V Ω : Type*} (F : ℝ → ℝ → ℝ) (parent : V → V) (μ : ℝ)
    (path : V → List V) (Z : V → Ω → ℝ) (w : V) (ω : Ω) : ℝ :=
  F (nodeRate μ path Z (parent w) ω) (nodeRate μ path Z w ω)

/-- The mean-preserving geometric Brownian clock with log-variance per unit time `v`. -/
def brownianRate {Ω : Type*} (μ : ℝ) (v : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  μ * Real.exp (Real.sqrt v * W t ω - (v : ℝ) * t / 2)

/-- The variance of two independent log rates under a specified conditional rate law. -/
def sisterVariance (ν : Measure ℝ) : ℝ :=
  variance (fun x : ℝ × ℝ => Real.log x.1 - Real.log x.2) (ν.prod ν)

/-- A site's probability, summing unobserved states on a finite rooted tree. -/
def siteLikelihood {V : Type*} [Fintype V] [DecidableEq V]
    (parent : V → V) (root : V) (leaves : Finset V) (π : Fin 4 → ℝ)
    (transition : V → Matrix (Fin 4) (Fin 4) ℝ) (observed : V → Fin 4) : ℝ :=
  ∑ states : V → Fin 4,
    if ∀ v ∈ leaves, states v = observed v then
      π (states root) * ∏ v ∈ univ.erase root, transition v (states (parent v)) (states v)
    else 0

/-- The sequence likelihood for independent sites, with a rate-scaled generator per branch. -/
def sequenceLikelihood {V : Type*} [Fintype V] [DecidableEq V]
    (parent : V → V) (root : V) (leaves : Finset V) (π : Fin 4 → ℝ)
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (age rate : V → ℝ)
    (data : List (V → Fin 4)) : ℝ :=
  (data.map (siteLikelihood parent root leaves π (fun v =>
    ctmcTransition (rate v • Q) (age (parent v) - age v)))).prod

/-- The same sequence model parametrized by substitution lengths instead of rates and ages. -/
def lengthLikelihood {V : Type*} [Fintype V] [DecidableEq V]
    (parent : V → V) (root : V) (leaves : Finset V) (π : Fin 4 → ℝ)
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (d : V → ℝ) (data : List (V → Fin 4)) : ℝ :=
  (data.map (siteLikelihood parent root leaves π (fun v => ctmcTransition Q (d v)))).prod

/-- Independent (IR) and autocorrelated (AR) log-normal relaxed molecular clocks on a finite
rooted time tree. The mean rate `μ` and log-variance parameter `v` are positive. IR branch
rates are independent with common log-normal law. AR node rates start at `μ` and multiply
independent Gaussian log increments with mean `-v Δt / 2` and variance `v Δt`.
The AR conditional log law and conditional rate mean are asserted at every edge. Every
root-to-tip path has the finite-dimensional laws of the mean-preserving geometric Brownian
clock, whose continuous paths, Gaussian log transitions, independent log increments and
conditional mean are also stated explicitly. Conditioning at a sister split is expressed
for each fixed positive split rate, with independent evolution after the split; its log
contrast variance is `2 v t`, tends to zero, and contrasts with the time-independent IR
variance `2 v`.

The tree has at least one branch, positive branch durations, and contemporaneous leaves
of age zero. Paths supply the unique ancestry; the root has no incoming branch. Endpoint
aggregation in AR is parametrized by any positive function of the two endpoint rates,
since no particular aggregation formula is specified. Sequence sites follow a stationary
finite-state CTMC with mean substitution rate one and are independent conditional on the
parameters. Its full tree likelihood factors through all products `r Δt`. Common positive
rescaling of rates and reciprocal rescaling of node ages gives distinct valid assignments
with identical products and likelihood. This is nonidentifiability from sequence likelihood
alone; time priors and fossil calibrations may distinguish these assignments.

Sources: M. dos Reis, G. F. Gunnell, J. Barba-Montoya, A. Wilkins, Z. Yang and A. D. Yoder,
"Using phylogenomic data to explore the effects of relaxed clocks and calibration strategies
on divergence time estimation: primates as a test case", Systematic Biology (2018),
https://doi.org/10.1093/sysbio/syy001, Methods: Rate Prior; Discussion: Clock Model.
B. Rannala and Z. Yang, "Inferring speciation times under an episodic molecular clock",
Systematic Biology (2007). -/
public theorem_wanted relaxedClockLogNormalRates
    {V Ω : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (parent : V → V) (root : V) (path : V → List V) (age : V → ℝ)
    (htree : RootedPaths parent root path) (hage : ValidAges parent root age)
    (hbranch : ∃ v, v ≠ root)
    (leaves : Finset V)
    (hleaves : ∀ w, w ∈ leaves ↔ ¬ ∃ v, v ≠ root ∧ parent v = w)
    (hleafAge : ∀ w ∈ leaves, age w = 0)
    (μ : ℝ) (hμ : 0 < μ) (v : ℝ≥0) (hv : 0 < v)
    (I Z : V → Ω → ℝ)
    (hImeas : ∀ w, Measurable (I w)) (hZmeas : ∀ w, Measurable (Z w))
    (hIRindep : iIndepFun (fun w : {w : V // w ≠ root} => I w) P)
    (hIRlaw : ∀ w, w ≠ root → HasLaw (I w)
      (logNormalMeasure (Real.log μ - (v : ℝ) / 2) v) P)
    (hARindep : iIndepFun Z P)
    (hARlaw : ∀ w, w ≠ root → HasLaw (Z w)
      (gaussianReal (-(v : ℝ) * (age (parent w) - age w) / 2)
        (v * Real.toNNReal (age (parent w) - age w))) P)
    (π : Fin 4 → ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hπ : ∀ a, 0 < π a) (hπsum : ∑ a, π a = 1)
    (hQ : IsRateMatrix Q) (hstationary : Matrix.vecMul π Q = 0)
    (hunit : ∑ a, π a * (-Q a a) = 1) :
    (∀ w, w ≠ root →
      (∀ᵐ ω ∂P, 0 < I w ω) ∧
      HasLaw (fun ω => Real.log (I w ω))
        (gaussianReal (Real.log μ - (v : ℝ) / 2) v) P ∧
      (∫ ω, I w ω ∂P) = μ ∧ variance (fun ω => Real.log (I w ω)) P = v) ∧
    (∀ ω, nodeRate μ path Z root ω = μ) ∧
    (∀ w ω, 0 < nodeRate μ path Z w ω) ∧
    (∀ w, w ≠ root →
      (∀ᵐ x ∂(P.map (nodeRate μ path Z (parent w))),
        condDistrib (fun ω => Real.log (nodeRate μ path Z w ω))
          (nodeRate μ path Z (parent w)) P x =
          gaussianReal (Real.log x - (v : ℝ) * (age (parent w) - age w) / 2)
            (v * Real.toNNReal (age (parent w) - age w))) ∧
      P[nodeRate μ path Z w | MeasurableSpace.comap
        (nodeRate μ path Z (parent w)) inferInstance] =ᵐ[P]
        nodeRate μ path Z (parent w) ∧
      variance (fun ω => Real.log (nodeRate μ path Z w ω) -
        Real.log (nodeRate μ path Z (parent w) ω)) P =
        (v : ℝ) * (age (parent w) - age w)) ∧
    (∀ F : ℝ → ℝ → ℝ, (∀ x y, 0 < x → 0 < y → 0 < F x y) →
      (∀ w ω, 0 < branchRate F parent μ path Z w ω) ∧
      ∀ (ω : Ω) (data : List (V → Fin 4)),
        sequenceLikelihood parent root leaves π Q age
          (fun w => branchRate F parent μ path Z w ω) data =
          lengthLikelihood parent root leaves π Q
            (fun w => branchRate F parent μ path Z w ω * (age (parent w) - age w)) data) ∧
    (∀ᵐ ω ∂P, ∀ data : List (V → Fin 4),
      sequenceLikelihood parent root leaves π Q age (fun w => I w ω) data =
        lengthLikelihood parent root leaves π Q
          (fun w => I w ω * (age (parent w) - age w)) data) ∧
    (∀ (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → (∀ t, Measurable (W t)) →
      (∀ᵐ ω ∂P, brownianRate μ v W 0 ω = μ ∧
        Continuous (fun t => brownianRate μ v W t ω)) ∧
      HasIndepIncrements (fun t ω => Real.log (brownianRate μ v W t ω)) P ∧
      (∀ s t : ℝ≥0, s ≤ t →
        (∀ᵐ x ∂(P.map (brownianRate μ v W s)),
          condDistrib (fun ω => Real.log (brownianRate μ v W t ω))
            (brownianRate μ v W s) P x =
            gaussianReal (Real.log x - (v : ℝ) * (t - s) / 2) (v * (t - s))) ∧
        P[brownianRate μ v W t | MeasurableSpace.comap
          (fun ω (u : Set.Iic s) => W u ω) inferInstance] =ᵐ[P]
          brownianRate μ v W s ∧
        variance (fun ω => Real.log (brownianRate μ v W t ω) -
          Real.log (brownianRate μ v W s ω)) P = (v : ℝ) * (t - s)) ∧
      (∀ (n : ℕ) (nodes : Fin (n + 1) → V), nodes 0 = root →
        (∀ i : Fin n, nodes i.succ ≠ root ∧ parent (nodes i.succ) = nodes i.castSucc) →
        nodes (Fin.last n) ∈ leaves →
        P.map (fun ω i => nodeRate μ path Z (nodes i) ω) =
          P.map (fun ω i => brownianRate μ v W
            (Real.toNNReal (age root - age (nodes i))) ω))) ∧
    (∀ a b, a ≠ root → b ≠ root → a ≠ b → parent a = parent b →
      ∀ t : ℝ≥0, age (parent a) - age a = t → age (parent b) - age b = t →
      ∀ᵐ x ∂(P.map (nodeRate μ path Z (parent a))),
        condDistrib (fun ω => (nodeRate μ path Z a ω, nodeRate μ path Z b ω))
          (nodeRate μ path Z (parent a)) P x =
          (logNormalMeasure (Real.log x - (v : ℝ) * t / 2) (v * t)).prod
            (logNormalMeasure (Real.log x - (v : ℝ) * t / 2) (v * t)) ∧
        variance (fun r : ℝ × ℝ => Real.log r.1 - Real.log r.2)
          (condDistrib (fun ω => (nodeRate μ path Z a ω, nodeRate μ path Z b ω))
            (nodeRate μ path Z (parent a)) P x) = 2 * (v : ℝ) * t) ∧
    (∀ x : ℝ, 0 < x → ∀ t : ℝ≥0,
      sisterVariance (logNormalMeasure (Real.log x - (v : ℝ) * t / 2) (v * t)) =
        2 * (v : ℝ) * t) ∧
    (∀ x : ℝ, 0 < x → Filter.Tendsto
      (fun t : ℝ≥0 => sisterVariance
        (logNormalMeasure (Real.log x - (v : ℝ) * t / 2) (v * t)))
      (𝓝 0) (𝓝 0)) ∧
    sisterVariance (logNormalMeasure (Real.log μ - (v : ℝ) / 2) v) = 2 * (v : ℝ) ∧
    (∀ a b, a ≠ root → b ≠ root → a ≠ b →
      variance (fun ω => Real.log (I a ω) - Real.log (I b ω)) P = 2 * (v : ℝ)) ∧
    (∀ (rate : V → ℝ) (hrate : ∀ w, w ≠ root → 0 < rate w),
      (∀ data : List (V → Fin 4),
        sequenceLikelihood parent root leaves π Q age rate data =
          lengthLikelihood parent root leaves π Q
            (fun w => rate w * (age (parent w) - age w)) data) ∧
      (∀ (age' rate' : V → ℝ), ValidAges parent root age' →
        (∀ w ∈ leaves, age' w = 0) → (∀ w, w ≠ root → 0 < rate' w) →
        (∀ w, w ≠ root → rate' w * (age' (parent w) - age' w) =
          rate w * (age (parent w) - age w)) →
        ∀ data : List (V → Fin 4),
          sequenceLikelihood parent root leaves π Q age' rate' data =
            sequenceLikelihood parent root leaves π Q age rate data) ∧
      (∀ c : ℝ, 0 < c → c ≠ 1 →
        ValidAges parent root (fun w => age w / c) ∧
        (∀ w ∈ leaves, age w / c = 0) ∧
        (∀ w, w ≠ root → 0 < c * rate w) ∧
        (fun w => age w / c) ≠ age ∧
        (∃ w, w ≠ root ∧ c * rate w ≠ rate w) ∧
        (∀ w, c * rate w * (age (parent w) / c - age w / c) =
          rate w * (age (parent w) - age w)) ∧
        ∀ data : List (V → Fin 4),
          sequenceLikelihood parent root leaves π Q (fun w => age w / c)
            (fun w => c * rate w) data =
            sequenceLikelihood parent root leaves π Q age rate data))

end

end WantedExt.Biology.RelaxedClockLogNormalRatesWanted
