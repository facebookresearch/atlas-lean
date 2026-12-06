/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.GrowthOptimalStateDependentWanted

open MeasureTheory ProbabilityTheory Filter Topology

/-- Mean offspring for a generation with a shared offspring pair. -/
def fitness (q : ℝ) (x : ℝ × ℝ) : ℝ := q * x.1 + (1 - q) * x.2

/-- A measurable inherited probability of choosing action `a`. -/
def IsBehavior {𝓘 : Type*} [MeasurableSpace 𝓘] (f : 𝓘 → ℝ) : Prop :=
  Measurable f ∧ ∀ s, f s ∈ Set.Icc 0 1

/-- Observe a shifted environmental history; the information space need not be numeric. -/
def information {Ω 𝓘 : Type*} (observe : (ℤ → ℝ) → 𝓘) (Z : Ω → ℤ → ℝ)
    (t : ℕ) (ω : Ω) : 𝓘 := observe (fun k => Z ω (k + (t : ℤ)))

/-- Population of a type initially present in size one, under systematic environmental risk. -/
noncomputable def population {Ω 𝓘 : Type*} (observe : (ℤ → ℝ) → 𝓘)
    (Z : Ω → ℤ → ℝ) (X : ℕ → Ω → ℝ × ℝ) (f : 𝓘 → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ∏ t ∈ Finset.range T, fitness (f (information observe Z t ω)) (X t ω)

/-- Expected log fitness under the stationary joint law of offspring and information. -/
noncomputable def growthRate {Ω 𝓘 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (observe : (ℤ → ℝ) → 𝓘) (Z : Ω → ℤ → ℝ) (X : ℕ → Ω → ℝ × ℝ)
    (f : 𝓘 → ℝ) : ℝ :=
  ∫ ω, Real.log (fitness (f (information observe Z 0 ω)) (X 0 ω)) ∂P

/-- One conditional offspring distribution defines the objective for every probability `q`. -/
noncomputable def conditionalObjective {𝓘 : Type*} [MeasurableSpace 𝓘]
    (κ : Kernel 𝓘 (ℝ × ℝ)) (s : 𝓘) (q : ℝ) : ℝ :=
  ∫ x, Real.log (fitness q x) ∂κ s

/-- Pointwise maximization over all binary action probabilities. -/
def ConditionalMax {𝓘 : Type*} [MeasurableSpace 𝓘]
    (κ : Kernel 𝓘 (ℝ × ℝ)) (s : 𝓘) (q : ℝ) : Prop :=
  ∀ r ∈ Set.Icc (0 : ℝ) 1, conditionalObjective κ s r ≤ conditionalObjective κ s q

/-- Growth optimality among all measurable behaviors, including constant behaviors. -/
def GrowthOptimal {Ω 𝓘 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓘]
    (P : Measure Ω) (observe : (ℤ → ℝ) → 𝓘) (Z : Ω → ℤ → ℝ)
    (X : ℕ → Ω → ℝ × ℝ) (f : 𝓘 → ℝ) : Prop :=
  ∀ g, IsBehavior g → growthRate P observe Z X g ≤ growthRate P observe Z X f

/-- Ratio expectations retain infinite values. The endpoint inequalities include equality;
an interior root uses a genuinely integrable score. No uniqueness is asserted. -/
def EndpointOrRoot (μ : Measure (ℝ × ℝ)) (q : ℝ) : Prop :=
  (q = 1 ∧ (∫⁻ x, ENNReal.ofReal (x.2 / x.1) ∂μ) ≤ 1) ∨
  (q = 0 ∧ (∫⁻ x, ENNReal.ofReal (x.1 / x.2) ∂μ) ≤ 1) ∨
  (0 < q ∧ q < 1 ∧
    1 ≤ (∫⁻ x, ENNReal.ofReal (x.1 / x.2) ∂μ) ∧
    1 ≤ (∫⁻ x, ENNReal.ofReal (x.2 / x.1) ∂μ) ∧
    Integrable (fun x => (x.1 - x.2) / fitness q x) μ ∧
    (∫ x, (x.1 - x.2) / fitness q x ∂μ) = 0)

/-- Expected log fitness in the river–plateau model. `ENNReal.log 0 = ⊥` and
multiplication in `EReal` supplies `0 log 0 = 0`. -/
noncomputable def riverPlateauGrowth (p c q : ℝ) : EReal :=
  (p : EReal) * ENNReal.log (ENNReal.ofReal (q * c)) +
    ((1 - p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((1 - q) * c))

/-- **Growth-optimal state-dependent behavior in a binary choice model.**
In the multiplicative population model, normalized log population converges almost surely to
expected log fitness, and a type of smaller growth rate vanishes relative to a larger one.
Conditional expected log fitness is maximized almost everywhere exactly by growth-optimal
behaviors; maximization at every information value therefore suffices. Conditional reciprocal
ratio expectations are extended nonnegative integrals. A ratio strictly below one forces the
corresponding pure action. When both ratios are at least one, an optimum is an integrable
interior score root or an endpoint with its reciprocal ratio equal to one.
Trivial information recovers constant bet-hedging. In the river–plateau example, zero offspring
are allowed, the growth rate uses the extinction logarithm and `0 log 0 = 0`, and probability
matching is optimal for every `p ∈ [0,1]`.

The real-valued environmental state is represented by a two-sided stationary ergodic history;
`observe` is a measurable information map on that history, so it can encode past-state memory.
Offspring are independent conditional on the entire state history, with the same state-indexed
law at each generation. Information and state are distinct. Standard Borel spaces and
measurability make the conditional laws and measurable optimization precise. The marginal and
state-conditional second moments are explicit; conditional state moments are automatic because
the state is fixed when conditioning on it. One regular conditional offspring kernel given
information supplies a common full-measure set for all action probabilities. The river–plateau
refinement uses a stationary ergodic two-state process, expressed by ergodicity of the shift
on its full process law, and does not assume positive offspring.

Source: A. W. Lo and R. Zhang, "The evolutionary origin of Bayesian heuristics and finite memory",
iScience 24(8):102853 (2021), doi:10.1016/j.isci.2021.102853, equations (1), (2), (5), (6),
(13)–(19), Assumptions 1–4 and Propositions 1–3 (STAR Methods), the river–plateau example following
Proposition 1, and the finite-memory discussion with Assumption 5 and equations (23)–(28). -/
public theorem_wanted growth_optimal_state_dependent
    {Ω 𝓘 : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace 𝓘] [StandardBorelSpace 𝓘]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℤ → ℝ) (hZ : Measurable Z)
    (observe : (ℤ → ℝ) → 𝓘) (hobserve : Measurable observe)
    (hstationary : Ergodic (fun z : ℤ → ℝ => fun k => z (k + 1)) (P.map Z))
    (X : ℕ → Ω → ℝ × ℝ) (hX : ∀ t, Measurable (X t))
    (K : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel K]
    (hstateLaw : ∀ t : ℕ, HasCondDistrib (X t) Z
      (K.comap (fun z : ℤ → ℝ => z (t : ℤ)) (measurable_pi_apply (t : ℤ))) P)
    (hindependent : iCondIndepFun (MeasurableSpace.comap Z inferInstance) hZ.comap_le X P)
    (hmarginal : ∀ t : ℕ,
      MemLp (fun ω => Z ω (t : ℤ)) 2 P ∧ MemLp (X t) 2 P ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, MemLp (fun ω => Real.log (fitness q (X t ω))) 2 P)
    (hconditional : ∀ᵐ z ∂P.map (fun ω => Z ω 0),
      (∀ᵐ x ∂K z, 0 < x.1 ∧ 0 < x.2) ∧ MemLp (fun x : ℝ × ℝ => x) 2 (K z) ∧
      ∀ q ∈ Set.Icc (0 : ℝ) 1, MemLp (fun x => Real.log (fitness q x)) 2 (K z))
    (κ : Kernel 𝓘 (ℝ × ℝ)) [IsMarkovKernel κ]
    (hinformationLaw : HasCondDistrib (X 0) (information observe Z 0) κ P) :
    (∀ f, IsBehavior f → ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ => Real.log (population observe Z X f T ω) / (T : ℝ))
        atTop (𝓝 (growthRate P observe Z X f))) ∧
    (∀ f g, IsBehavior f → IsBehavior g →
      growthRate P observe Z X g < growthRate P observe Z X f → ∀ᵐ ω ∂P,
      Tendsto (fun T : ℕ => population observe Z X g T ω / population observe Z X f T ω)
        atTop (𝓝 0)) ∧
    (∀ f, IsBehavior f →
      (∀ s, ConditionalMax κ s (f s)) → GrowthOptimal P observe Z X f) ∧
    (∀ f, IsBehavior f → (GrowthOptimal P observe Z X f ↔
      ∀ᵐ s ∂P.map (information observe Z 0), ConditionalMax κ s (f s))) ∧
    (∀ᵐ s ∂P.map (information observe Z 0), ∀ q ∈ Set.Icc (0 : ℝ) 1,
      (ConditionalMax κ s q ↔ EndpointOrRoot (κ s) q) ∧
      ((∫⁻ x, ENNReal.ofReal (x.2 / x.1) ∂κ s) < 1 → ConditionalMax κ s q → q = 1) ∧
      ((∫⁻ x, ENNReal.ofReal (x.1 / x.2) ∂κ s) < 1 → ConditionalMax κ s q → q = 0)) ∧
    (∀ s₀ : 𝓘, (∀ z, observe z = s₀) → ∀ f, IsBehavior f →
      growthRate P observe Z X f = growthRate P observe Z X (fun _ => f s₀) ∧
      (GrowthOptimal P observe Z X f ↔ ∀ q ∈ Set.Icc (0 : ℝ) 1,
        growthRate P observe Z X (fun _ => q) ≤ growthRate P observe Z X (fun _ => f s₀))) ∧
    (∀ p c : ℝ, p ∈ Set.Icc 0 1 → 0 < c →
      (∀ q ∈ Set.Icc (0 : ℝ) 1, riverPlateauGrowth p c q ≤ riverPlateauGrowth p c p) ∧
      (∀ q ∈ Set.Icc (0 : ℝ) 1,
        (∀ {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
          (Y : ℕ → Ω' → Bool), (∀ t, Measurable (Y t)) →
          Ergodic (fun y : ℕ → Bool => fun t => y (t + 1))
            (Q.map (fun ω => fun t => Y t ω)) →
          (∀ t, Q.real {ω | Y t ω = true} = p) → ∀ᵐ ω ∂Q,
          Tendsto (fun T : ℕ => (1 / (T : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
            (∏ t ∈ Finset.range T, if Y t ω then q * c else (1 - q) * c)))
            atTop (𝓝 (riverPlateauGrowth p c q)))))

end WantedExt.Biology.GrowthOptimalStateDependentWanted
