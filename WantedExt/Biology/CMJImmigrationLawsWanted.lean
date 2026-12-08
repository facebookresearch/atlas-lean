/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SplittingTree
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Negative binomial and Gamma laws of a CMJ population with immigration
-/

@[expose] public section

namespace WantedExt.Biology.CMJImmigrationLawsWanted

open MeasureTheory ProbabilityTheory Filter Set Topology
open Domains.Biology.PopulationGenetics.SplittingTree
open scoped ENNReal NNReal

/-- **Survival of a splitting tree.** Individuals are alive at every nonnegative time. -/
def Survives (ω : Sample) : Prop :=
  ∀ t : ℝ, 0 ≤ t → popSize ω t ≠ 0

/-- **Malthusian limit of an immigrant family.** The limit of `e^{-η t} N_t` as
`t → ∞` when it exists, and `0` otherwise. On surviving families it is the almost sure
limit `E` of the source. -/
noncomputable def famLimit {Ω : Type*} (F : ℕ → Ω → Sample) (η : ℝ) (j : ℕ)
    (ω : Ω) : ℝ :=
  haveI := Classical.propDecidable
    (∃ L : ℝ, Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ))
      atTop (𝓝 L))
  if h : ∃ L : ℝ, Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ))
      atTop (𝓝 L)
  then Classical.choose h else 0

/-- **Index of the `i`-th surviving family.** The least family index, then the least index
above the previous one, whose tree survives. It is `0` when fewer than `i + 1` families
survive (a null event under the hypotheses). -/
noncomputable def survIdx {Ω : Type*} (F : ℕ → Ω → Sample) : ℕ → Ω → ℕ
  | 0, ω =>
    haveI : DecidablePred (fun j => Survives (F j ω)) :=
      fun j => Classical.propDecidable (Survives (F j ω))
    haveI := Classical.propDecidable (∃ j, Survives (F j ω))
    if h : ∃ j, Survives (F j ω) then Nat.find h else 0
  | i + 1, ω =>
    haveI : DecidablePred (fun j => survIdx F i ω < j ∧ Survives (F j ω)) :=
      fun j => Classical.propDecidable (survIdx F i ω < j ∧ Survives (F j ω))
    haveI := Classical.propDecidable (∃ j, survIdx F i ω < j ∧ Survives (F j ω))
    if h : ∃ j, survIdx F i ω < j ∧ Survives (F j ω) then Nat.find h else 0

/-- **Immigration time of the `i`-th surviving family.** The time `T^{(i)}`: the arrival
time of its immigration, with families indexed from `0`. -/
noncomputable def survBirth {Ω : Type*} (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample)
    (i : ℕ) (ω : Ω) : ℝ :=
  PoissonProcess.arrivalTime T (survIdx F i ω + 1) ω

/-- **Malthusian limit of the `i`-th surviving family.** The limit `E_i`. -/
noncomputable def survLim {Ω : Type*} (F : ℕ → Ω → Sample) (η : ℝ) (i : ℕ)
    (ω : Ω) : ℝ :=
  famLimit F η (survIdx F i ω) ω

/-- **Survival mark of a family.** The mark of each family, for Poisson thinning. -/
noncomputable def survMark {Ω : Type*} (F : ℕ → Ω → Sample) (j : ℕ) (ω : Ω) : Bool :=
  haveI := Classical.propDecidable (Survives (F j ω))
  decide (Survives (F j ω))

/-- **Total population with immigration.** The total number `I(t)` of individuals alive at
time `t` across the families that immigrated by time `t`: family `i` contributes its size
at age `t - S_{i+1}`, where `S_{i+1}` is its immigration time. -/
noncomputable def immTotal {Ω : Type*} (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample)
    (t : ℝ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range (PoissonProcess.count T t.toNNReal ω),
    popSize (F i ω) (t - PoissonProcess.arrivalTime T (i + 1) ω)

/-- **Negative binomial and Gamma laws of a CMJ population with immigration.** Immigrants
arrive at the points of a Poisson process of rate `θ > 0` (i.i.d. exponential interarrival
times `T`), each founding an independent splitting tree (`F i`, of law `measure PV hb hν`
for a lifetime law `PV` on `ℝ≥0∞` and birth rate `b > 0`), independent of the immigration.
Write `Λ = b • PV` for the lifespan measure (the source's `Λ`), `ψ = laplaceExponent Λ`
with unique positive root `η` (the Malthusian parameter) and `c = ψ'(η) > 0`, and `W` for
its scale function (`IsScaleFunction`). Supercriticality is `1 < ∫⁻ r, r ∂Λ` (the source's
`m > 1`), stated with the lower Lebesgue integral so lifetime laws with infinite mean
(`m = ∞`) are included; the source assumes only finite mass of `Λ`. Assume that a single
family goes extinct with probability `1 - η / b` (`hEXT`), that on survival `e^{-η t} N_t`
converges almost surely (`hLIM`), and that its limit `E` satisfies
`P(E ∈ A, survival) = (η / b) Exp(c)(A)` (`hElaw`). These are the source's Proposition
2.1(i), taken here as hypotheses. With `I(t) = immTotal T F t` the total population at
time `t`, `T^{(i)} = survBirth T F i` the birth dates of the surviving families and
`E_i = survLim F η i` their Malthusian limits:

1. for every `t > 0`, `I(t)` is negative binomial with parameters `1 - W(t)^{-1}` and
  `θ / b`: `E[s^{I(t)}] = (W(t)^{-1} / (1 - s (1 - W(t)^{-1})))^{θ / b}` for `s ∈ [0, 1]`;
2. almost surely, `e^{-η t} I(t)` converges to `Σ_i e^{-η T^{(i)}} E_i =: I`, the `E_i` are
  i.i.d. copies of `E` independent of `(T^{(i)})`, and `I ~ Γ(θ / b, c)`; moreover the
  surviving-family births form a Poisson process of rate `θ η / b`.

The trees carry independent mutation data at an arbitrary rate `ν > 0`, which the
population counts do not read. `PV {∞} = 0`, `η < b` and `1 ≤ W` on `[0, ∞)` supply the
source's standing conditions (finite lifetimes, a survival probability below one, and the
scale function above its initial value `1`). Indices start at `0`, so the sum runs over
`i = 0, 1, …` rather than the source's `i ≥ 1`.

Source: Mathieu Richard, "Limit theorems for supercritical age-dependent branching
processes with neutral immigration", arXiv (2010), Section 2 (splitting trees, Proposition
2.1, Theorem 2.3), Sections 3–4 (spine decomposition, Lemmas 3.1–4.2),
https://doi.org/10.48550/arXiv.1007.5428. Published version: Advances in Applied
Probability 43(1) (2011), 276–300, https://doi.org/10.1239/aap/1300198523; locators above
refer to the arXiv version. -/
theorem_wanted cmj_immigration_negbinom_gamma
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    (hPV0 : PV {0} = 0) (hPVinf : PV {∞} = 0)
    {b θ : ℝ} (hb : 0 < b) (hθ : 0 < θ)
    {ν : ℝ} (hν : 0 < ν)
    (T : ℕ → Ω → ℝ) (F : ℕ → Ω → Sample)
    (hT : ∀ i, HasLaw (T i) (expMeasure θ) P)
    (hTind : iIndepFun T P)
    (hF : ∀ i, HasLaw (F i) (measure PV hb hν) P)
    (hFind : iIndepFun F P)
    (hTF : IndepFun (fun ω i => T i ω) (fun ω i => F i ω) P)
    {η c : ℝ} (hη : 0 < η)
    (hψ : laplaceExponent (ENNReal.ofReal b • PV) η = 0)
    (huniq : ∀ x, 0 < x → laplaceExponent (ENNReal.ofReal b • PV) x = 0 → x = η)
    (hc : c = deriv (laplaceExponent (ENNReal.ofReal b • PV)) η) (hc0 : 0 < c)
    (hsuper : 1 < ∫⁻ r, r ∂(ENNReal.ofReal b • PV))
    (hηb : η < b)
    (hEXT : ∀ j, P.real {ω | ¬ Survives (F j ω)} = 1 - η / b)
    (hLIM : ∀ j, ∀ᵐ ω ∂P, Survives (F j ω) →
      Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (popSize (F j ω) t : ℝ)) atTop
        (𝓝 (famLimit F η j ω)))
    (hElaw : ∀ j, ∀ A : Set ℝ, MeasurableSet A →
      P.real ({ω | famLimit F η j ω ∈ A} ∩ {ω | Survives (F j ω)}) =
        (η / b) * (expMeasure c).real A)
    {W : ℝ → ℝ} (hW : IsScaleFunction (ENNReal.ofReal b • PV) W)
    (hWmono : MonotoneOn W (Ici 0))
    (hW1 : ∀ t, 0 ≤ t → 1 ≤ W t) :
    (∀ t, 0 < t → ∀ s, s ∈ Icc (0 : ℝ) 1 →
      MathlibExt.Probability.pgf (immTotal T F t) P s =
        ((W t)⁻¹ / (1 - s * (1 - (W t)⁻¹))) ^ (θ / b)) ∧
    (∀ᵐ ω ∂P, Summable
        (fun i => Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω) ∧
      Tendsto (fun t : ℝ => Real.exp (-(η * t)) * (immTotal T F t ω : ℝ)) atTop
        (𝓝 (∑' i, Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω))) ∧
    (∀ i, HasLaw (survLim F η i) (expMeasure c) P) ∧
    iIndepFun (survLim F η) P ∧
    IndepFun (fun ω i => survLim F η i ω) (fun ω i => survBirth T F i ω) P ∧
    HasLaw (fun ω => ∑' i, Real.exp (-(η * survBirth T F i ω)) * survLim F η i ω)
      (gammaMeasure (θ / b) c) P ∧
    IsPoissonProcess (PoissonProcess.thinning (PoissonProcess.count T) (survMark F))
      ⟨θ * η / b, by positivity⟩ P

end WantedExt.Biology.CMJImmigrationLawsWanted
