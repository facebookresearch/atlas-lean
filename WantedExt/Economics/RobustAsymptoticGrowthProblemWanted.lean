/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

namespace WantedExt.Economics.RobustAsymptoticGrowthProblemWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

abbrev Space (d : ℕ) := Fin d → ℝ

def LocallyC2Alpha (d : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ≥0) (A : Set (Space d)) (f : Space d → F) : Prop :=
  ContDiffOn ℝ 2 f A ∧ ∀ x ∈ A, ∃ U : Set (Space d),
    IsOpen U ∧ x ∈ U ∧ U ⊆ A ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDerivWithin ℝ 2 f A) U

def HasC2AlphaBoundary (d : ℕ) (α : ℝ≥0) (A : Set (Space d)) : Prop :=
  ∀ x ∈ frontier A, ∃ e : OpenPartialHomeomorph (Space d) (Space d),
    x ∈ e.source ∧ LocallyC2Alpha d α e.source e ∧
      LocallyC2Alpha d α e.target e.symm ∧ ∃ i : Fin d,
        e x i = 0 ∧ ∀ y ∈ e.source, (y ∈ A ↔ 0 < e y i)

def StandingAssumption (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d)) : Prop :=
  0 < d ∧ IsOpen E ∧ IsConnected E ∧
    (∀ x ∈ E, (c x).PosDef) ∧ ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
      (∀ i j, LocallyC2Alpha d α E (fun x => c x i j)) ∧
      E = ⋃ n, Eₙ n ∧ ∀ n, Bornology.IsBounded (Eₙ n) ∧
        IsOpen (Eₙ n) ∧ IsConnected (Eₙ n) ∧ HasC2AlphaBoundary d α (Eₙ n) ∧
        closure (Eₙ n) ⊆ Eₙ (n + 1)

abbrev Path (d : ℕ) (E : Set (Space d)) := C(ℝ≥0, OnePoint E)

noncomputable def exitTime (d : ℕ) (E : Set (Space d))
    (Eₙ : ℕ → Set (Space d)) (n : ℕ) (ω : Path d E) : ℝ≥0∞ :=
  sInf {u | ∃ t : ℝ≥0, u = (t : ℝ≥0∞) ∧
    ¬ ∃ x : E, ω t = OnePoint.some x ∧ (x : Space d) ∈ Eₙ n}

noncomputable def explosionTime (d : ℕ) (E : Set (Space d))
    (Eₙ : ℕ → Set (Space d)) (ω : Path d E) : ℝ≥0∞ :=
  ⨆ n, exitTime d E Eₙ n ω

abbrev Omega (d : ℕ) (E : Set (Space d)) (Eₙ : ℕ → Set (Space d)) :=
  {ω : Path d E // ∀ t : ℝ≥0,
    explosionTime d E Eₙ ω ≤ (t : ℝ≥0∞) → ω t = OnePoint.infty}

def coordinate (d : ℕ) (E : Set (Space d)) (Eₙ : ℕ → Set (Space d))
    (t : ℝ≥0) (ω : Omega d E Eₙ) : OnePoint E := ω.val t

@[instance_reducible]
noncomputable def rawSigma (d : ℕ) (E : Set (Space d))
    (Eₙ : ℕ → Set (Space d)) (t : ℝ≥0) : MeasurableSpace (Omega d E Eₙ) :=
  ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), (borel (OnePoint E)).comap (coordinate d E Eₙ u)

@[instance_reducible]
noncomputable def canonicalSigma (d : ℕ) (E : Set (Space d))
    (Eₙ : ℕ → Set (Space d)) : MeasurableSpace (Omega d E Eₙ) :=
  ⨆ t : ℝ≥0, rawSigma d E Eₙ t

noncomputable instance omegaMeasurableSpace (d : ℕ) (E : Set (Space d))
    (Eₙ : ℕ → Set (Space d)) : MeasurableSpace (Omega d E Eₙ) :=
  canonicalSigma d E Eₙ

theorem rawSigma_mono (d : ℕ) (E : Set (Space d)) (Eₙ : ℕ → Set (Space d)) :
    Monotone (rawSigma d E Eₙ) := by
  intro s t hst
  exact iSup_le fun u => iSup_le fun hus =>
    le_iSup_of_le u (le_iSup_of_le (hus.trans hst) le_rfl)

theorem rawSigma_le (d : ℕ) (E : Set (Space d)) (Eₙ : ℕ → Set (Space d))
    (t : ℝ≥0) : rawSigma d E Eₙ t ≤ canonicalSigma d E Eₙ :=
  le_iSup (rawSigma d E Eₙ) t

noncomputable def naturalFiltration (d : ℕ) (E : Set (Space d))
    (Eₙ : ℕ → Set (Space d)) : Filtration ℝ≥0 (canonicalSigma d E Eₙ) :=
  ⟨rawSigma d E Eₙ, rawSigma_mono d E Eₙ, rawSigma_le d E Eₙ⟩

noncomputable def filtration (d : ℕ) (E : Set (Space d))
    (Eₙ : ℕ → Set (Space d)) : Filtration ℝ≥0 (canonicalSigma d E Eₙ) :=
  (naturalFiltration d E Eₙ).rightCont

def stateValue (d : ℕ) (E : Set (Space d)) (f : Space d → ℝ) (x : OnePoint E) : ℝ :=
  OnePoint.elim x 0 (fun y => f y.val)

noncomputable def generator (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (f : Space d → ℝ) (x : Space d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, c x i j *
    iteratedFDerivWithin ℝ 2 f E x ![Pi.single i 1, Pi.single j 1]

noncomputable def stopTime (d : ℕ) (E : Set (Space d))
    (Eₙ : ℕ → Set (Space d)) (n : ℕ) (t : ℝ≥0) (ω : Omega d E Eₙ) : ℝ≥0 :=
  (min (t : ℝ≥0∞) (exitTime d E Eₙ n ω.val)).toNNReal

noncomputable def martingaleProblemProcess (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d))
    (n : ℕ) (f : Space d → ℝ) (t : ℝ≥0) (ω : Omega d E Eₙ) : ℝ :=
  stateValue d E f (coordinate d E Eₙ (stopTime d E Eₙ n t ω) ω) -
    ∫ s in (0 : ℝ)..(stopTime d E Eₙ n t ω : ℝ),
      stateValue d E (generator d E c f) (coordinate d E Eₙ s.toNNReal ω)

def IsGeneralizedMartingaleLaw (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d))
    (x : E) (P : Measure (Omega d E Eₙ)) : Prop :=
  IsProbabilityMeasure P ∧ P {ω | coordinate d E Eₙ 0 ω = OnePoint.some x} = 1 ∧
    ∀ n f, ContDiffOn ℝ 2 f E →
      Martingale (martingaleProblemProcess d E c Eₙ n f) (filtration d E Eₙ) P

def IsProbabilityLiminf (d : ℕ) (E : Set (Space d)) (Eₙ : ℕ → Set (Space d))
    (P : Measure (Omega d E Eₙ)) (ξ : ℝ≥0 → Omega d E Eₙ → ℝ)
    (Y : Omega d E Eₙ → EReal) : Prop :=
  Measurable Y ∧
    (∀ χ : Omega d E Eₙ → ℝ, Measurable χ →
      Tendsto (fun t => P {ω | χ ω ≤ ξ t ω}) atTop (𝓝 1) →
        ∀ᵐ ω ∂P, (χ ω : EReal) ≤ Y ω) ∧
    ∀ Z : Omega d E Eₙ → EReal, Measurable Z →
      (∀ χ : Omega d E Eₙ → ℝ, Measurable χ →
        Tendsto (fun t => P {ω | χ ω ≤ ξ t ω}) atTop (𝓝 1) →
          ∀ᵐ ω ∂P, (χ ω : EReal) ≤ Z ω) → ∀ᵐ ω ∂P, Y ω ≤ Z ω

noncomputable def logRate (d : ℕ) (E : Set (Space d)) (Eₙ : ℕ → Set (Space d))
    (ξ : ℝ≥0 → Omega d E Eₙ → ℝ) (t : ℝ≥0) (ω : Omega d E Eₙ) : ℝ :=
  (t : ℝ)⁻¹ * Real.log (ξ t ω)

noncomputable def bracketDensity (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d))
    (θ : ℝ≥0 → Omega d E Eₙ → Space d) (t : ℝ≥0) (ω : Omega d E Eₙ) : ℝ :=
  stateValue d E (fun x => ∑ i, ∑ j, θ t ω i * c x i j * θ t ω j)
    (coordinate d E Eₙ t ω)

noncomputable def bracketIntegral (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d))
    (θ : ℝ≥0 → Omega d E Eₙ → Space d) (n : ℕ) (t : ℝ≥0) (ω : Omega d E Eₙ) : ℝ :=
  ∫ s in (0 : ℝ)..(stopTime d E Eₙ n t ω : ℝ), bracketDensity d E c Eₙ θ s.toNNReal ω

noncomputable def crossBracketIntegral (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d))
    (θ : ℝ≥0 → Omega d E Eₙ → Space d) (i : Fin d) (n : ℕ)
    (t : ℝ≥0) (ω : Omega d E Eₙ) : ℝ :=
  ∫ s in (0 : ℝ)..(stopTime d E Eₙ n t ω : ℝ),
    stateValue d E (fun x => ∑ j, c x i j * θ s.toNNReal ω j)
      (coordinate d E Eₙ s.toNNReal ω)

def IsStochasticIntegral (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d))
    (Q : Measure (Omega d E Eₙ)) (θ : ℝ≥0 → Omega d E Eₙ → Space d)
    (Z : ℝ≥0 → Omega d E Eₙ → ℝ) : Prop :=
  IsStronglyPredictable (filtration d E Eₙ) θ ∧
    Adapted (filtration d E Eₙ) Z ∧
    (∀ n t, ∀ᵐ ω ∂Q, IntegrableOn
      (fun s : ℝ => bracketDensity d E c Eₙ θ s.toNNReal ω)
      (Icc 0 (stopTime d E Eₙ n t ω : ℝ))) ∧
    (∀ᵐ ω ∂Q, Z 0 ω = 0) ∧ ∀ n,
      (∀ᵐ ω ∂Q, Continuous (fun t => Z (stopTime d E Eₙ n t ω) ω)) ∧
      Locally (fun M => Martingale M (filtration d E Eₙ) Q) (filtration d E Eₙ)
        (fun t ω => Z (stopTime d E Eₙ n t ω) ω) Q ∧
      Locally (fun M => Martingale M (filtration d E Eₙ) Q) (filtration d E Eₙ)
        (fun t ω => Z (stopTime d E Eₙ n t ω) ω ^ 2 - bracketIntegral d E c Eₙ θ n t ω) Q ∧
      ∀ i, Locally (fun M => Martingale M (filtration d E Eₙ) Q) (filtration d E Eₙ)
        (fun t ω => Z (stopTime d E Eₙ n t ω) ω *
          stateValue d E (fun x => x i)
            (coordinate d E Eₙ (stopTime d E Eₙ n t ω) ω) -
          crossBracketIntegral d E c Eₙ θ i n t ω) Q

structure GrowthData (d : ℕ) (E : Set (Space d)) (Eₙ : ℕ → Set (Space d)) where
  laws : E → Measure (Omega d E Eₙ)
  referenceLaw : Measure (Omega d E Eₙ)
  models : Set (Measure (Omega d E Eₙ))
  probabilityLiminf : Measure (Omega d E Eₙ) →
    (ℝ≥0 → Omega d E Eₙ → ℝ) → Omega d E Eₙ → EReal
  growth : (ℝ≥0 → Omega d E Eₙ → ℝ) → Measure (Omega d E Eₙ) → EReal
  wealth : Set (ℝ≥0 → Omega d E Eₙ → ℝ)
  eigenfunctions : ℝ → Set (Space d → ℝ)
  principalEigenvalue : ℝ
  normalizedEigenfunction : Space d → ℝ
  robustModels : Set (Measure (Omega d E Eₙ))

def SpecifiesGrowthProblem (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d))
    (x₀ : E) (S : GrowthData d E Eₙ) : Prop :=
  (∀ x, IsGeneralizedMartingaleLaw d E c Eₙ x (S.laws x) ∧
    ∀ P, IsGeneralizedMartingaleLaw d E c Eₙ x P → P = S.laws x) ∧
  S.referenceLaw = S.laws x₀ ∧
  (∀ P, P ∈ S.models ↔ IsProbabilityMeasure P ∧
    (∀ t, P.trim ((filtration d E Eₙ).le t) ≪ S.referenceLaw.trim ((filtration d E Eₙ).le t)) ∧
    P {ω | explosionTime d E Eₙ ω.val < ⊤} = 0) ∧
  (∀ P ∈ S.models, ∀ ξ, Adapted (filtration d E Eₙ) ξ →
    IsProbabilityLiminf d E Eₙ P ξ (S.probabilityLiminf P ξ)) ∧
  (∀ P ∈ S.models, ∀ ξ, Adapted (filtration d E Eₙ) ξ →
    (∀ t, P {ω | 0 < ξ t ω} = 1) → S.growth ξ P =
      sSup {r : EReal | ∃ γ : ℝ, r = (γ : EReal) ∧
        ∀ᵐ ω ∂P, (γ : EReal) ≤ S.probabilityLiminf P (logRate d E Eₙ ξ) ω}) ∧
  (∀ V, V ∈ S.wealth ↔ Adapted (filtration d E Eₙ) V ∧ ∃ θ Z,
    IsStochasticIntegral d E c Eₙ S.referenceLaw θ Z ∧
    (∀ᵐ ω ∂S.referenceLaw, ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < explosionTime d E Eₙ ω.val → V t ω = 1 + Z t ω) ∧
    (∀ᵐ ω ∂S.referenceLaw, ∀ t : ℝ≥0, 0 ≤ V t ω)) ∧
  (∀ lam η, η ∈ S.eigenfunctions lam ↔ ContDiffOn ℝ 2 η E ∧
    (∀ x ∈ E, generator d E c η x = -lam * η x) ∧ (∀ x ∈ E, 0 < η x)) ∧
  (S.principalEigenvalue : EReal) =
    sSup {r : EReal | ∃ lam : ℝ, r = (lam : EReal) ∧ (S.eigenfunctions lam).Nonempty} ∧
  S.normalizedEigenfunction ∈ S.eigenfunctions S.principalEigenvalue ∧
  S.normalizedEigenfunction x₀.val = 1 ∧
  ∀ P, P ∈ S.robustModels ↔ P ∈ S.models ∧
    ∀ᵐ ω ∂P, 0 ≤ S.probabilityLiminf P
      (logRate d E Eₙ (fun t ω => stateValue d E S.normalizedEigenfunction
        (coordinate d E Eₙ t ω))) ω

/-- **Robust asymptotic growth problem.** For an open connected domain `E` in
`ℝ^d`, `d > 0`, a symmetric positive-definite covariance `c` with locally
`C^{2,α}` coefficients for some `0 < α ≤ 1`, and a bounded open connected
`C^{2,α}` exhaustion with `closure Eₙ ⊆ Eₙ₊₁`, define the growth-problem data
`S` by the following conditions. The canonical paths are continuous in
`OnePoint E` and absorbed at `ζ = sup n, τₙ`, where `τₙ` is the first exit time
from `Eₙ`; `ℱₜ` is the right-continuation of the coordinate filtration and
`ℱ` is the sigma-algebra generated by all coordinates.

`L f = (1/2) ∑ i,j, cᵢⱼ ∂ᵢⱼ f`. The family `(Qₓ)`, `x ∈ E`, consists of the
unique probabilities with `X₀ = x` almost surely for which
`f(X_{t∧τₙ}) - ∫₀^{t∧τₙ} Lf(Xₛ) ds` is an `ℱₜ`-martingale for every `n` and
every `f ∈ C²(E)`. Set `Q = Qₓ₀` for the given `x₀ ∈ E`, and
`Π = {P | P` is a probability, `P|ℱₜ ≪ Q|ℱₜ` for every `t`, `P[ζ < ∞] = 0}`.

For `P ∈ Π` and adapted real `ξ`, `P-liminf ξ` is the `ℱ`-measurable,
extended-real almost-sure least upper bound of all `ℱ`-measurable real random
variables `χ` with `P[ξₜ ≥ χ] → 1` as `t → ∞`. If additionally
`P[ξₜ > 0] = 1` for every `t`, then
`g(ξ; P) = sup {γ : ℝ | γ ≤ P-liminf (t⁻¹ log ξₜ) P-almost surely}`.

`𝒱` consists of adapted real processes `V` for which there are a predictable
integrand `θ` and an adapted real stochastic integral `Z = ∫ θ' dX` under `Q`,
such that, outside a single `Q`-null set, `Vₜ = 1 + Zₜ` for every `t < ζ`,
and, outside a single `Q`-null set, `Vₜ ≥ 0` for every `t ≥ 0`. The integrand
has finite covariance energy on every interval stopped at `τₙ`, `Q`-almost
surely. The integral starts at zero `Q`-almost surely; for every `n` its stopped
paths are continuous `Q`-almost surely and the stopped processes `Z`,
`Z² - ∫ θ'c(X)θ ds`, and
`ZXⁱ - ∫ ∑ j, cᵢⱼ(X)θʲ ds` for every `i` are local `ℱₜ`-martingales under `Q`.

`ℋ_λ = {η ∈ C²(E) | Lη = -λη, η > 0}`,
`λ* = sup {λ | ℋ_λ` is nonempty`}`, `η* ∈ ℋ_λ*`, `η*(x₀) = 1`, and
`Π* = {P ∈ Π | 0 ≤ P-liminf (t⁻¹ log η*(Xₜ)) P-almost surely}`.
Derivatives are within `E`; locally `C^{2,α}` means `C²` with locally
`α`-Hölder second derivatives. Boundary regularity means local flattening
homeomorphisms and their inverses have this regularity and map the domain to
an open coordinate half-space. Empty exit-time infima are infinity.
Essential suprema, growth, and eigenvalue suprema are in the extended reals;
the selected `λ*` is finite. Functions are extended by zero at the cemetery
point, and the log rate at time zero is zero. Wealth and stochastic integrals
are specified on their lifetime `[0, ζ)` up to `Q`-evanescence, with
adaptedness required on the whole time domain.

Source: C. Kardaras and S. Robertson, "Robust maximization of asymptotic growth",
The Annals of Applied Probability 22(4):1576–1610 (2012), IMS electronic reprint
arXiv:1005.3454v4, Section 1, Assumption 1.1 and the generalized martingale
problem in Section 1.1, (1.2), Sections 1.2–1.3, (1.4)–(1.6), and the definition
of `Π*` in Theorem 2.1. https://doi.org/10.1214/11-AAP802. -/
def_wanted robustAsymptoticGrowthProblem (d : ℕ) (E : Set (Space d))
    (c : Space d → Matrix (Fin d) (Fin d) ℝ) (Eₙ : ℕ → Set (Space d))
    (x₀ : E) (_h : StandingAssumption d E c Eₙ) :
    {S : GrowthData d E Eₙ // SpecifiesGrowthProblem d E c Eₙ x₀ S}

end WantedExt.Economics.RobustAsymptoticGrowthProblemWanted
