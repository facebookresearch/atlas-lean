/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

open Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace WantedExt.Economics.PerfectCompetitionWithAdverseSelection

instance sumOpensMeasurableSpace (Θ X : Type*)
    [TopologicalSpace Θ] [TopologicalSpace X] [MeasurableSpace Θ] [MeasurableSpace X]
    [OpensMeasurableSpace Θ] [OpensMeasurableSpace X] :
    OpensMeasurableSpace (Θ ⊕ X) where
  borel_le := by
    apply MeasurableSpace.generateFrom_le
    intro s hs
    exact measurableSet_sum_iff.mpr
      ⟨(hs.preimage continuous_inl).measurableSet, (hs.preimage continuous_inr).measurableSet⟩

noncomputable def extendedUtility (Θ X : Type*) (U : X → ℝ → Θ → ℝ)
    (x : X) (p : ℝ) (t : Θ ⊕ X) : EReal := by
  classical
  exact Sum.elim (fun θ => (U x p θ : EReal))
    (fun y => if x = y then ⊤ else 0) t

def extendedCost (Θ X : Type*) (c : X → Θ → ℝ)
    (x : X) (t : Θ ⊕ X) : ℝ :=
  Sum.elim (c x) (fun _ => 0) t

def WeakEquilibrium (Θ X : Type*) [MeasurableSpace Θ] [MeasurableSpace X]
    (ν : FiniteMeasure Θ) (U : X → ℝ → Θ → EReal) (c : X → Θ → ℝ)
    (available : Set X) (p : X → ℝ) (α : FiniteMeasure (Θ × X)) : Prop :=
  Measurable p ∧
    (α : Measure (Θ × X)).map Prod.fst = (ν : Measure Θ) ∧
    (∀ᵐ z ∂(α : Measure (Θ × X)), z.2 ∈ available) ∧
    (∀ᵐ z ∂(α : Measure (Θ × X)),
      p z.2 = condExp (MeasurableSpace.comap (Prod.snd : Θ × X → X)
        inferInstance) (α : Measure (Θ × X)) (fun w => c w.2 w.1) z) ∧
    (∀ᵐ z ∂(α : Measure (Θ × X)),
      U z.2 (p z.2) z.1 = ⨆ x : available, U x (p x) z.1)

def IsPerturbation (X : Type*) [MeasurableSpace X]
    (s : Finset X) (η : FiniteMeasure X) : Prop :=
  (∀ᵐ x ∂(η : Measure X), x ∈ s) ∧
    ∀ x ∈ s, 0 < (η : Measure X) {x}

def PerturbationsConverge (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (s : ℕ → Finset X) (η : ℕ → FiniteMeasure X) : Prop :=
  (∀ x : X, ∃ xs : ℕ → X,
    (∀ n, xs n ∈ s n) ∧ Tendsto xs atTop (𝓝 x)) ∧
    Tendsto (fun n => ((η n).mass : ℝ)) atTop (𝓝 0)

def EquilibriaConverge (Θ X : Type*) [TopologicalSpace Θ] [TopologicalSpace X]
    [MeasurableSpace Θ] [MeasurableSpace X]
    [OpensMeasurableSpace Θ] [OpensMeasurableSpace X] [SecondCountableTopology X]
    (s : ℕ → Finset X) (pn : ℕ → X → ℝ)
    (αn : ℕ → FiniteMeasure ((Θ ⊕ X) × X))
    (p : X → ℝ) (α : FiniteMeasure (Θ × X)) : Prop :=
  Tendsto αn atTop (𝓝 (α.map (fun z => (Sum.inl z.1, z.2)))) ∧
    ∀ (x : X) (xs : ℕ → X), (∀ n, xs n ∈ s n) →
      Tendsto xs atTop (𝓝 x) → Tendsto (fun n => pn n (xs n)) atTop (𝓝 (p x))

/-- **Perfect competition with adverse selection: equilibrium.** For the economy
`E = [Θ, X, μ]`, the set of equilibria consists exactly of measurable price vectors `p`
and allocations `α` with type marginal `μ` for which there are finite contract sets `sₙ`,
finite behavioral measures `ηₙ` positive at every available contract, and weak equilibria
`(pₙ, αₙ)` of `[Θ ⊕ sₙ, sₙ, μ + ηₙ]`, such that every contract is approximated by a
sequence in `sₙ`, the behavioral mass tends to zero, the allocations converge weakly to
`α`, and `pₙ(xₙ) → p(x)` for every available-contract sequence `xₙ → x`.
Weak equilibrium means that price equals expected cost conditional on the contract and
chosen utility equals the supremum of available utilities, both allocation-almost everywhere.

The ordinary spaces are compact separable metric Borel spaces, `μ` is finite and nonzero,
ordinary utility is continuous and strictly decreasing in price, and cost is continuous
and nonnegative. Bounded marginal substitution is restricted to prices in the range of cost.
Ordinary and behavioral types are distinguished by a disjoint sum; behavioral utility is
`+∞` at its own contract and zero elsewhere, with cost zero. Off-diagonal behavioral costs
are set to zero, a convention irrelevant to optimal behavioral purchases. Utilities and
suprema are compared in `EReal`. Measures on finite contract sets are represented by
finite measures on `X` concentrated there, and their prices by measurable extensions to `X`.
All allocations are compared on `(Θ ⊕ X) × X`, using the push-forward of the ordinary
allocation and Mathlib's weak topology on finite measures. The wanted object specifies the
whole set of equilibrium pairs, without requiring an inhabitant of that set.

Source: E. M. Azevedo and D. Gottlieb, *Perfect competition in markets with adverse
selection*, authors' accepted version, August 31, 2016, Sections 2.1 and 2.3 and Section 3,
Definitions 1–5 and footnote 18. Published in *Econometrica* 85(1) (2017), 67–105,
doi:10.3982/ECTA13434; correspondence with published numbering is not verified. -/
def_wanted equilibrium (Θ X : Type*)
    [MetricSpace Θ] [CompactSpace Θ] [SeparableSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace X] [CompactSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : FiniteMeasure Θ) (hμ : (μ : Measure Θ) ≠ 0)
    (U : X → ℝ → Θ → ℝ) (c : X → Θ → ℝ)
    (hprice : ∀ (x : X) (θ : Θ), StrictAnti (fun p => U x p θ))
    (hcost : ∀ (x : X) (θ : Θ), 0 ≤ c x θ)
    (hU : Continuous (fun z : (X × ℝ) × Θ => U z.1.1 z.1.2 z.2))
    (hc : Continuous (fun z : X × Θ => c z.1 z.2))
    (L : ℝ)
    (hL : ∀ (p p' : ℝ), p ≤ p' →
      p ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      p' ∈ Set.range (fun z : X × Θ => c z.1 z.2) →
      ∀ (x x' : X) (θ : Θ), U x p θ ≤ U x' p' θ → p' - p ≤ L * dist x x') :
    { equilibria : Set ((X → ℝ) × FiniteMeasure (Θ × X)) //
      ∀ (p : X → ℝ) (α : FiniteMeasure (Θ × X)),
        (p, α) ∈ equilibria ↔
          Measurable p ∧ (α : Measure (Θ × X)).map Prod.fst = (μ : Measure Θ) ∧
            ∃ (s : ℕ → Finset X) (η : ℕ → FiniteMeasure X)
              (pn : ℕ → X → ℝ) (αn : ℕ → FiniteMeasure ((Θ ⊕ X) × X)),
              (∀ n, IsPerturbation X (s n) (η n)) ∧
              (∀ n, WeakEquilibrium (Θ ⊕ X) X
                (μ.map Sum.inl + (η n).map Sum.inr)
                (extendedUtility Θ X U) (extendedCost Θ X c) (s n : Set X)
                (pn n) (αn n)) ∧
              PerturbationsConverge X s η ∧ EquilibriaConverge Θ X s pn αn p α }

end WantedExt.Economics.PerfectCompetitionWithAdverseSelection
