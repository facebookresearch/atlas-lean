/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Bases

@[expose] public section

set_option autoImplicit false

namespace Domains.Economics.DistributionalExternalityEconomy

open MeasureTheory

/-- The commodity and price space `ℝ^L × ℝ^M = ℝ^(L+M)`: the coordinates `Sum.inl i` are the `L`
divisible goods and the coordinates `Sum.inr j` the `M` indivisible goods.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 147. -/
abbrev Commodity (L M : ℕ) : Type := Fin L ⊕ Fin M → ℝ

/-- The size `|x| = ∑ i, |x i|` of a bundle `x`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148, and Appendix, (5), p. 161. -/
def size {L M : ℕ} (x : Commodity L M) : ℝ := ∑ i, |x i|

/-- The simplex `Δ = {p : ∑ i, p i = 1, p ≥ 0}` of normalized positive prices.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 147. -/
def priceSimplex (L M : ℕ) : Set (Commodity L M) := {p | (∑ i, p i = 1) ∧ 0 ≤ p}

/-- The individual consumption set `X = ℝ^L_+ × ℤ^M_+`: bundles whose divisible coordinates are
nonnegative reals and whose indivisible coordinates are nonnegative integers.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
def consumptionSet (L M : ℕ) : Set (Commodity L M) :=
  {x | (∀ i, 0 ≤ x (Sum.inl i)) ∧ ∀ j, ∃ k : ℕ, x (Sum.inr j) = k}

/-- Consumption bundles, the points of `X`, with the order, topology and Borel σ-algebra of
`ℝ^(L+M)` restricted to `X`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
abbrev Bundle (L M : ℕ) : Type := consumptionSet L M

/-- A production sector: a closed convex cone `Y ⊆ ℝ^(L+M)` with irreversibility
`Y ∩ (-Y) = {0}`, free disposal `-ℝ^(L+M)_+ ⊆ Y` and no free production `Y ∩ ℝ^(L+M)_+ = {0}`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 147. -/
def IsProductionCone {L M : ℕ} (Y : Set (Commodity L M)) : Prop :=
  IsClosed Y ∧ Convex ℝ Y ∧ (∀ y ∈ Y, ∀ c : ℝ, 0 < c → c • y ∈ Y) ∧
    {y | y ∈ Y ∧ -y ∈ Y} = {0} ∧ (∀ x : Commodity L M, x ≤ 0 → x ∈ Y) ∧
    {y | y ∈ Y ∧ 0 ≤ y} = {0}

/-- The topology of closed convergence on subsets of a space `Y`, given by its subbasis: the sets
`{F | F ∩ K = ∅}` for compact `K ⊆ Y` and `{F | F ∩ U ≠ ∅}` for open `U ⊆ Y`. On the closed
subsets of a locally compact space this is the usual topology of closed convergence.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, pp. 148–149 (closed convergence in a locally compact
space). -/
def closedConvergenceTopology (Y : Type*) [TopologicalSpace Y] : TopologicalSpace (Set Y) :=
  TopologicalSpace.generateFrom
    ({S | ∃ K : Set Y, IsCompact K ∧ S = {F | Disjoint F K}} ∪
      {S | ∃ U : Set Y, IsOpen U ∧ S = {F | (F ∩ U).Nonempty}})

variable {T : Type*} [MetricSpace T] [CompleteSpace T] [TopologicalSpace.SeparableSpace T]
  [MeasurableSpace T] [BorelSpace T]

/-- The total size `∫ |x| dσ ∈ [0, ∞]` of a distribution `σ` of observable characteristics and
consumptions on `T × X`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
noncomputable def totalSize {L M : ℕ} (σ : ProbabilityMeasure (T × Bundle L M)) : ENNReal :=
  ∫⁻ z, ENNReal.ofReal (size (z.2 : Commodity L M)) ∂(σ : Measure (T × Bundle L M))

/-- `𝒟(τ)`: the integrable distributions `σ` on `T × X`, those with `∫ |x| dσ < ∞`, whose
marginal on `T` is `τ`. Here `T` is a complete separable metric space of observable
characteristics.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
def integrableDistributions (τ : ProbabilityMeasure T) (L M : ℕ) :
    Set (ProbabilityMeasure (T × Bundle L M)) :=
  {σ | (σ : Measure (T × Bundle L M)).map Prod.fst = (τ : Measure T) ∧ totalSize σ < ⊤}

/-- `𝒟_n(τ)`: the distributions `σ ∈ 𝒟(τ)` with `∫ |x| dσ ≤ n`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
def boundedDistributions (τ : ProbabilityMeasure T) (L M n : ℕ) :
    Set (ProbabilityMeasure (T × Bundle L M)) :=
  {σ | σ ∈ integrableDistributions τ L M ∧ totalSize σ ≤ n}

/-- The space `𝒟(τ)` of integrable distributions on `T × X` with marginal `τ` on `T`, as a type.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
structure Distribution (τ : ProbabilityMeasure T) (L M : ℕ) where
  measure : ProbabilityMeasure (T × Bundle L M)
  mem : measure ∈ integrableDistributions τ L M

/-- The direct limit topology on `𝒟(τ) = ⋃ n, 𝒟_n(τ)`: a set is open exactly when its trace on
each `𝒟_n(τ)` is open for the topology of weak convergence of probability measures on `T × X`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
noncomputable instance instTopologicalSpaceDistribution (τ : ProbabilityMeasure T) (L M : ℕ) :
    TopologicalSpace (Distribution τ L M) :=
  ⨆ n : ℕ, TopologicalSpace.coinduced
    (fun σ : boundedDistributions τ L M n => (⟨σ.1, σ.2.1⟩ : Distribution τ L M)) inferInstance

/-- A preference relation with externalities: a relation `ρ` on pairs `(x, σ)` of own consumption
`x ∈ X` and a distribution `σ ∈ 𝒟(τ)` of observable characteristics and consumptions that is
irreflexive, transitive, negatively transitive, strictly monotone in own consumption
(`(x, σ) ρ (x', σ)` whenever `x > x'`) and open in `X × 𝒟(τ) × X × 𝒟(τ)`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
def IsPreference {τ : ProbabilityMeasure T} {L M : ℕ}
    (ρ : Bundle L M × Distribution τ L M → Bundle L M × Distribution τ L M → Prop) : Prop :=
  (∀ a, ¬ ρ a a) ∧ (∀ a b c, ρ a b → ρ b c → ρ a c) ∧
    (∀ a b c, ¬ ρ a b → ¬ ρ b c → ¬ ρ a c) ∧
    (∀ (x x' : Bundle L M) (σ : Distribution τ L M), x' < x → ρ (x, σ) (x', σ)) ∧
    IsOpen {q : (Bundle L M × Distribution τ L M) × (Bundle L M × Distribution τ L M) |
      ρ q.1 q.2}

/-- The space `𝒫` of preference relations with externalities.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 148. -/
structure Preference (τ : ProbabilityMeasure T) (L M : ℕ) where
  rel : Bundle L M × Distribution τ L M → Bundle L M × Distribution τ L M → Prop
  isPreference : IsPreference rel

/-- The topology on `𝒫` of closed convergence of not-better-than sets restricted to compact sets
of distributions: `ρ_α → ρ` exactly when, for each compact `K ⊆ 𝒟(τ)`, the sets
`B(ρ_α)ᶜ ∩ (X × K × X × K)` converge to `B(ρ)ᶜ ∩ (X × K × X × K)` in the topology of closed
convergence of subsets of `X × K × X × K`. Here `B(ρ) = {(x, σ, x', σ') : (x, σ) ρ (x', σ')}`
is the better-than set of `ρ`. It is the coarsest topology for which each map
`ρ ↦ B(ρ)ᶜ ∩ (X × K × X × K)` is continuous.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, pp. 148–149. -/
noncomputable instance instTopologicalSpacePreference (τ : ProbabilityMeasure T) (L M : ℕ) :
    TopologicalSpace (Preference τ L M) :=
  ⨅ K : {K : Set (Distribution τ L M) // IsCompact K},
    TopologicalSpace.induced
      (fun ρ : Preference τ L M =>
        {q : Bundle L M × ↥K.1 × Bundle L M × ↥K.1 |
          ¬ ρ.rel (q.1, q.2.1.1) (q.2.2.1, q.2.2.2.1)})
      (closedConvergenceTopology (Bundle L M × ↥K.1 × Bundle L M × ↥K.1))

/-- The Borel σ-algebra of the topology of closed convergence on `𝒫`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 149. -/
noncomputable instance instMeasurableSpacePreference (τ : ProbabilityMeasure T) (L M : ℕ) :
    MeasurableSpace (Preference τ L M) :=
  borel (Preference τ L M)

/-- **Distributional economy with consumption externalities** `⟨T, τ, Y, λ⟩`, with `L ≥ 1`
divisible and `M` indivisible goods, observable population characteristics `(T, τ)` (a complete
separable metric space `T` and a probability measure `τ` on it), a production cone
`production = Y`, and a probability measure `agents = λ` on `T × 𝒫 × X`, the distribution of
observable characteristics, preference relations with externalities and endowments, whose
marginal on `T` is `τ` and whose aggregate endowment is finite, `∫ |e| dλ < ∞`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, pp. 147–149. -/
structure Economy (τ : ProbabilityMeasure T) (L M : ℕ) where
  one_le_divisible : 1 ≤ L
  production : Set (Commodity L M)
  production_isProductionCone : IsProductionCone production
  agents : ProbabilityMeasure (T × Preference τ L M × Bundle L M)
  agents_marginal :
    (agents : Measure (T × Preference τ L M × Bundle L M)).map Prod.fst = (τ : Measure T)
  endowment_finite :
    ∫⁻ a, ENNReal.ofReal (size (a.2.2 : Commodity L M))
      ∂(agents : Measure (T × Preference τ L M × Bundle L M)) < ⊤

variable {τ : ProbabilityMeasure T} {L M : ℕ}

/-- Endowments are desirable: for `λ`-almost every agent `(t, ρ, e)`, the endowment is strictly
preferred, `(e, σ) ρ ((0, x_M), σ)`, to every bundle `(0, x_M)` with no divisible goods,
`x_M ∈ ℤ^M_+`, for every distribution `σ ∈ 𝒟(τ)`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 149. -/
def Economy.EndowmentsDesirable (E : Economy τ L M) : Prop :=
  ∀ᵐ a ∂(E.agents : Measure (T × Preference τ L M × Bundle L M)),
    ∀ (σ : Distribution τ L M) (x : Bundle L M),
      (∀ i, (x : Commodity L M) (Sum.inl i) = 0) → a.2.1.rel (a.2.2, σ) (x, σ)

/-- All goods are available in the aggregate: `(Y + ∫ e dλ) ∩ ℝ^(L+M)_++ ≠ ∅`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 4, p. 150. -/
def Economy.GoodsAvailable (E : Economy τ L M) : Prop :=
  ∃ y ∈ E.production, ∀ i, 0 < y i +
    (∫ a, (a.2.2 : Commodity L M) ∂(E.agents : Measure (T × Preference τ L M × Bundle L M))) i

/-- The marginal `μ₁₄` of a distribution `μ` on `T × 𝒫 × X × X` on its first and fourth
factors, the observable characteristic and the consumption.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 149. -/
noncomputable def consumptionMarginal
    (μ : ProbabilityMeasure (T × Preference τ L M × Bundle L M × Bundle L M)) :
    ProbabilityMeasure (T × Bundle L M) :=
  μ.map (fun a => (a.1, a.2.2.2))

/-- An equilibrium `(p, y, μ)` of the economy `E`: a price `p ∈ Δ`, a production `y ∈ Y` and a
probability measure `μ` on `T × 𝒫 × X × X` (characteristic, preference, endowment, consumption)
such that (a) the marginal of `μ` on `T × 𝒫 × X` is `λ`; (b) `μ`-almost every agent
`(t, ρ, e, x)` has `p · x ≤ p · e`; (c) `p · y = sup {p · y' : y' ∈ Y}`; (d) markets clear,
`∫ x dμ = y + ∫ e dλ`, with `x` integrable for `μ`; and (e) `μ`-almost every agent
`(t, ρ, e, x)` optimizes given `p` and `μ₁₄`: no `x' ∈ X` has `p · x' ≤ p · e` and
`(x', μ₁₄) ρ (x, μ₁₄)`. Condition (e) is stated for `μ₁₄ ∈ 𝒟(τ)`, which (a) and (d) imply.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3, p. 149, conditions (a)–(e). -/
def Economy.IsEquilibrium (E : Economy τ L M) (p y : Commodity L M)
    (μ : ProbabilityMeasure (T × Preference τ L M × Bundle L M × Bundle L M)) : Prop :=
  p ∈ priceSimplex L M ∧ y ∈ E.production ∧
    μ.map (fun a => (a.1, a.2.1, a.2.2.1)) = E.agents ∧
    (∀ᵐ a ∂(μ : Measure (T × Preference τ L M × Bundle L M × Bundle L M)),
      p ⬝ᵥ (a.2.2.2 : Commodity L M) ≤ p ⬝ᵥ (a.2.2.1 : Commodity L M)) ∧
    IsGreatest ((p ⬝ᵥ ·) '' E.production) (p ⬝ᵥ y) ∧
    (Integrable (fun a => (a.2.2.2 : Commodity L M))
        (μ : Measure (T × Preference τ L M × Bundle L M × Bundle L M)) ∧
      ∫ a, (a.2.2.2 : Commodity L M)
          ∂(μ : Measure (T × Preference τ L M × Bundle L M × Bundle L M)) =
        y + ∫ a, (a.2.2 : Commodity L M)
          ∂(E.agents : Measure (T × Preference τ L M × Bundle L M))) ∧
    ∃ h : consumptionMarginal μ ∈ integrableDistributions τ L M,
      ∀ᵐ a ∂(μ : Measure (T × Preference τ L M × Bundle L M × Bundle L M)),
        ¬ ∃ x' : Bundle L M, p ⬝ᵥ (x' : Commodity L M) ≤ p ⬝ᵥ (a.2.2.1 : Commodity L M) ∧
          a.2.1.rel (x', ⟨consumptionMarginal μ, h⟩) (a.2.2.2, ⟨consumptionMarginal μ, h⟩)

/-- The economy admits an individualistic representation: `λ = (id_T, φ)_* τ` for a measurable
`φ : T → 𝒫 × X`.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3.1, p. 150. -/
def Economy.HasIndividualisticRepresentation (E : Economy τ L M) : Prop :=
  ∃ φ : T → Preference τ L M × Bundle L M, Measurable φ ∧ E.agents = τ.map (fun t => (t, φ t))

/-- An equilibrium distribution `μ` of an economy admits an individualistic representation: for a
measurable `φ : T → 𝒫 × X` with `λ = (id_T, φ)_* τ` there is a measurable `f : T → X` with
`μ = (id_T, φ, f)_* τ`, so agents with the same observable characteristic choose the same bundle.

Source: M. Noguchi and W. R. Zame, "Competitive markets with externalities", Theoretical
Economics 1 (2006), 143–166, Section 3.1, p. 150. -/
def Economy.EquilibriumHasIndividualisticRepresentation (E : Economy τ L M)
    (μ : ProbabilityMeasure (T × Preference τ L M × Bundle L M × Bundle L M)) : Prop :=
  ∃ (φ : T → Preference τ L M × Bundle L M) (f : T → Bundle L M), Measurable φ ∧
    Measurable f ∧ E.agents = τ.map (fun t => (t, φ t)) ∧
    μ = τ.map (fun t => (t, (φ t).1, (φ t).2, f t))

end Domains.Economics.DistributionalExternalityEconomy

end
