/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Order.Partition.Finpartition

@[expose] public section

namespace WantedExt.Biology.LabelledPartitioningDualityWanted

open MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction

abbrev Partition (S : Type*) [Fintype S] [DecidableEq S] := Finpartition (Finset.univ : Finset S)

abbrev LabelledPartition (S E : Type*) [Fintype S] [DecidableEq S] :=
  Σ p : Partition S, p.parts → E

instance partitionMeasurableSpace (S : Type*) [Fintype S] [DecidableEq S] :
    MeasurableSpace (Partition S) := ⊤

/-- The block containing a site, as an element of the finite block index type. -/
noncomputable def blockAt {S : Type*} [Fintype S] [DecidableEq S]
    (p : Partition S) (i : S) : p.parts :=
  ⟨p.part i, p.part_mem.mpr (Finset.mem_univ i)⟩

/-- Assemble a sequence from independent whole-sequence samples, taking each site's
coordinate from the sample indexed by its block. This gives the product of block marginals. -/
noncomputable def assemble {S : Type*} [Fintype S] [DecidableEq S] (X : S → Type*)
    (p : Partition S) (z : p.parts → (i : S) → X i) : (i : S) → X i :=
  fun i => z (blockAt p i) i

/-- Marginal on the dependent product of the coordinates in `A`. -/
noncomputable def marginal {S : Type*} [Fintype S] [DecidableEq S] {X : S → Type*}
    [∀ i, MeasurableSpace (X i)] (A : Finset S) (ν : ProbabilityMeasure ((i : S) → X i)) :
    ProbabilityMeasure ((i : A) → X i.val) :=
  ν.map (fun x i => x i.val)

/-- Site-ordered product of the block marginals of a family of probability measures. -/
noncomputable def blockProduct {S : Type*} [Fintype S] [DecidableEq S] {X : S → Type*}
    [∀ i, MeasurableSpace (X i)] (p : Partition S)
    (ν : p.parts → ProbabilityMeasure ((i : S) → X i)) :
    ProbabilityMeasure ((i : S) → X i) :=
  (ProbabilityMeasure.pi ν).map (assemble X p)

noncomputable def recombinator {S : Type*} [Fintype S] [DecidableEq S] {X : S → Type*}
    [∀ i, MeasurableSpace (X i)] (p : Partition S)
    (ν : ProbabilityMeasure ((i : S) → X i)) : ProbabilityMeasure ((i : S) → X i) :=
  blockProduct p (fun _ => ν)

noncomputable def signed {Z : Type*} [MeasurableSpace Z]
    (ν : ProbabilityMeasure Z) : SignedMeasure Z :=
  (ν : Measure Z).toSignedMeasure

/-- Product with a signed head factor, using its Jordan decomposition and positive
background factors. All factors are first marginalized to their respective blocks. -/
noncomputable def signedHeadProduct {S : Type*} [Fintype S] [DecidableEq S]
    {X : S → Type*} [∀ i, MeasurableSpace (X i)] (p : Partition S) (i : S)
    (η : SignedMeasure ((i : S) → X i)) (ν : ProbabilityMeasure ((i : S) → X i)) :
    SignedMeasure ((i : S) → X i) := by
  classical
  let product (m : FiniteMeasure ((i : S) → X i)) :=
    (FiniteMeasure.pi (fun A : p.parts =>
      if A.val = p.part i then m else ν.toFiniteMeasure)).map (assemble X p)
  exact (product ⟨η.toJordanDecomposition.posPart, inferInstance⟩ :
      Measure ((i : S) → X i)).toSignedMeasure -
    (product ⟨η.toJordanDecomposition.negPart, inferInstance⟩ :
      Measure ((i : S) → X i)).toSignedMeasure

/-- Replace one block by the nonempty intersections with a recombination partition. -/
noncomputable def splitPartition {S : Type*} [Fintype S] [DecidableEq S]
    (p : Partition S) (A : p.parts) (B : Partition S) : Partition S := by
  classical
  exact p.bind (fun C hC => if C = A.val then B.restrict (p.le hC)
    else Finpartition.indiscrete (p.ne_bot hC))

/-- The selected block's head intersection inherits its label; every tail intersection
gets `empty`. This also resets a block contained entirely in a tail block. -/
noncomputable def recombinationEvent {S E : Type*} [Fintype S] [DecidableEq S]
    (i : S) (empty : E) (σ : LabelledPartition S E) (A : σ.1.parts)
    (B : Partition S) : LabelledPartition S E := by
  classical
  let p := splitPartition σ.1 A B
  refine ⟨p, fun C => ?_⟩
  let j := Classical.choose (p.nonempty_of_mem_parts C.property)
  let parent := blockAt σ.1 j
  exact if parent.val = A.val then
    if (blockAt B j).val = B.part i then σ.2 parent else empty
    else σ.2 parent

noncomputable def headLabel {S E : Type*} [Fintype S] [DecidableEq S]
    (i : S) (σ : LabelledPartition S E) : E := σ.2 (blockAt σ.1 i)

noncomputable def initialState {S E : Type*} [Fintype S] [DecidableEq S]
    (i : S) (empty : E) : LabelledPartition S E := by
  have h : (Finset.univ : Finset S) ≠ ∅ := by
    intro he
    have hi := Finset.mem_univ i
    rw [he] at hi
    exact Finset.notMem_empty i hi
  exact ⟨Finpartition.indiscrete h, fun _ => empty⟩

/-- Independent evolution by the input label transition kernels on a fixed partition. -/
noncomputable def independentLabels {S E : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace E]
    (Y : ℝ → Kernel E E) (t : ℝ) (F : LabelledPartition S E → ℝ)
    (σ : LabelledPartition S E) : ℝ :=
  ∫ v, F ⟨σ.1, v⟩ ∂Measure.pi (fun A : σ.1.parts => Y t (σ.2 A))

/-- Transition kernels of a time-homogeneous conservative Markov process. -/
def IsMarkovSemigroup {Z : Type*} [MeasurableSpace Z] (K : ℝ → Kernel Z Z) : Prop :=
  K 0 = Kernel.id ∧ (∀ t, 0 ≤ t → IsMarkovKernel (K t)) ∧
    ∀ s t, 0 ≤ s → 0 ≤ t → K (s + t) = Kernel.comp (K t) (K s)

/-- Feller continuity and stochastic continuity on bounded continuous observables,
with preservation and strong continuity on functions vanishing at infinity. -/
def IsFellerSemigroup {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (Y : ℝ → Kernel E E) : Prop :=
  IsMarkovSemigroup Y ∧
    (∀ t, 0 ≤ t → ∀ f : E →ᵇ ℝ, Continuous (fun y => ∫ z, f z ∂Y t y)) ∧
    (∀ f : E →ᵇ ℝ, ∀ y, Filter.Tendsto (fun t => ∫ z, f z ∂Y t y)
      (𝓝[Set.Ici 0] 0) (𝓝 (f y))) ∧
    (∀ f : E →ᵇ ℝ, Filter.Tendsto f (Filter.cocompact E) (𝓝 0) →
      ∀ t, 0 ≤ t → Filter.Tendsto (fun y => ∫ z, f z ∂Y t y)
        (Filter.cocompact E) (𝓝 0)) ∧
    ∀ f : E →ᵇ ℝ, Filter.Tendsto f (Filter.cocompact E) (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 ≤ t → t < δ → ∀ y, ‖(∫ z, f z ∂Y t y) - f y‖ < ε

/-- The first-event equation for the labelled process. The total event rate is the
number of current blocks times the sum of partition rates. Every block/partition pair
occurs in the sum, including events that leave the unlabelled partition unchanged.
This is the transition-law version of Definition 3.6 and Appendix A. -/
def IsLabelledPartitioningProcess {S E : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace E] (i : S) (empty : E) (ρ : Partition S → ℝ)
    (Y : ℝ → Kernel E E) (K : ℝ → Kernel (LabelledPartition S E) (LabelledPartition S E)) :
    Prop :=
  IsMarkovSemigroup K ∧
    ∀ t, 0 ≤ t → ∀ σ, ∀ F : LabelledPartition S E → ℝ,
      Measurable F → (∃ c : ℝ, ∀ τ, ‖F τ‖ ≤ c) →
      let rate := (σ.1.parts.card : ℝ) * ∑ B : Partition S, ρ B
      let integrand := fun s => Real.exp (-rate * s) *
        independentLabels Y s (fun η =>
          ∑ A : η.1.parts, ∑ B : Partition S,
            ρ B * ∫ τ, F τ ∂K (t - s) (recombinationEvent i empty η A B)) σ
      IntegrableOn integrand (Set.Icc 0 t) ∧
        (∫ τ, F τ ∂K t σ) = Real.exp (-rate * t) * independentLabels Y t F σ +
          ∫ s in Set.Icc 0 t, integrand s

/-- A bounded continuous vector observable in the strong infinitesimal-generator domain.
The uniform difference-quotient condition specifies the domain rather than assuming
any duality or generator identity for the population process. -/
def InGeneratorDomain {E V : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Y : ℝ → Kernel E E) (f q : E → V) : Prop :=
  Continuous f ∧ (∃ c : ℝ, ∀ y, ‖f y‖ ≤ c) ∧
    Continuous q ∧ (∃ c : ℝ, ∀ y, ‖q y‖ ≤ c) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → ∀ y,
          ‖t⁻¹ • ((∫ z, f z ∂Y t y) - f y) - q y‖ < ε

noncomputable def dualityFunction {S E : Type*} [Fintype S] [DecidableEq S]
    {X : S → Type*} [∀ i, MeasurableSpace (X i)]
    (h : ProbabilityMeasure ((i : S) → X i) → E → ProbabilityMeasure ((i : S) → X i))
    (σ : LabelledPartition S E) (ν : ProbabilityMeasure ((i : S) → X i)) :
    ProbabilityMeasure ((i : S) → X i) := blockProduct σ.1 (fun A => h ν (σ.2 A))

/-- Alberti's labelled partitioning duality (Theorem 3.8): the general labelled
partitioning process is dual to the psi-recombination flow through the product of
labelled block marginals. Starting from the one-block partition with the empty label
recovers the population distribution. The head label has the transition law of `Y`
and is unchanged by every recombination event.

Source: Frederic Alberti, "Labeled partitions in action: Recombination, selection,
mutation and more", Stochastics and Dynamics 24 (2024), 2450014,
https://doi.org/10.1142/s021949372450014x; arXiv:2203.10874v2,
https://arxiv.org/abs/2203.10874v2, Assumptions 1 and 2, Definition 3.6,
Theorem 3.8, Remark 3.5 and Appendix A.

`encode` realizes finite signed measures as a Banach space with exactly the
norm of total variation. Assumption 2(d) is represented by `hSmooth` and
`hDomain`; the latter uses the strong generator domain on bounded continuous
vector observables. `hJoint` makes explicit the continuity used in the source
proof of Theorem 3.8. `hIntegrable` spells out the Bochner integrability implicit
in the source's duality convention. The product measurable space is assumed
Borel, so block products are distributions on the stated type space. -/
public theorem_wanted labelledPartitioning_duality
    (S : Type*) [Fintype S] [DecidableEq S] (i : S)
    (X : S → Type*) [∀ j, TopologicalSpace (X j)] [∀ j, LocallyCompactSpace (X j)]
    [∀ j, T2Space (X j)] [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    [BorelSpace ((j : S) → X j)]
    (E : Type*) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (encode : SignedMeasure ((j : S) → X j) ≃ₗ[ℝ] V)
    (hNorm : ∀ η, ‖encode η‖ = (η.totalVariation Set.univ).toReal)
    (ρ : Partition S → ℝ) (hRates : ∀ B, 0 ≤ ρ B)
    (ψ : ProbabilityMeasure ((j : S) → X j) → SignedMeasure ((j : S) → X j))
    (hLipschitz : ∃ c : ℝ, 0 ≤ c ∧ ∀ ν μ,
      ‖encode (ψ ν - ψ μ)‖ ≤ c * ‖encode (signed ν - signed μ)‖)
    (hFactor : ∀ p : Partition S, p.parts.card = 2 → ∀ ν,
      ν = recombinator p ν → ψ ν = signedHeadProduct p i (ψ ν) ν)
    (hAffine : ∀ ν μ θ : ProbabilityMeasure ((j : S) → X j), ∀ a : ℝ,
      0 ≤ a → a ≤ 1 → ν.map (fun x => x i) = μ.map (fun x => x i) →
      signed θ = a • signed ν + (1 - a) • signed μ →
      ψ θ = a • ψ ν + (1 - a) • ψ μ)
    (flow flow0 : ℝ → ProbabilityMeasure ((j : S) → X j) →
      ProbabilityMeasure ((j : S) → X j))
    (hInitial : ∀ ν, flow 0 ν = ν ∧ flow0 0 ν = ν)
    (hEquation : ∀ ν t, 0 ≤ t →
      HasDerivWithinAt (fun s => encode (signed (flow s ν)))
        (encode (ψ (flow t ν) + ∑ B : Partition S,
          ρ B • (signed (recombinator B (flow t ν)) - signed (flow t ν))))
        (Set.Ici 0) t)
    (hEquation0 : ∀ ν t, 0 ≤ t →
      HasDerivWithinAt (fun s => encode (signed (flow0 s ν)))
        (encode (ψ (flow0 t ν))) (Set.Ici 0) t)
    (Y : ℝ → Kernel E E) (hFeller : IsFellerSemigroup Y)
    (Q : (E → V) → E → V)
    (h : ProbabilityMeasure ((j : S) → X j) → E → ProbabilityMeasure ((j : S) → X j))
    (empty : E) (hEmpty : ∀ ν, h ν empty = ν)
    (hFactorH : ∀ p : Partition S, p.parts.card = 2 → ∀ ν y,
      ν = recombinator p ν →
      h ν y = blockProduct p (fun A => if A.val = p.part i then h ν y else ν))
    (hAffineH : ∀ ν μ θ : ProbabilityMeasure ((j : S) → X j), ∀ a : ℝ, ∀ y,
      0 ≤ a → a ≤ 1 → ν.map (fun x => x i) = μ.map (fun x => x i) →
      signed θ = a • signed ν + (1 - a) • signed μ →
      signed (h θ y) = a • signed (h ν y) + (1 - a) • signed (h μ y))
    (hLift : V → E → V)
    (hLift_eq : ∀ ν y, hLift (encode (signed ν)) y = encode (signed (h ν y)))
    (hSmooth : ∀ y, ContDiffOn ℝ 1 (fun v => hLift v y)
      (Set.range (fun ν : ProbabilityMeasure ((j : S) → X j) => encode (signed ν))))
    (hJoint : ContinuousOn (fun z : V × E => hLift z.1 z.2)
      (Set.range (fun ν : ProbabilityMeasure ((j : S) → X j) => encode (signed ν)) ×ˢ
        Set.univ))
    (hDomain : ∀ ν, InGeneratorDomain Y (fun y => encode (signed (h ν y)))
      (Q (fun y => encode (signed (h ν y)))))
    (hInputDuality : ∀ ν y t, 0 ≤ t →
      encode (signed (h (flow0 t ν) y)) = ∫ z, encode (signed (h ν z)) ∂Y t y)
    (K : ℝ → Kernel (LabelledPartition S E) (LabelledPartition S E))
    (hProcess : IsLabelledPartitioningProcess i empty ρ Y K)
    (hIntegrable : ∀ ν σ t, 0 ≤ t →
      Integrable (fun τ => encode (signed (dualityFunction h τ ν))) (K t σ)) :
    (∀ ν σ t, 0 ≤ t →
      encode (signed (dualityFunction h σ (flow t ν))) =
        ∫ τ, encode (signed (dualityFunction h τ ν)) ∂K t σ) ∧
    (∀ ν t, 0 ≤ t → encode (signed (flow t ν)) =
      ∫ τ, encode (signed (dualityFunction h τ ν)) ∂K t (initialState i empty)) ∧
    (∀ σ t, 0 ≤ t → Measure.map (headLabel i) (K t σ) = Y t (headLabel i σ)) ∧
    (∀ σ (A : σ.1.parts) B,
      headLabel i (recombinationEvent i empty σ A B) = headLabel i σ)

end WantedExt.Biology.LabelledPartitioningDualityWanted
