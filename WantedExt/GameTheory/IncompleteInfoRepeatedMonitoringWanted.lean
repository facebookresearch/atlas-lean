/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Incomplete information and repeated games with public monitoring

Statements of the Mertens–Zamir universal type space theorem, the Milgrom–Weber
distributional strategy theorem, the Carlsson–van Damme global games theorem and the
Fudenberg–Levine–Maskin folk theorem with imperfect public monitoring.
-/

@[expose] public section

namespace WantedExt.GameTheory.IncompleteInfoRepeatedMonitoringWanted

/-- The finite probability simplex `{x : α → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}`. -/
def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

open MeasureTheory

/-- X with its topology and the Borel σ-algebra borel X. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
def WithBorel (X : Type*) : Type _ := X

/-- The topology of X on WithBorel X. Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
instance {X : Type*} [TopologicalSpace X] : TopologicalSpace (WithBorel X) :=
  inferInstanceAs (TopologicalSpace X)

/-- The Borel σ-algebra borel X on WithBorel X. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
noncomputable instance {X : Type*} [TopologicalSpace X] : MeasurableSpace (WithBorel X) :=
  borel (WithBorel X)

/-- WithBorel X is a Borel space: its σ-algebra is borel X. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
instance {X : Type*} [TopologicalSpace X] : BorelSpace (WithBorel X) := ⟨rfl⟩

/-- Δ(X): the regular Borel probability measures on X with the weak-* topology.
Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
abbrev RegProb (X : Type*) [TopologicalSpace X] : Type _ :=
  {μ : ProbabilityMeasure (WithBorel X) // (μ : Measure (WithBorel X)).Regular}

/-- T -i = ∏ over j ≠ i of T j. Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
abbrev Others {ι : Type*} (T : ι → Type*) (i : ι) : Type _ := ∀ j : {j // j ≠ i}, T j

/-- The map id × φ -i : Θ × T -i → Θ × T' -i. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
def pushPair {ι Θ : Type*} {T T' : ι → Type*} (φ : ∀ j, T j → T' j) (i : ι) :
    WithBorel (Θ × Others T i) → WithBorel (Θ × Others T' i) :=
  fun p => show Θ × Others T' i from
    ((p : Θ × Others T i).1, fun j => φ j ((p : Θ × Others T i).2 j))

/-- A morphism of type spaces: continuous φ i with β' i (φ i t) = (id × φ -i)_* (β i t).
Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
def IsTypeMorphism {ι Θ : Type*} [TopologicalSpace Θ] {T T' : ι → Type*}
    [∀ i, TopologicalSpace (T i)] [∀ i, TopologicalSpace (T' i)]
    (β : ∀ i, T i → RegProb (Θ × Others T i)) (β' : ∀ i, T' i → RegProb (Θ × Others T' i))
    (φ : ∀ i, T i → T' i) : Prop :=
  (∀ i, Continuous (φ i)) ∧ ∀ i t, ((β' i (φ i t)).1 : Measure (WithBorel (Θ × Others T' i))) =
    Measure.map (pushPair φ i) ((β i t).1 : Measure (WithBorel (Θ × Others T i)))

/-- The finite belief-hierarchy levels of each player as spaces with topologies:
X i 0 = Θ and X i (k + 1) = X i k × ∏ over j ≠ i of Δ(X j k), never player i's own beliefs.
Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
noncomputable def hierLevel (ι Θ : Type) [TopologicalSpace Θ] :
    ℕ → ι → Σ X : Type, TopologicalSpace X
  | 0 => fun _ => ⟨Θ, inferInstance⟩
  | k + 1 => fun i =>
    letI : ∀ j, TopologicalSpace (hierLevel ι Θ k j).1 := fun j => (hierLevel ι Θ k j).2
    ⟨(hierLevel ι Θ k i).1 × (∀ j : {j // j ≠ i}, RegProb (hierLevel ι Θ k j.1).1),
      inferInstance⟩

/-- The level X i k: X i 0 = Θ and X i (k + 1) = X i k × ∏ over j ≠ i of Δ(X j k).
Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
def Level (ι Θ : Type) [TopologicalSpace Θ] (i : ι) (k : ℕ) : Type := (hierLevel ι Θ k i).1

/-- The product topology of the level X i k. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
noncomputable instance (ι Θ : Type) [TopologicalSpace Θ] (i : ι) (k : ℕ) :
    TopologicalSpace (Level ι Θ i k) :=
  (hierLevel ι Θ k i).2

/-- A belief hierarchy of player i: a sequence μ k ∈ Δ(X i k), k ∈ ℕ, with the product
topology. Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
abbrev Hierarchy (ι Θ : Type) [TopologicalSpace Θ] (i : ι) : Type :=
  ∀ k : ℕ, RegProb (Level ι Θ i k)

/-- The projection X i (k + 1) = X i k × ∏ over j ≠ i of Δ(X j k) → X i k. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
def levelFstB {ι Θ : Type} [TopologicalSpace Θ] (i : ι) (k : ℕ) :
    WithBorel (Level ι Θ i (k + 1)) → WithBorel (Level ι Θ i k) :=
  fun x => (show Level ι Θ i k × (∀ j : {j // j ≠ i}, RegProb (Level ι Θ j.1 k)) from x).1

/-- Coherence of a hierarchy of player i: the marginal of μ (k + 1) on X i k is μ k for every
k. Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
def IsCoherent {ι Θ : Type} [TopologicalSpace Θ] {i : ι} (μ : Hierarchy ι Θ i) : Prop :=
  ∀ k, Measure.map (levelFstB (ι := ι) (Θ := Θ) i k)
      ((μ (k + 1)).1 : Measure (WithBorel (Level ι Θ i (k + 1)))) =
    ((μ k).1 : Measure (WithBorel (Level ι Θ i k)))

/-- The projection Θ × ∏ over j ≠ i of Hierarchy j → X i k: (θ, h) ↦ θ at k = 0 and
(proj k (θ, h), j ↦ h j k) at k + 1. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
def projLevel {ι Θ : Type} [TopologicalSpace Θ] (i : ι) :
    (k : ℕ) → WithBorel (Θ × Others (Hierarchy ι Θ) i) → WithBorel (Level ι Θ i k)
  | 0 => fun p => show Θ from (p : Θ × Others (Hierarchy ι Θ) i).1
  | k + 1 => fun p => show Level ι Θ i k × (∀ j : {j // j ≠ i}, RegProb (Level ι Θ j.1 k)) from
      (projLevel i k p, fun j => (p : Θ × Others (Hierarchy ι Θ) i).2 j k)

/-- ν ∈ Δ(Θ × ∏ over j ≠ i of Hierarchy j) extends μ: its image under proj k is μ k for every
k. Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
def IsExtension {ι Θ : Type} [TopologicalSpace Θ] {i : ι} (μ : Hierarchy ι Θ i)
    (ν : RegProb (Θ × Others (Hierarchy ι Θ) i)) : Prop :=
  ∀ k, Measure.map (projLevel i k)
      (ν.1 : Measure (WithBorel (Θ × Others (Hierarchy ι Θ) i))) =
    ((μ k).1 : Measure (WithBorel (Level ι Θ i k)))

/-- C 0 i = coherent hierarchies of i; C (n + 1) i = {μ ∈ C n i | every extension of μ gives
probability one to Θ × ∏ over j ≠ i of C n j}. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
def commonCertainty (ι Θ : Type) [TopologicalSpace Θ] : ℕ → ∀ i, Set (Hierarchy ι Θ i)
  | 0 => fun _ => {μ | IsCoherent μ}
  | n + 1 => fun i => {μ | μ ∈ commonCertainty ι Θ n i ∧ ∀ ν, IsExtension μ ν →
      (ν.1 : Measure (WithBorel (Θ × Others (Hierarchy ι Θ) i)))
        {p | ∀ j, (p : Θ × Others (Hierarchy ι Θ) i).2 j ∈ commonCertainty ι Θ n j.1} = 1}

/-- T* i = ⋂ n, C n i: coherent hierarchies of i under which coherence is common certainty.
Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
def tStar (ι Θ : Type) [TopologicalSpace Θ] (i : ι) : Set (Hierarchy ι Θ i) :=
  {μ | ∀ n, μ ∈ commonCertainty ι Θ n i}

/-- The universal type space of player i: the subtype {μ : Hierarchy i // μ ∈ T* i}.
Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
abbrev StarType (ι Θ : Type) [TopologicalSpace Θ] (i : ι) : Type :=
  {μ : Hierarchy ι Θ i // μ ∈ tStar ι Θ i}

/-- The inclusion Θ × ∏ over j ≠ i of T* j → Θ × ∏ over j ≠ i of Hierarchy j.
Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
def inclStar {ι Θ : Type} [TopologicalSpace Θ] (i : ι) :
    WithBorel (Θ × Others (StarType ι Θ) i) → WithBorel (Θ × Others (Hierarchy ι Θ) i) :=
  fun p => show Θ × Others (Hierarchy ι Θ) i from
    ((p : Θ × Others (StarType ι Θ) i).1, fun j => ((p : Θ × Others (StarType ι Θ) i).2 j).1)

/-- The maps ψ k i : Θ × T -i → X i k induced by φ: ψ 0 i (θ, t') = θ and
ψ (k + 1) i (θ, t') = (ψ k i (θ, t'), j ↦ φ j (t' j) k). Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
def psiOf {ι Θ : Type} [TopologicalSpace Θ] {T : ι → Type}
    (φ : ∀ i, T i → Hierarchy ι Θ i) :
    (k : ℕ) → ∀ i, WithBorel (Θ × Others T i) → WithBorel (Level ι Θ i k)
  | 0 => fun i p => show Θ from (p : Θ × Others T i).1
  | k + 1 => fun i p => show Level ι Θ i k × (∀ j : {j // j ≠ i}, RegProb (Level ι Θ j.1 k)) from
      (psiOf φ k i p, fun j => φ j ((p : Θ × Others T i).2 j) k)

/-- φ is the recursively induced hierarchy map of the type space (T, β):
φ i t k = (ψ k i)_* (β i t) for all i, t, k. Mertens–Zamir (1985),
https://doi.org/10.1007/bf01770224 -/
def IsHierarchyMap {ι Θ : Type} [TopologicalSpace Θ] {T : ι → Type}
    [∀ i, TopologicalSpace (T i)] (β : ∀ i, T i → RegProb (Θ × Others T i))
    (φ : ∀ i, T i → Hierarchy ι Θ i) : Prop :=
  ∀ i t k, (((φ i t) k).1 : Measure (WithBorel (Level ι Θ i k))) =
    Measure.map (psiOf φ k i) ((β i t).1 : Measure (WithBorel (Θ × Others T i)))

/-- **Mertens–Zamir theorem.** Levels X i 0 = Θ, X i (k + 1) = X i k × ∏ over j ≠ i of Δ(X j k);
hierarchies of i are sequences μ k ∈ Δ(X i k), coherent when the marginal of μ (k + 1) on X i k
is μ k. (1) Coherent hierarchies form a compact Hausdorff space homeomorphic to
Δ(Θ × ∏ over j ≠ i of Hierarchy j) by the map sending μ to its unique extension. (2) The sets
T* i of coherent hierarchies under which coherence is common certainty are nonempty and compact.
(3) T* is itself a universal type space: there are homeomorphisms T* i ≃ Δ(Θ × T* -i) sending
μ to a measure whose image under proj k is μ k, every compact Hausdorff type space has a unique
morphism into it, and that morphism is the recursively induced hierarchy map, which is unique.
Mertens–Zamir (1985), https://doi.org/10.1007/bf01770224 -/
theorem_wanted mertens_zamir_universal_type_space {ι : Type} [Fintype ι] [DecidableEq ι]
    (Θ : Type) [TopologicalSpace Θ] [CompactSpace Θ] [T2Space Θ] [Nonempty Θ] :
    (∀ i, T2Space (Hierarchy ι Θ i) ∧ IsCompact {μ : Hierarchy ι Θ i | IsCoherent μ}) ∧
    (∃ E : ∀ i, {μ : Hierarchy ι Θ i // IsCoherent μ} ≃ₜ
        RegProb (Θ × Others (Hierarchy ι Θ) i),
      ∀ i μ, IsExtension μ.1 (E i μ)) ∧
    (∀ (i : ι) (μ : Hierarchy ι Θ i) (ν ν' : RegProb (Θ × Others (Hierarchy ι Θ) i)),
      IsExtension μ ν → IsExtension μ ν' → ν = ν') ∧
    (∀ i, (tStar ι Θ i).Nonempty ∧ IsCompact (tStar ι Θ i)) ∧
    ∃ e : ∀ i, StarType ι Θ i ≃ₜ RegProb (Θ × Others (StarType ι Θ) i),
      (∀ i μ k, Measure.map
          (fun p : WithBorel (Θ × Others (StarType ι Θ) i) => projLevel i k (inclStar i p))
          ((e i μ).1 : Measure (WithBorel (Θ × Others (StarType ι Θ) i))) =
        ((μ.1 k).1 : Measure (WithBorel (Level ι Θ i k)))) ∧
      ∀ (T : ι → Type) (_ : ∀ i, TopologicalSpace (T i)), (∀ i, CompactSpace (T i)) →
        (∀ i, T2Space (T i)) → ∀ β : ∀ i, T i → RegProb (Θ × Others T i),
          (∀ i, Continuous (β i)) →
          (∃! φ : ∀ i, T i → StarType ι Θ i, IsTypeMorphism β (fun i t => e i t) φ) ∧
          (∀ φ : ∀ i, T i → StarType ι Θ i, IsTypeMorphism β (fun i t => e i t) φ →
            IsHierarchyMap β fun i t => (φ i t).1) ∧
          ∀ φ φ' : ∀ i, T i → Hierarchy ι Θ i,
            IsHierarchyMap β φ → IsHierarchyMap β φ' → φ = φ'

/-- U i (τ) = ∫ ∫ u i a t d(τ 1 (t 1) ⊗ ⋯ ⊗ τ n (t n))(a) dη(t), the payoff of the
distributional strategies η i ⊗ τ i. Milgrom–Weber (1985), https://doi.org/10.1287/moor.10.4.619 -/
noncomputable def distPayoff {ι T₀ : Type*} [Fintype ι] {T A : ι → Type*} [MeasurableSpace T₀]
    [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (A i)]
    (η : Measure (T₀ × ∀ i, T i)) (u : ι → (∀ i, A i) → T₀ × (∀ i, T i) → ℝ)
    (τ : ∀ i, T i → ProbabilityMeasure (A i)) (i : ι) : ℝ :=
  integral η fun t => integral (Measure.pi fun j => (τ j (t.2 j) : Measure (A j))) fun a =>
    u i a t

/-- τ i is measurable: t ↦ τ i t B is measurable for every measurable B. Milgrom–Weber (1985),
https://doi.org/10.1287/moor.10.4.619 -/
def IsMeasurableStrategy {T A : Type*} [MeasurableSpace T] [MeasurableSpace A]
    (τ : T → ProbabilityMeasure A) : Prop :=
  ∀ B : Set A, MeasurableSet B → Measurable fun t => τ t B

/-- Equilibrium in distributional strategies η i ⊗ τ i: U i (update τ i τ') ≤ U i (τ) for all
measurable τ'. Milgrom–Weber (1985), https://doi.org/10.1287/moor.10.4.619 -/
def IsDistEquilibrium {ι T₀ : Type*} [Fintype ι] [DecidableEq ι] {T A : ι → Type*}
    [MeasurableSpace T₀] [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (A i)]
    (η : Measure (T₀ × ∀ i, T i)) (u : ι → (∀ i, A i) → T₀ × (∀ i, T i) → ℝ)
    (τ : ∀ i, T i → ProbabilityMeasure (A i)) : Prop :=
  (∀ i, IsMeasurableStrategy (τ i)) ∧ ∀ i (τ' : T i → ProbabilityMeasure (A i)),
    IsMeasurableStrategy τ' → distPayoff η u (Function.update τ i τ') i ≤ distPayoff η u τ i

/-- **Milgrom–Weber theorem.** (1) With equicontinuous payoffs and η absolutely continuous
with respect to the product of its marginals, an equilibrium in distributional strategies
exists. (2) If moreover T₀ and all A i are finite, the type marginals are atomless, types are
conditionally independent given t₀ and u i depends on t only through (t₀, t i), an equilibrium
in pure strategies α i : T i → A i exists. Milgrom–Weber (1985),
https://doi.org/10.1287/moor.10.4.619 -/
theorem_wanted milgrom_weber_distributional_strategy_existence {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T₀ : Type*) (T A : ι → Type*) [MetricSpace T₀] [CompleteSpace T₀]
    [TopologicalSpace.SeparableSpace T₀] [MeasurableSpace T₀] [BorelSpace T₀]
    [∀ i, MetricSpace (T i)] [∀ i, CompleteSpace (T i)]
    [∀ i, TopologicalSpace.SeparableSpace (T i)] [∀ i, MeasurableSpace (T i)]
    [∀ i, BorelSpace (T i)] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)]
    (η : ProbabilityMeasure (T₀ × ∀ i, T i)) (u : ι → (∀ i, A i) → T₀ × (∀ i, T i) → ℝ) :
    (∀ i, Measurable fun p : (∀ j, A j) × (T₀ × ∀ j, T j) => u i p.1 p.2) →
    (∀ i, ∃ M, ∀ a t, |u i a t| ≤ M) →
    (∀ i, Equicontinuous fun t => fun a => u i a t) →
    ∀ (η₀ : ProbabilityMeasure T₀) (ηs : ∀ i, ProbabilityMeasure (T i)),
      (η : Measure (T₀ × ∀ i, T i)).map Prod.fst = η₀ →
      (∀ i, (η : Measure (T₀ × ∀ i, T i)).map (fun p => p.2 i) = ηs i) →
      (η : Measure (T₀ × ∀ i, T i)) ≪
        (η₀ : Measure T₀).prod (Measure.pi fun i => (ηs i : Measure (T i))) →
      (∃ τ, IsDistEquilibrium (η : Measure (T₀ × ∀ i, T i)) u τ) ∧
      (Finite T₀ → (∀ i, Finite (A i)) → (∀ i, NoAtoms (ηs i : Measure (T i))) →
        (∀ (t₀ : T₀) (B : ∀ i, Set (T i)), (∀ i, MeasurableSet (B i)) →
          η ({t₀} ×ˢ Set.univ.pi B) * η ({t₀} ×ˢ Set.univ) ^ Fintype.card ι =
            η ({t₀} ×ˢ Set.univ) * ∏ i, η ({t₀} ×ˢ {t | t i ∈ B i})) →
        (∀ i a t t', t.1 = t'.1 → t.2 i = t'.2 i → u i a t = u i a t') →
        ∃ α : ∀ i, T i → A i, (∀ i, Measurable (α i)) ∧
          IsDistEquilibrium (η : Measure (T₀ × ∀ i, T i)) u
            fun i t => ⟨Measure.dirac (α i t), inferInstance⟩)

/-- Payoff of player i playing c against d in the 2 × 2 game g ∈ ℝ^8 (action 0 = a, 1 = b):
g 0 c d for i = 0 and g 1 d c for i = 1. Carlsson–van Damme (1993),
https://doi.org/10.2307/2951491 -/
def gpay (g : Fin 2 → Fin 2 → Fin 2 → ℝ) (i c d : Fin 2) : ℝ :=
  if i = 0 then g 0 c d else g 1 d c

/-- (a, a) is a strict Nash equilibrium: g 0 0 0 > g 0 1 0 and g 1 0 0 > g 1 0 1.
Carlsson–van Damme (1993), https://doi.org/10.2307/2951491 -/
def IsStrictAA (g : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop := g 0 1 0 < g 0 0 0 ∧ g 1 0 1 < g 1 0 0

/-- (b, b) is a strict Nash equilibrium: g 0 1 1 > g 0 0 1 and g 1 1 1 > g 1 1 0.
Carlsson–van Damme (1993), https://doi.org/10.2307/2951491 -/
def IsStrictBB (g : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop := g 0 0 1 < g 0 1 1 ∧ g 1 1 0 < g 1 1 1

/-- (a, a) strictly risk-dominates (b, b): (g₁(a,a) - g₁(b,a))(g₂(a,a) - g₂(a,b)) >
(g₁(b,b) - g₁(a,b))(g₂(b,b) - g₂(b,a)); the inequality is read for every game, also where
(b, b) is not a strict equilibrium. Carlsson–van Damme (1993),
https://doi.org/10.2307/2951491 -/
def RiskDominatesAA (g : Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop :=
  (g 0 1 1 - g 0 0 1) * (g 1 1 1 - g 1 1 0) < (g 0 0 0 - g 0 1 0) * (g 1 0 0 - g 1 0 1)

/-- Mixed Nash equilibrium (p, q) of the 2 × 2 game, p and q the probabilities of a.
Carlsson–van Damme (1993), https://doi.org/10.2307/2951491 -/
def IsNash2 (g : Fin 2 → Fin 2 → Fin 2 → ℝ) (p q : ℝ) : Prop :=
  let U : Fin 2 → ℝ → ℝ → ℝ := fun k x y => x * y * g k 0 0 + x * (1 - y) * g k 0 1 +
    (1 - x) * y * g k 1 0 + (1 - x) * (1 - y) * g k 1 1
  p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, U 0 x q ≤ U 0 p q) ∧
    ∀ y ∈ Set.Icc (0 : ℝ) 1, U 1 p y ≤ U 1 p q

/-- Unnormalized interim payoff in G(ε) of action c at observation x for player i against s
(of the other player): ∫∫ φ g f i (ε⁻¹ (x - g)) f j e gpay g i c (s (g + ε e)) de dg.
Carlsson–van Damme (1993), https://doi.org/10.2307/2951491 -/
noncomputable def ggInterim (φ : (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ)
    (f : Fin 2 → (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ) (ε : ℝ) (i : Fin 2)
    (x : Fin 2 → Fin 2 → Fin 2 → ℝ) (c : Fin 2) (s : (Fin 2 → Fin 2 → Fin 2 → ℝ) → Fin 2) :
    ℝ :=
  ∫ g, ∫ e, φ g * f i (ε⁻¹ • (x - g)) * f i.rev e * gpay g i c (s (g + ε • e))

/-- Iterated elimination in G(ε): level 0 holds the measurable strategies; a strategy survives
level k + 1 if at no observation x its action is strictly worse than the other action against
every level-k strategy of the opponent. Carlsson–van Damme (1993),
https://doi.org/10.2307/2951491 -/
def ggSurvivors (φ : (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ)
    (f : Fin 2 → (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ) (ε : ℝ) :
    ℕ → Fin 2 → Set ((Fin 2 → Fin 2 → Fin 2 → ℝ) → Fin 2)
  | 0 => fun _ => {s | Measurable s}
  | k + 1 => fun i => {s | s ∈ ggSurvivors φ f ε k i ∧ ∀ x, ¬ ∀ s' ∈ ggSurvivors φ f ε k i.rev,
      ggInterim φ f ε i x (s x) s' < ggInterim φ f ε i x (s x).rev s'}

/-- **Carlsson–van Damme theorem.** If g* ∈ U has strict equilibria (a, a), (b, b) with (a, a)
risk-dominant, and a path in U joins g* to a game with a strictly dominant, along which (a, a)
is a strict equilibrium that is unique or satisfies the risk-dominance inequality, then for
small ε > 0 every strategy surviving iterated strict dominance in G(ε) plays a at the
observation g*.
Carlsson–van Damme (1993), https://doi.org/10.2307/2951491 -/
theorem_wanted carlsson_van_damme_global_games_selection
    (U : Set (Fin 2 → Fin 2 → Fin 2 → ℝ)) (φ : (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ)
    (f : Fin 2 → (Fin 2 → Fin 2 → Fin 2 → ℝ) → ℝ) (gs : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    Bornology.IsBounded U → IsOpen U → IsConnected U →
    (∀ g ∉ U, φ g = 0) → (∀ g ∈ U, 0 < φ g) → BddAbove (Set.range φ) → ContDiffOn ℝ 1 φ U →
    ∫ g, φ g = 1 →
    (∀ i, Continuous (f i) ∧ (∀ e, 0 ≤ f i e) ∧ Bornology.IsBounded {e | f i e ≠ 0} ∧
      ∫ e, f i e = 1) →
    gs ∈ U → IsStrictAA gs → IsStrictBB gs → RiskDominatesAA gs →
    (∃ γ : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = gs ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U ∧ IsStrictAA (γ t) ∧
        ((∀ p q, IsNash2 (γ t) p q → p = 1 ∧ q = 1) ∨ RiskDominatesAA (γ t))) ∧
      (∀ d, γ 1 0 1 d < γ 1 0 0 d) ∧ ∀ r, γ 1 1 r 1 < γ 1 1 r 0) →
    ∃ εb > 0, ∀ ε ∈ Set.Ioo 0 εb, ∀ i, ∀ s, (∀ k, s ∈ ggSurvivors φ f ε k i) → s gs = 0

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] {A : ι → Type*}
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- π(y | α) = ∑ a, (∏ i, α i (a i)) π a y. Fudenberg–Levine–Maskin (1994),
https://doi.org/10.2307/2951505 -/
def sigProb (π : (∀ i, A i) → Y → ℝ) (α : ∀ i, A i → ℝ) (y : Y) : ℝ :=
  ∑ a, (∏ i, α i (a i)) * π a y

/-- u i (α) = ∑ a, (∏ j, α j (a j)) ∑ y, π a y r i (a i) y. Fudenberg–Levine–Maskin (1994),
https://doi.org/10.2307/2951505 -/
def stagePayoff (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) (α : ∀ i, A i → ℝ)
    (i : ι) : ℝ :=
  ∑ a, (∏ j, α j (a j)) * ∑ y, π a y * r i (a i) y

/-- The pure action profile a as a mixed profile. Fudenberg–Levine–Maskin (1994),
https://doi.org/10.2307/2951505 -/
def pureProfile (a : ∀ i, A i) : ∀ i, A i → ℝ := fun i x => if x = a i then 1 else 0

/-- Probability of the new signals l (newest first) after public history h under σ:
pathProb σ h (y :: l) = pathProb σ h l · π(y | σ (l ++ h)). Fudenberg–Levine–Maskin (1994),
https://doi.org/10.2307/2951505 -/
def pathProb (π : (∀ i, A i) → Y → ℝ) (σ : List Y → ∀ i, A i → ℝ) (h : List Y) :
    List Y → ℝ
  | [] => 1
  | y :: l => pathProb π σ h l * sigProb π (σ (l ++ h)) y

/-- Continuation value (1 - δ) ∑ t, δ^t E[u i (σ (h_t))] of the public strategy σ after h.
Fudenberg–Levine–Maskin (1994), https://doi.org/10.2307/2951505 -/
noncomputable def contValue (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) (δ : ℝ)
    (σ : List Y → ∀ i, A i → ℝ) (h : List Y) (i : ι) : ℝ :=
  (1 - δ) * ∑' t : ℕ, δ ^ t * ∑ w : Fin t → Y,
    pathProb π σ h (List.ofFn w) * stagePayoff π r (σ (List.ofFn w ++ h)) i

/-- E(δ): payoffs of perfect public equilibria, public strategy profiles with no profitable
public deviation of any player after any public history. Fudenberg–Levine–Maskin (1994),
https://doi.org/10.2307/2951505 -/
def ppePayoffs (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) (δ : ℝ) : Set (ι → ℝ) :=
  {v | ∃ σ : List Y → ∀ i, A i → ℝ, (∀ h i, σ h i ∈ probSimplex (A i)) ∧
    (∀ h i (σ' : List Y → A i → ℝ), (∀ h', σ' h' ∈ probSimplex (A i)) →
      contValue π r δ (fun h' => Function.update (σ h') i (σ' h')) h i ≤
        contValue π r δ σ h i) ∧ v = fun i => contValue π r δ σ [] i}

/-- V* = {v ∈ co {u(a)} | v i > min over α -i of max over x of u i (x, α -i) for all i}.
Fudenberg–Levine–Maskin (1994), https://doi.org/10.2307/2951505 -/
def feasibleIR (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) : Set (ι → ℝ) :=
  {v | v ∈ convexHull ℝ (Set.range fun a => fun i => stagePayoff π r (pureProfile a) i) ∧
    ∀ i, sInf ((fun α => sSup (Set.range fun x : A i =>
      stagePayoff π r (Function.update α i (fun z => if z = x then 1 else 0)) i)) ''
        {α : ∀ j, A j → ℝ | ∀ j, α j ∈ probSimplex (A j)}) < v i}

/-- **Fudenberg–Levine–Maskin folk theorem.** If every pure profile has individual full rank,
every pair i ≠ j has a mixed profile of pairwise full rank, and dim V* = n, then every closed
convex W ⊆ int V* with nonempty interior and smooth boundary {F = 0}, DF ≠ 0, lies in E(δ) for
δ near 1; in particular every interior point of V* is in E(δ) for δ near 1.
Fudenberg–Levine–Maskin (1994), https://doi.org/10.2307/2951505 -/
theorem_wanted fudenberg_levine_maskin_imperfect_public_folk_theorem
    (π : (∀ i, A i) → Y → ℝ) (r : ∀ i, A i → Y → ℝ) :
    (∀ a y, 0 ≤ π a y) → (∀ a, ∑ y, π a y = 1) →
    (∀ (a : ∀ i, A i) (i : ι),
      LinearIndependent ℝ fun x : A i => fun y => π (Function.update a i x) y) →
    (∀ i j, i ≠ j → ∃ α : ∀ k, A k → ℝ, (∀ k, α k ∈ probSimplex (A k)) ∧
      Module.finrank ℝ (Submodule.span ℝ
        (Set.range (fun x : A i => fun y => sigProb π
          (Function.update α i (fun z => if z = x then 1 else 0)) y) ∪
        Set.range (fun x : A j => fun y => sigProb π
          (Function.update α j (fun z => if z = x then 1 else 0)) y))) =
        Fintype.card (A i) + Fintype.card (A j) - 1) →
    affineSpan ℝ (feasibleIR π r) = ⊤ →
    (∀ (W : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ), IsClosed W → Convex ℝ W →
      W ⊆ interior (feasibleIR π r) → (interior W).Nonempty → W = {v | F v ≤ 0} →
      ContDiff ℝ 2 F → (∀ v, F v = 0 → fderiv ℝ F v ≠ 0) →
      ∃ δ₀ < 1, ∀ δ ∈ Set.Ioo δ₀ 1, W ⊆ ppePayoffs π r δ) ∧
    ∀ v ∈ interior (feasibleIR π r), ∃ δ₀ < 1, ∀ δ ∈ Set.Ioo δ₀ 1, v ∈ ppePayoffs π r δ

end WantedExt.GameTheory.IncompleteInfoRepeatedMonitoringWanted
