/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Percolation.LabelledBondPercolation

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Probability.LabelledBondPercolation

namespace BondGraph

/-- The boundary-to-volume infimum in the extended nonnegative reals. Infinite boundaries
contribute `⊤`, and the infimum is `⊤` when there are no nonempty finite vertex sets. -/
noncomputable def vertexExpansionENNReal {V E : Type*} (G : BondGraph V E) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ A : Finset V, A.Nonempty ∧
    r = ((G.vertexBoundary A).encard : ℝ≥0∞) / (A.card : ℝ≥0∞)}

/-- Extended distance in the simple open graph, with `⊤` for unreachable pairs. -/
noncomputable def intrinsicEDistance {V E : Type*} (G : BondGraph V E)
    (ω : Set E) (x y : V) : ℕ∞ :=
  (G.openGraph ω).edist x y

/-- Extended distance in the all-label simple graph, with `⊤` for unreachable pairs. -/
noncomputable def ambientEDistance {V E : Type*} (G : BondGraph V E) (x y : V) : ℕ∞ :=
  G.fullGraph.edist x y

end BondGraph

/-- Independent uniform draws indexed by the separate bond-label type, retained at `≤ p`,
induce the product Bernoulli-`p` law, including loop and parallel labels. The labelled model
has incident-label local finiteness, incidence-preserving vertex and label automorphisms,
finite orbit representatives, reflexive finite-path connectivity, and loop-discarding simple
projection. Its clusters, root-free thresholds, complex `ℓ²` kernel and extended norm,
boundary, distances, and right-multiplication Cayley specialization obey the specifications below.

Arbitrary events are evaluated by outer mass; connection and existence have their probability
interpretation for measurable events. Almost-sure uniqueness uses zero outer mass of the
complement. Expansion uses `Set.encard` in `ℝ≥0∞`, without a local-finiteness hypothesis;
label-local finiteness ensures finite boundaries. Both distances use `SimpleGraph.edist`
in `ℕ∞`. The extended helpers specify these quantities separately from the imported
real-valued expansion and natural-valued distances.

Sources: [CriticalPercolation.lean, lines 8–48](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CriticalPercolation.lean#L8-L48),
[BenjaminiSchramm.lean, lines 12–88 and 99–176](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BenjaminiSchramm.lean#L12-L176),
and [CayleyPercolation.lean, lines 14–66](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CayleyPercolation.lean#L14-L66).
-/
theorem_wanted independent_bonds_spec
    (V E Γ : Type*) [DecidableEq V] [Group Γ] [DecidableEq Γ]
    (G : BondGraph V E) (p : unitInterval) (S : Finset Γ) :
    uniformLabelLaw E = Measure.infinitePi (fun _ : E ↦ (volume : Measure unitInterval)) ∧
    (∀ (labels : E → unitInterval) (e : E),
      e ∈ retainedLabels labels p ↔ labels e ≤ p) ∧
    IsSetBernoulli (fun labels : E → unitInterval ↦ retainedLabels labels p)
      (Set.univ : Set E) p (uniformLabelLaw E) ∧
    (∀ x : V, G.incidentLabels x = {e | x ∈ G.ends e}) ∧
    (G.LocallyFinite ↔ ∀ x : V, (G.incidentLabels x).Finite) ∧
    (∀ (v : V ≃ V) (e : E ≃ E),
      (∃ a : G.Aut, a.vertex = v ∧ a.edge = e) ↔
        ∀ i : E, G.ends (e i) = Sym2.map v (G.ends i)) ∧
    (G.QuasiTransitive ↔
      ∃ R : Finset V, ∀ x : V, ∃ y ∈ R, ∃ a : G.Aut, a.vertex y = x) ∧
    (∀ (ω : Set E) (x y : V),
      (G.openGraph ω).Adj x y ↔ x ≠ y ∧ ∃ e ∈ ω, G.ends e = s(x, y)) ∧
    (∀ (ω : Set E) (x y : V),
      (G.openGraph ω).Reachable x y ↔ Relation.ReflTransGen (G.OpenStep ω) x y) ∧
    (∀ ω : Set E, G.openGraph {e ∈ ω | ¬ (G.ends e).IsDiag} = G.openGraph ω) ∧
    (∀ (ω : Set E) (x : V), G.cluster ω x = {y | (G.openGraph ω).Reachable x y}) ∧
    (∀ ω : Set E,
      G.infiniteClusters ω = {C | C.Infinite ∧ ∃ x : V, C = G.cluster ω x}) ∧
    G.percolates = {ω | ∃ x : V, (G.cluster ω x).Infinite} ∧
    G.uniqueInfiniteCluster = {ω | ∃! C : Set V, C ∈ G.infiniteClusters ω} ∧
    G.pc = sInf {q : unitInterval | 0 < setBernoulli (Set.univ : Set E) q G.percolates} ∧
    G.pu = sInf {q : unitInterval |
      setBernoulli (Set.univ : Set E) q (G.uniqueInfiniteCluster)ᶜ = 0} ∧
    (∀ x y : V, G.twoPoint p x y =
      (setBernoulli (Set.univ : Set E) p {ω | y ∈ G.cluster ω x}).toReal) ∧
    (∀ T : ComplexL2 V →L[ℂ] ComplexL2 V,
      G.HasKernel p T ↔ ∀ x y : V, (T (lp.single 2 y (1 : ℂ))) x = (G.twoPoint p x y : ℂ)) ∧
    (G.OperatorBounded p ↔ ∃ T : ComplexL2 V →L[ℂ] ComplexL2 V, G.HasKernel p T) ∧
    G.p₂ = sSup {q : unitInterval | G.OperatorBounded q} ∧
    G.operatorNorm p = sInf {r : ℝ≥0∞ | ∃ T : ComplexL2 V →L[ℂ] ComplexL2 V,
      G.HasKernel p T ∧ r = ENNReal.ofReal ‖T‖} ∧
    (¬ G.OperatorBounded p → G.operatorNorm p = ⊤) ∧
    (∀ A : Finset V, G.vertexBoundary A = {y | y ∉ A ∧ ∃ x ∈ A, G.fullGraph.Adj x y}) ∧
    (G.LocallyFinite → ∀ A : Finset V, (G.vertexBoundary A).Finite) ∧
    G.vertexExpansionENNReal = sInf {r : ℝ≥0∞ | ∃ A : Finset V,
      A.Nonempty ∧ r = ((G.vertexBoundary A).encard : ℝ≥0∞) / (A.card : ℝ≥0∞)} ∧
    (∀ (ω : Set E) (x y : V), G.intrinsicEDistance ω x y = (G.openGraph ω).edist x y) ∧
    G.fullGraph = G.openGraph Set.univ ∧
    (∀ x y : V, G.ambientEDistance x y = G.fullGraph.edist x y) ∧
    (∀ (x g : Γ), g ∈ S →
      ∃! e : CayleyLabel S, (cayley S).ends e = s(x, x * g)) ∧
    (cayley S).fullGraph = SimpleGraph.mulCayley (S : Set Γ) ∧
    (RightFolner Γ ↔ ∀ (K : Finset Γ) (ε : ℝ), 0 < ε →
      ∃ A : Finset Γ, A.Nonempty ∧
        ∀ k ∈ K, (((A.image fun a ↦ a * k) \ A).card : ℝ) < ε * (A.card : ℝ))

end MathlibExt.Probability.LabelledBondPercolation
