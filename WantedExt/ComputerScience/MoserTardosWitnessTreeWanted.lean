/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.MoserTardos
public import MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open MeasureTheory ProbabilityTheory

attribute [local instance] Classical.propDecidable

namespace Cslib.Algorithms.Lean.MoserTardos

/-- **Witness tree data.** Vertices are paths from the root `[]`; `label p` is `some e`
for vertices and `none` elsewhere (see `WitnessTree.IsTree`). Tree invariants are separate
predicates. -/
structure WitnessTree (F : Type*) where
  /-- Vertex paths from the root. -/
  verts : Finset (List ℕ)
  /-- Label of each vertex path, `none` off `verts`. -/
  label : List ℕ → Option F

/-- **Tree invariants.** The root is present, every non-root vertex has its parent present,
child indices leave no gaps, and labels are `some` exactly on vertices. -/
def WitnessTree.IsTree {F : Type*} (τ : WitnessTree F) : Prop :=
  [] ∈ τ.verts ∧
  (∀ (p : List ℕ) (k : ℕ), p ++ [k] ∈ τ.verts → p ∈ τ.verts) ∧
  (∀ p ∈ τ.verts, ∀ k : ℕ, p ++ [k] ∈ τ.verts → ∀ j < k, p ++ [j] ∈ τ.verts) ∧
  (∀ p, p ∈ τ.verts ↔ (τ.label p).isSome)

/-- **Witness tree.** A finite rooted tree whose every child label is equal or adjacent
(in `M.dependencyGraph`) to its parent label. -/
def WitnessTree.IsWitness {V E : Type*} {X : V → Type*} [Finite V] [Finite E]
    [∀ v, MeasurableSpace (X v)] (M : VariableModel V E X) (τ : WitnessTree E) : Prop :=
  τ.IsTree ∧ ∀ p ∈ τ.verts, ∀ k : ℕ, p ++ [k] ∈ τ.verts → ∀ e f : E,
    τ.label p = some e → τ.label (p ++ [k]) = some f →
    (f = e ∨ M.dependencyGraph.Adj f e)

/-- **Proper tree.** `τ` satisfies `IsTree`, and distinct children of the same vertex carry
distinct labels. The equal-or-adjacent parent-child condition is the separate predicate
`IsWitness`. -/
def WitnessTree.IsProper {F : Type*} (τ : WitnessTree F) : Prop :=
  τ.IsTree ∧ ∀ p ∈ τ.verts, ∀ k₁ k₂ : ℕ, p ++ [k₁] ∈ τ.verts → p ++ [k₂] ∈ τ.verts →
    τ.label (p ++ [k₁]) = τ.label (p ++ [k₂]) → k₁ = k₂

/-- **Sorted children.** `τ` satisfies `IsTree`, and children appear in strictly increasing
label order. With a linear order on labels, each isomorphism class of proper trees satisfying
`IsTree` has exactly one representative satisfying `IsSorted`. -/
def WitnessTree.IsSorted {F : Type*} [LT F] (τ : WitnessTree F) : Prop :=
  τ.IsTree ∧ ∀ p ∈ τ.verts, ∀ k₁ k₂ : ℕ, p ++ [k₁] ∈ τ.verts → p ++ [k₂] ∈ τ.verts →
    ∀ e₁ e₂ : F, τ.label (p ++ [k₁]) = some e₁ → τ.label (p ++ [k₂]) = some e₂ →
    k₁ < k₂ → e₁ < e₂

/-- **No equal-or-adjacent labels at the same depth.** `τ` satisfies `IsTree`, and any two
distinct vertices of equal path length carry labels that are neither equal nor adjacent
(in `M.dependencyGraph`). This implies properness. -/
def WitnessTree.NoAdjacentAtSameDepth {V E : Type*} {X : V → Type*} [Finite V] [Finite E]
    [∀ v, MeasurableSpace (X v)] (M : VariableModel V E X) (τ : WitnessTree E) : Prop :=
  τ.IsTree ∧ ∀ p ∈ τ.verts, ∀ q ∈ τ.verts, p.length = q.length → p ≠ q →
    ∀ e f : E, τ.label p = some e → τ.label q = some f →
    ¬(e = f ∨ M.dependencyGraph.Adj e f)

/-- **Labelled rooted-tree isomorphism.** Mutually inverse vertex maps `f` and `g` between the
vertex sets, mapping the root to the root, preserving child edges in both directions, and
preserving vertex labels. `IsTree` is not imposed by `Iso` itself. With a linear order on
labels, each isomorphism class of proper trees satisfying `IsTree` has exactly one
representative satisfying `IsSorted`. -/
def WitnessTree.Iso {F : Type*} (τ σ : WitnessTree F) : Prop :=
  ∃ f g : List ℕ → List ℕ,
    (∀ p ∈ τ.verts, f p ∈ σ.verts ∧ g (f p) = p) ∧
    (∀ q ∈ σ.verts, g q ∈ τ.verts ∧ f (g q) = q) ∧
    f [] = [] ∧
    (∀ p ∈ τ.verts, ∀ k : ℕ, p ++ [k] ∈ τ.verts → ∃ j, f (p ++ [k]) = f p ++ [j]) ∧
    (∀ q ∈ σ.verts, ∀ j : ℕ, q ++ [j] ∈ σ.verts → ∃ k, g (q ++ [j]) = g q ++ [k]) ∧
    (∀ p ∈ τ.verts, τ.label p = σ.label (f p))

/-- **Single-event probability.** The `resamplingTableMeasure` of tables where `e` holds
in column `0`; all columns share the same law. -/
noncomputable def VariableModel.eventProbability {V E : Type*} {X : V → Type*} [Finite V]
    [Finite E] [∀ v, MeasurableSpace (X v)] (M : VariableModel V E X)
    (μ : (v : V) → Measure (X v)) [∀ v, IsProbabilityMeasure (μ v)] (e : E) : ENNReal :=
  (resamplingTableMeasure μ) {T : ResamplingTable X | M.Holds (fun v ↦ T (v, 0)) e}

/-- **Tree weight.** The product over vertices of their single-event probabilities.
The `1` factor for `none` labels is dead for trees satisfying `IsTree`. -/
noncomputable def WitnessTree.weight {V E : Type*} {X : V → Type*} [Finite V] [Finite E]
    [∀ v, MeasurableSpace (X v)] (M : VariableModel V E X)
    (μ : (v : V) → Measure (X v)) [∀ v, IsProbabilityMeasure (μ v)]
    (τ : WitnessTree E) : ENNReal :=
  ∏ p ∈ τ.verts, ((τ.label p).map (M.eventProbability μ)).getD 1

/-- **Deepest equal-or-adjacent vertex.** The deepest vertex of `τ` whose label is equal
to `e` or adjacent to it, or `none` if there is none. Ties are broken arbitrarily. -/
noncomputable def WitnessTree.findDeepest {V E : Type*} {X : V → Type*} [Finite V] [Finite E]
    [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (τ : WitnessTree E) (e : E) : Option (List ℕ) :=
  let cands :=
    τ.verts.toList.filter (fun p ↦ match τ.label p with
      | some f => decide (f = e ∨ M.dependencyGraph.Adj e f)
      | none => false)
  cands.foldl (fun best p ↦ match best with
    | none => some p
    | some q => if q.length < p.length then some p else some q) none

/-- **Attach a vertex.** Insert `p ++ [d]`, where `d` is the least absent child index of `p`,
assign it label `some e`, and leave other labels unchanged. When `τ` satisfies `IsTree` and
`p ∈ τ.verts`, this attaches a new leaf labelled `e` to `p` at the smallest free index. -/
noncomputable def WitnessTree.attach {F : Type*} (τ : WitnessTree F) (p : List ℕ)
    (e : F) : WitnessTree F :=
  let d :=
    ((List.range (τ.verts.card + 1)).find? (fun k ↦ decide (p ++ [k] ∉ τ.verts))).getD
      (τ.verts.card + 1)
  let p' := p ++ [d]
  ⟨insert p' τ.verts, fun q ↦ if q = p' then some e else τ.label q⟩

/-- **Witness tree of a log step.** From a chronological log `C` and index `t` with event
`e`, start with a root labelled `e`, scan earlier steps backwards, and attach each earlier
event that is equal or adjacent to some current vertex as a child of a deepest such vertex,
skipping the rest. Returns `none` when `C[t]?` is `none`. -/
noncomputable def WitnessTree.witnessTreeOfLog {V E : Type*} {X : V → Type*} [Finite V]
    [Finite E] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (C : List E) (t : ℕ) : Option (WitnessTree E) :=
  match C[t]? with
  | none => none
  | some e =>
    let init : WitnessTree E := ⟨{[]}, fun q ↦ if q = [] then some e else none⟩
    let js := (List.range t).reverse
    let τ := js.foldl (fun acc j ↦ match C[j]? with
      | none => acc
      | some ej =>
        match WitnessTree.findDeepest M acc ej with
        | none => acc
        | some p => WitnessTree.attach acc p ej) init
    some τ

/-- **Moser–Tardos witness tree lemma.** For finite variable and event label types with a
linear order on labels, measurable value spaces, per-variable probability laws, and a valid
selection rule, let `τ(t)` be the witness tree built from the execution log by scanning
backwards from step `t` and attaching each earlier equal-or-adjacent event to a deepest
matching vertex. Every `τ(t)` is proper, and indeed no two vertices at the same depth carry
equal or adjacent labels. For every fixed tree `τ`, the probability over resampling tables
that some `τ(t)` is isomorphic to `τ` as a labelled rooted tree is at most the product over
`τ`'s vertices of the single-event probabilities. Moreover, if `x : E → [0, 1)` and `Γ`
covering all dependency neighbours satisfy the general local-lemma inequalities, the sum
over all proper witness trees rooted at `i` is at most `x i / (1 - x i)`. Probabilities
are in `ENNReal`; the occurrence event uses the outer measure since the rule may be
non-measurable. Labels are `none` off vertices, so sorted children count each unordered
proper tree once. The linear order on `E` is without loss for finite labels `{1, …, m}`.

Source: Robin A. Moser and Gábor Tardos, “A Constructive Proof of the General Lovász Local
Lemma,” *Journal of the ACM* 57(2), Article 11 (2010), Lemma 2.1 and §3,
doi:10.1145/1667053.1667060. -/
theorem_wanted VariableModel.witness_tree_lemma {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [LinearOrder E]
    [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (μ : (v : V) → Measure (X v))
    [∀ v, IsProbabilityMeasure (μ v)] (rule : SelectionRule M Seed) :
    (∀ (seed : Seed) (T : ResamplingTable X) (t : ℕ) (τ : WitnessTree E),
      WitnessTree.witnessTreeOfLog M ((M.run rule seed T (t + 1)).log) t = some τ →
      τ.IsProper ∧ τ.NoAdjacentAtSameDepth M) ∧
    (∀ (seed : Seed) (τ : WitnessTree E),
      (resamplingTableMeasure μ) {T : ResamplingTable X | ∃ t : ℕ, ∃ τ' : WitnessTree E,
        WitnessTree.witnessTreeOfLog M ((M.run rule seed T (t + 1)).log) t = some τ' ∧
        τ'.Iso τ} ≤
        τ.weight M μ) ∧
    (∀ (i : E) (x : E → ℝ), (∀ j, 0 ≤ x j) → (∀ j, x j < 1) →
      ∀ (Γ : E → Finset E), (∀ a b, M.dependencyGraph.Adj a b → b ∈ Γ a) →
      (∀ a, M.eventProbability μ a ≤ ENNReal.ofReal (x a * ∏ j ∈ Γ a, (1 - x j))) →
      ∑' (τ : {τ : WitnessTree E // τ.IsWitness M ∧ τ.IsProper ∧ τ.IsSorted ∧ τ.label [] = some i}),
        (τ.val.weight M μ) ≤ ENNReal.ofReal (x i / (1 - x i)))

end Cslib.Algorithms.Lean.MoserTardos
