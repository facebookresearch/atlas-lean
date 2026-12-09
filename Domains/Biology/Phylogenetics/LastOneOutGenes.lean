/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.BinomialEventCount

/-!
# Last-one-out gene distributions on a tree under differential loss

A gene present at the top of the stem edge of a rooted tree with edge lengths is lost along each
lineage by a continuous-time Markov process with loss rate `μ > 0`: the gene leaves the state
"present" for the absorbing state "absent" at rate `μ`, so a gene present at the upper end of an
edge is lost after an exponential waiting time with rate `μ`, measured from that end, and
survives an edge of length `ℓ ≥ 0` when the waiting time exceeds `ℓ`, which has probability
`e^{-μℓ}`. Losses on different edges, and so on different lineages below a vertex, are
independent. Bremer, Martin and Steel (2025) compute the probability `φ_T` that the gene ends in
exactly one leaf of the tree `T` (a *last-one-out* distribution) and the probability `π_T` that
it ends in no leaf, by a recursion over the subtrees.

## The model

* `PlantedTree α`: a rooted tree with a stem edge above its root and a label of type `α` on every
  edge; a `PlantedTree ℝ` carries edge lengths. `T.Edge` is the finite type of its edges, the stem
  included, and `T.Leaf` the finite type of its leaves.
* `lossTimes μ T`: the product over the edges of the exponential distribution
  `ProbabilityTheory.expMeasure μ`, the joint law of independent loss times `τ e`, one per edge.
* `Retained T τ v`: under the loss times `τ`, every edge on the path from the top of the stem to the
  leaf `v` is shorter than its loss time, so the gene reaches `v`. A lost gene is never regained.
* `lastOneOutProb μ T` (`φ_T`) and `noLeafProb μ T` (`π_T`): the probabilities, under
  `lossTimes μ T`, that the gene is retained at exactly one leaf and at no leaf.
* `lastOneOutDP μ T`: a dynamic program from the leaves to the root, in the cost model below.

## Main results

`lastOneOut_gene_distribution` states, for a loss rate `μ > 0`:

* the recursion of Bremer, Martin and Steel (Proposition 1) at a stem of length `ℓ > 0` above
  `k ≥ 2` subtrees with positive edge lengths, with the probability `e^{-μℓ}` of surviving the
  stem; its binary case `k = 2`; and its base case, a leaf edge of length `ℓ > 0`;
* on a tree with positive edge lengths, that `lastOneOutDP` computes `(φ_S, π_S)` for every
  subtree `S` at a cost of at most `11` per edge, and that the number of last-one-out genes among
  `n` genes lost independently is binomial with parameters `n` and `φ_T`;
* on the star tree of `N` leaf edges of length `h > 0` below a stem of length `0`:
  `φ_T = N x (1 - x)^{N-1}` with `x = e^{-μh}`; for `N ≥ 2`, its maximum `(1 - 1/N)^{N-1}` over
  `μ > 0`, attained at `μ = (log N)/h` and only there; the limit `e^{-1}` of `(1 - 1/N)^{N-1}` as
  `N → ∞`; the average `1/(N+1)` of `φ_T`, for `N ≥ 1`, under a uniform prior on the loss
  probability `1 - e^{-μh}` of a leaf edge, which tends to `0`; and the average over a loss rate
  uniform on `[a, b]`, for `0 ≤ a < b`, which tends to `0` as `N → ∞`.

The recursion holds for any number of subtrees and nonnegative edge lengths (`noLeafProb_node`,
`lastOneOutProb_node`). It writes `φ_T` as `e^{-μℓ} ∑_i φ_i ∏_{j ≠ i} π_j`; the source writes
`e^{-μℓ} π_1 ⋯ π_k ∑_i φ_i / π_i`, which agrees with it when every `π_i` is nonzero. The source's
appendix gives the average under the uniform prior as `2/((N+1)(N+2))`: its change of variables
`u = 1 - e^{-x}` drops the Jacobian, as `e^{-2x} dx = (1 - u) du`, and the average is
`N ∫_0^1 (1 - u) u^{N-1} du = 1/(N+1)`.

## Cost model

`lastOneOutDP` runs in `Cslib.Algorithms.Lean.TimeM` and charges one unit for each real addition,
subtraction, multiplication, negation and exponential. It computes `s = e^{-μℓ}` (a product, a
negation and an exponential) once for each edge of length `ℓ`: `4` at a leaf, for `s` and `1 - s`;
at a node, the costs of the runs on its subtrees, `4` for each subtree whose pair `(f, p)` is
merged into the running pair `(P, F)` by `(P, F) ↦ (P p, F p + P f)`, and `7` for `s`, `s F`,
`1 - s`, `s P` and the sum `(1 - s) + s P`. Building the output tree costs nothing.

## References

* N. Bremer, W. F. Martin and M. Steel, *Surprising effects of differential loss in genome
  evolution: the last-one-out*, FEMS Microbiology Letters 372 (2025), fnaf051, Section
  "Mathematical modeling and algorithms" (Proposition 1 and the star tree) and the appendix
  (analysis of the star tree), <https://doi.org/10.1093/femsle/fnaf051>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset Filter Topology
open Cslib.Algorithms.Lean

namespace Domains.Biology.Phylogenetics.LastOneOutGenes

/-- **Planted tree for the last-one-out gene model.** A rooted tree with a stem edge above its
root and a label of type `α` on every edge: `leaf a` is a single leaf edge with label `a`, and
`node a k sub` is a stem edge with label `a` whose lower end is the root of the `k` planted trees
`sub 0, …, sub (k - 1)`, each attached by its own stem edge. Every `k` is allowed: `node a 1 sub`
is a stem edge above a single planted tree, and `node a 0 sub` is a stem edge with nothing below
it, whose lower end is no leaf, as the leaves are the lower ends of the `leaf` edges. In
`PlantedTree ℝ` the labels are the edge lengths. -/
inductive PlantedTree (α : Type*) where
  /-- A single leaf edge with label `a`. -/
  | leaf (a : α) : PlantedTree α
  /-- A stem edge with label `a` above the root of the planted trees `sub i`. -/
  | node (a : α) (k : ℕ) (sub : Fin k → PlantedTree α) : PlantedTree α

namespace PlantedTree

variable {α β : Type*}

-- The edges of a planted tree: its stem and the edges of its subtrees.
def Edge : PlantedTree α → Type
  | leaf _ => Unit
  | node _ k sub => Option (Σ i : Fin k, Edge (sub i))

-- The leaves of a planted tree: those of its subtrees.
def Leaf : PlantedTree α → Type
  | leaf _ => Unit
  | node _ k sub => Σ i : Fin k, Leaf (sub i)

instance instFintypeEdge : (T : PlantedTree α) → Fintype T.Edge
  | leaf _ => inferInstanceAs (Fintype Unit)
  | node _ k sub =>
    letI := fun i => instFintypeEdge (sub i)
    inferInstanceAs (Fintype (Option (Σ i : Fin k, (sub i).Edge)))

instance instDecidableEqEdge : (T : PlantedTree α) → DecidableEq T.Edge
  | leaf _ => inferInstanceAs (DecidableEq Unit)
  | node _ k sub =>
    letI := fun i => instDecidableEqEdge (sub i)
    inferInstanceAs (DecidableEq (Option (Σ i : Fin k, (sub i).Edge)))

instance instFintypeLeaf : (T : PlantedTree α) → Fintype T.Leaf
  | leaf _ => inferInstanceAs (Fintype Unit)
  | node _ k sub =>
    letI := fun i => instFintypeLeaf (sub i)
    inferInstanceAs (Fintype (Σ i : Fin k, (sub i).Leaf))

instance instUniqueEdgeLeaf (a : α) : Unique (leaf a).Edge := inferInstanceAs (Unique Unit)

instance instUniqueLeafLeaf (a : α) : Unique (leaf a).Leaf := inferInstanceAs (Unique Unit)

-- The stem edge of a node.
def stemEdge (a : α) (k : ℕ) (sub : Fin k → PlantedTree α) : (node a k sub).Edge := none

-- The edge `e` of the subtree `sub i`, as an edge of the node.
def subEdge {a : α} {k : ℕ} {sub : Fin k → PlantedTree α} (i : Fin k) (e : (sub i).Edge) :
    (node a k sub).Edge :=
  some ⟨i, e⟩

-- The leaf `v` of the subtree `sub i`, as a leaf of the node.
def subLeaf {a : α} {k : ℕ} {sub : Fin k → PlantedTree α} (i : Fin k) (v : (sub i).Leaf) :
    (node a k sub).Leaf :=
  ⟨i, v⟩

-- The label of an edge.
def label : (T : PlantedTree α) → T.Edge → α
  | leaf a, _ => a
  | node a _ _, none => a
  | node _ _ sub, some ⟨i, e⟩ => label (sub i) e

-- The label of the stem edge.
def stemLabel : PlantedTree α → α
  | leaf a => a
  | node a _ _ => a

-- The tree of the same shape whose label on the stem edge of each subtree `S` is `f S`.
def subtreeMap (f : PlantedTree α → β) : PlantedTree α → PlantedTree β
  | leaf a => leaf (f (leaf a))
  | node a k sub => node (f (node a k sub)) k fun i => subtreeMap f (sub i)

@[simp] lemma label_leaf (a : α) (e : (leaf a).Edge) : (leaf a).label e = a := rfl

@[simp] lemma label_stemEdge (a : α) (k : ℕ) (sub : Fin k → PlantedTree α) :
    (node a k sub).label (stemEdge a k sub) = a := rfl

@[simp] lemma label_subEdge {a : α} {k : ℕ} {sub : Fin k → PlantedTree α} (i : Fin k)
    (e : (sub i).Edge) : (node a k sub).label (subEdge i e) = (sub i).label e := rfl

@[simp] lemma stemLabel_subtreeMap (f : PlantedTree α → β) (T : PlantedTree α) :
    (T.subtreeMap f).stemLabel = f T := by
  cases T <;> rfl

lemma forall_edge_node {a : α} {k : ℕ} {sub : Fin k → PlantedTree α}
    {p : (node a k sub).Edge → Prop} :
    (∀ e, p e) ↔ p (stemEdge a k sub) ∧ ∀ i e, p (subEdge i e) :=
  ⟨fun h => ⟨h _, fun i e => h _⟩, fun h e => by
    rcases (e : Option (Σ i : Fin k, (sub i).Edge)) with _ | ⟨i, e⟩
    exacts [h.1, h.2 i e]⟩

lemma forall_leaf_node {a : α} {k : ℕ} {sub : Fin k → PlantedTree α}
    {p : (node a k sub).Leaf → Prop} : (∀ v, p v) ↔ ∀ i v, p (subLeaf i v) :=
  ⟨fun h i v => h (subLeaf i v), fun h v => h v.1 v.2⟩

lemma card_edge_node (a : α) (k : ℕ) (sub : Fin k → PlantedTree α) :
    Fintype.card (node a k sub).Edge = 1 + ∑ i, Fintype.card (sub i).Edge := by
  rw [show Fintype.card (node a k sub).Edge =
      Fintype.card (Option (Σ i : Fin k, (sub i).Edge)) from Fintype.card_congr (Equiv.refl _),
    Fintype.card_option, Fintype.card_sigma, add_comm]

end PlantedTree

open PlantedTree

/-! ### The model -/

/-- **Loss times of the last-one-out gene model.** For a loss rate `μ` and a planted tree `T` with
edge lengths, the product `Measure.pi` over the edges of `T` of the exponential distribution
`expMeasure μ` with rate `μ`: the joint law of independent loss times `τ e`, one for each edge `e`,
where `τ e` is the waiting time to loss of a gene present at the upper end of `e`, measured from
that end. -/
noncomputable def lossTimes (μ : ℝ) (T : PlantedTree ℝ) : Measure (T.Edge → ℝ) :=
  Measure.pi fun _ => expMeasure μ

/-- **Retention of a gene at a leaf in the last-one-out model.** For loss times `τ : T.Edge → ℝ`
and a leaf `v` of `T`, every edge on the path from the top of the stem of `T` to `v` is shorter
than its loss time, so that the gene, present at the top of the stem and never regained once
lost, reaches `v`: the leaf edge `leaf ℓ` has `ℓ < τ e`, and for `node ℓ k sub` the stem is
shorter than its loss time and `v` is retained in the subtree `sub i` that holds it. -/
def Retained : (T : PlantedTree ℝ) → (T.Edge → ℝ) → T.Leaf → Prop
  | leaf ℓ, τ, _ => ℓ < τ default
  | node ℓ k sub, τ, ⟨i, v⟩ =>
    ℓ < τ (stemEdge ℓ k sub) ∧ Retained (sub i) (fun e => τ (subEdge i e)) v

/-- **Last-one-out probability `φ_T`.** The probability, under the loss times `lossTimes μ T`,
that the gene present at the top of the stem of `T` is retained at exactly one leaf of `T`. -/
noncomputable def lastOneOutProb (μ : ℝ) (T : PlantedTree ℝ) : ℝ :=
  (lossTimes μ T).real {τ | ∃! v, Retained T τ v}

/-- **Probability `π_T` that a gene is in no leaf, in the last-one-out model.** The probability,
under the loss times `lossTimes μ T`, that the gene present at the top of the stem of `T` is
retained at no leaf of `T`. -/
noncomputable def noLeafProb (μ : ℝ) (T : PlantedTree ℝ) : ℝ :=
  (lossTimes μ T).real {τ | ∀ v, ¬ Retained T τ v}

lemma retained_leaf (ℓ : ℝ) (τ : (leaf ℓ).Edge → ℝ) (v : (leaf ℓ).Leaf) :
    Retained (leaf ℓ) τ v ↔ ℓ < τ default := Iff.rfl

lemma retained_subLeaf {ℓ : ℝ} {k : ℕ} {sub : Fin k → PlantedTree ℝ}
    (τ : (node ℓ k sub).Edge → ℝ) (i : Fin k) (v : (sub i).Leaf) :
    Retained (node ℓ k sub) τ (subLeaf i v) ↔
      ℓ < τ (stemEdge ℓ k sub) ∧ Retained (sub i) (fun e => τ (subEdge i e)) v :=
  Iff.rfl

lemma isProbabilityMeasure_lossTimes {μ : ℝ} (hμ : 0 < μ) (T : PlantedTree ℝ) :
    IsProbabilityMeasure (lossTimes μ T) := by
  have := isProbabilityMeasure_expMeasure hμ
  unfold lossTimes
  infer_instance

/-! ### Survival patterns

A gene that is present at the upper end of an edge survives it when the loss time of the edge
exceeds its length. The events of the model depend on the loss times only through the pattern of
the edges that would be survived, whose bits are independent with probability `e^{-μℓ}` of `true`.
-/

section Patterns

-- `1` if `p` holds and `0` otherwise.
private noncomputable def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

private lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]

private lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

private lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

private lemma ind_forall {ι : Type*} [Fintype ι] (p : ι → Prop) :
    ind (∀ i, p i) = ∏ i, ind (p i) := by
  by_cases h : ∀ i, p i
  · rw [ind_pos h]
    exact (Finset.prod_eq_one fun i _ => ind_pos (h i)).symm
  · rw [ind_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_neg hi)).symm

private lemma ind_exists_of_unique {ι : Type*} [Fintype ι] (p : ι → Prop)
    (h : ∀ i j, p i → p j → i = j) : ind (∃ i, p i) = ∑ i, ind (p i) := by
  by_cases hex : ∃ i, p i
  · obtain ⟨i, hi⟩ := hex
    rw [ind_pos ⟨i, hi⟩, Finset.sum_eq_single i
      (fun j _ hji => ind_neg fun hj => hji (h j i hj hi))
      (fun hi' => absurd (Finset.mem_univ i) hi'), ind_pos hi]
  · rw [ind_neg hex]
    exact (Finset.sum_eq_zero fun i _ => ind_neg fun hi => hex ⟨i, hi⟩).symm

private lemma sum_pi_ind_mul_prod {k : ℕ} {κ : Fin k → Type*} [∀ i, Fintype (κ i)]
    (W : ∀ i, κ i → ℝ) (P : ∀ i, κ i → Prop) :
    ∑ x : (∀ i, κ i), ind (∀ i, P i (x i)) * ∏ i, W i (x i) =
      ∏ i, ∑ y, ind (P i y) * W i y := by
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun x => ?_
  rw [ind_forall, ← Finset.prod_mul_distrib]

-- The probability of the bit `b` of an edge of length `ℓ`: `e^{-μℓ}` for `true`.
private noncomputable def bitWeight (μ ℓ : ℝ) (b : Bool) : ℝ :=
  if b then exp (-(μ * ℓ)) else 1 - exp (-(μ * ℓ))

private lemma sum_bitWeight (μ ℓ : ℝ) : ∑ b, bitWeight μ ℓ b = 1 := by
  simp [bitWeight]

private lemma expMeasure_real_Iic {μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : 0 ≤ ℓ) :
    (expMeasure μ).real (Set.Iic ℓ) = 1 - exp (-(μ * ℓ)) := by
  have := isProbabilityMeasure_expMeasure hμ
  rw [← cdf_eq_real, cdf_expMeasure_eq hμ]
  simp [hℓ]

private lemma expMeasure_real_Ioi {μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : 0 ≤ ℓ) :
    (expMeasure μ).real (Set.Ioi ℓ) = exp (-(μ * ℓ)) := by
  have := isProbabilityMeasure_expMeasure hμ
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, expMeasure_real_Iic hμ hℓ]
  ring

private lemma measurable_decide_lt (ℓ : ℝ) : Measurable fun t : ℝ => decide (ℓ < t) := by
  apply measurable_to_bool
  have : (fun t : ℝ => decide (ℓ < t)) ⁻¹' {true} = Set.Ioi ℓ := by ext t; simp
  rw [this]
  exact measurableSet_Ioi

private lemma map_expMeasure_real_singleton {μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : 0 ≤ ℓ) (b : Bool) :
    ((expMeasure μ).map fun t => decide (ℓ < t)).real {b} = bitWeight μ ℓ b := by
  rw [map_measureReal_apply (measurable_decide_lt ℓ) (measurableSet_singleton b)]
  cases b
  · have : (fun t : ℝ => decide (ℓ < t)) ⁻¹' {false} = Set.Iic ℓ := by ext t; simp
    rw [this, expMeasure_real_Iic hμ hℓ]
    simp [bitWeight]
  · have : (fun t : ℝ => decide (ℓ < t)) ⁻¹' {true} = Set.Ioi ℓ := by ext t; simp
    rw [this, expMeasure_real_Ioi hμ hℓ]
    simp [bitWeight]

-- Independent exponential times with rate `μ` exceed nonnegative thresholds `ℓ i`
-- independently, with probabilities `e^{-μ ℓ i}`.
private lemma measureReal_survival {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ℝ} (hμ : 0 < μ)
    {ℓ : ι → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i) (A : Set (ι → Bool)) :
    (Measure.pi fun _ : ι => expMeasure μ).real {τ | (fun i => decide (ℓ i < τ i)) ∈ A} =
      ∑ ω, ind (ω ∈ A) * ∏ i, bitWeight μ (ℓ i) (ω i) := by
  classical
  have := isProbabilityMeasure_expMeasure hμ
  set ν : ι → Measure Bool := fun i => (expMeasure μ).map fun t => decide (ℓ i < t) with hν
  have hS : Measurable fun (τ : ι → ℝ) (i : ι) => decide (ℓ i < τ i) :=
    measurable_pi_iff.2 fun i => (measurable_decide_lt (ℓ i)).comp (measurable_pi_apply i)
  have hmap : (Measure.pi fun _ : ι => expMeasure μ).map (fun τ i => decide (ℓ i < τ i)) =
      Measure.pi ν :=
    Measure.pi_map_pi (fun i => (measurable_decide_lt (ℓ i)).aemeasurable)
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have h1 : (Measure.pi fun _ : ι => expMeasure μ).real
      {τ | (fun i => decide (ℓ i < τ i)) ∈ A} = (Measure.pi ν).real A := by
    rw [← hmap, map_measureReal_apply hS hA]
    rfl
  have h2 : (Measure.pi ν).real A = ∑ ω ∈ univ.filter (· ∈ A), (Measure.pi ν).real {ω} := by
    rw [sum_measureReal_singleton]
    congr 1
    ext ω
    simp
  rw [h1, h2, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun ω => ?_
  by_cases hω : ω ∈ A
  · rw [ite_eq_left hω, ind_pos hω, one_mul, ← Set.univ_pi_singleton, measureReal_def,
      Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← measureReal_def, hν, map_expMeasure_real_singleton hμ (hℓ i)]
  · rw [ite_eq_right hω, ind_neg hω, zero_mul]

-- The gene is retained at a leaf of `T` under the survival pattern `ω` of the edges.
private def Alive : (T : PlantedTree ℝ) → (T.Edge → Bool) → T.Leaf → Prop
  | leaf _, ω, _ => ω default = true
  | node ℓ k sub, ω, ⟨i, v⟩ =>
    ω (stemEdge ℓ k sub) = true ∧ Alive (sub i) (fun e => ω (subEdge i e)) v

private lemma alive_leaf (ℓ : ℝ) (ω : (leaf ℓ).Edge → Bool) (v : (leaf ℓ).Leaf) :
    Alive (leaf ℓ) ω v ↔ ω default = true := Iff.rfl

private lemma alive_subLeaf {ℓ : ℝ} {k : ℕ} {sub : Fin k → PlantedTree ℝ}
    (ω : (node ℓ k sub).Edge → Bool) (i : Fin k) (v : (sub i).Leaf) :
    Alive (node ℓ k sub) ω (subLeaf i v) ↔
      ω (stemEdge ℓ k sub) = true ∧ Alive (sub i) (fun e => ω (subEdge i e)) v :=
  Iff.rfl

private lemma retained_iff_alive (T : PlantedTree ℝ) (τ : T.Edge → ℝ) (v : T.Leaf) :
    Retained T τ v ↔ Alive T (fun e => decide (T.label e < τ e)) v := by
  induction T with
  | leaf ℓ => exact (decide_eq_true_iff (p := ℓ < τ default)).symm
  | node ℓ k sub ih =>
    rcases v with ⟨i, v⟩
    exact and_congr (decide_eq_true_iff (p := ℓ < τ (stemEdge ℓ k sub))).symm (ih i _ v)

private lemma noneAlive_node {ℓ : ℝ} {k : ℕ} {sub : Fin k → PlantedTree ℝ}
    (ω : (node ℓ k sub).Edge → Bool) :
    (∀ v, ¬ Alive (node ℓ k sub) ω v) ↔
      (ω (stemEdge ℓ k sub) = false ∨ ∀ i v, ¬ Alive (sub i) (fun e => ω (subEdge i e)) v) := by
  rw [forall_leaf_node]
  simp only [alive_subLeaf, not_and]
  by_cases hs : ω (stemEdge ℓ k sub) = true <;> simp [hs]

private lemma oneAlive_node {ℓ : ℝ} {k : ℕ} {sub : Fin k → PlantedTree ℝ}
    (ω : (node ℓ k sub).Edge → Bool) :
    (∃! v, Alive (node ℓ k sub) ω v) ↔
      (ω (stemEdge ℓ k sub) = true ∧ ∃ i, (∃! v, Alive (sub i) (fun e => ω (subEdge i e)) v) ∧
        ∀ j, j ≠ i → ∀ v, ¬ Alive (sub j) (fun e => ω (subEdge j e)) v) := by
  constructor
  · rintro ⟨⟨i, v⟩, hv, huniq⟩
    refine ⟨hv.1, i, ⟨v, hv.2, fun w hw => ?_⟩, fun j hj w hw => ?_⟩
    · exact eq_of_heq (Sigma.mk.inj_iff.mp (huniq ⟨i, w⟩ ⟨hv.1, hw⟩)).2
    · exact hj (congrArg Sigma.fst (huniq ⟨j, w⟩ ⟨hv.1, hw⟩))
  · rintro ⟨hs, i, ⟨v, hv, huniq⟩, hother⟩
    refine ⟨⟨i, v⟩, ⟨hs, hv⟩, ?_⟩
    rintro ⟨j, w⟩ ⟨_, hw⟩
    by_cases hji : j = i
    · subst hji
      rw [huniq w hw]
    · exact absurd hw (hother j hji w)

-- Survival patterns on a node: the bit of the stem and a pattern on each subtree.
private def nodePatternEquiv (ℓ : ℝ) (k : ℕ) (sub : Fin k → PlantedTree ℝ) :
    ((node ℓ k sub).Edge → Bool) ≃ Bool × ((i : Fin k) → (sub i).Edge → Bool) where
  toFun ω := (ω (stemEdge ℓ k sub), fun i e => ω (subEdge i e))
  invFun p := fun (e : Option (Σ i : Fin k, (sub i).Edge)) =>
    match e with
    | none => p.1
    | some ⟨i, e⟩ => p.2 i e
  left_inv ω := by
    funext e
    rcases (e : Option (Σ i : Fin k, (sub i).Edge)) with _ | ⟨i, e⟩ <;> rfl
  right_inv _ := rfl

@[simp] private lemma nodePatternEquiv_symm_stemEdge (ℓ : ℝ) (k : ℕ)
    (sub : Fin k → PlantedTree ℝ) (b : Bool) (ω' : (i : Fin k) → (sub i).Edge → Bool) :
    (nodePatternEquiv ℓ k sub).symm (b, ω') (stemEdge ℓ k sub) = b := rfl

@[simp] private lemma nodePatternEquiv_symm_subEdge (ℓ : ℝ) (k : ℕ)
    (sub : Fin k → PlantedTree ℝ) (b : Bool) (ω' : (i : Fin k) → (sub i).Edge → Bool)
    (i : Fin k) (e : (sub i).Edge) :
    (nodePatternEquiv ℓ k sub).symm (b, ω') (subEdge i e) = ω' i e := rfl

private lemma sum_nodePattern (ℓ : ℝ) {k : ℕ} (sub : Fin k → PlantedTree ℝ)
    (F : ((node ℓ k sub).Edge → Bool) → ℝ) :
    ∑ ω, F ω = ∑ b : Bool, ∑ ω' : (i : Fin k) → (sub i).Edge → Bool,
      F ((nodePatternEquiv ℓ k sub).symm (b, ω')) := by
  rw [← Fintype.sum_prod_type' (f := fun b ω' => F ((nodePatternEquiv ℓ k sub).symm (b, ω')))]
  exact Fintype.sum_equiv (nodePatternEquiv ℓ k sub) _ _
    (fun ω => by rw [Equiv.symm_apply_apply])

private lemma sum_leafPattern (ℓ : ℝ) (F : ((leaf ℓ : PlantedTree ℝ).Edge → Bool) → ℝ) :
    ∑ ω, F ω = F (fun _ => true) + F (fun _ => false) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (leaf ℓ : PlantedTree ℝ).Edge Bool) F
    (fun b => F (fun _ => b))
    (fun ω => congrArg F (funext fun u => congrArg ω (Subsingleton.elim _ _))),
    Fintype.sum_bool]

-- The edges of a node are its stem and the edges of its subtrees.
private def nodeEdgeEquiv (ℓ : ℝ) (k : ℕ) (sub : Fin k → PlantedTree ℝ) :
    Option (Σ i : Fin k, (sub i).Edge) ≃ (node ℓ k sub).Edge :=
  Equiv.refl _

-- The probability of a survival pattern on `T`.
private noncomputable def treeWeight (μ : ℝ) (T : PlantedTree ℝ) (ω : T.Edge → Bool) : ℝ :=
  ∏ e, bitWeight μ (T.label e) (ω e)

private lemma sum_treeWeight (μ : ℝ) (T : PlantedTree ℝ) : ∑ ω, treeWeight μ T ω = 1 := by
  unfold treeWeight
  rw [← Fintype.prod_sum (fun e b => bitWeight μ (T.label e) b)]
  exact Finset.prod_eq_one fun e _ => sum_bitWeight μ _

private lemma treeWeight_leaf (μ ℓ : ℝ) (ω : (leaf ℓ : PlantedTree ℝ).Edge → Bool) :
    treeWeight μ (leaf ℓ) ω = bitWeight μ ℓ (ω default) := by
  unfold treeWeight
  exact Fintype.prod_unique (fun e => bitWeight μ ((leaf ℓ : PlantedTree ℝ).label e) (ω e))

private lemma treeWeight_node (μ ℓ : ℝ) {k : ℕ} (sub : Fin k → PlantedTree ℝ)
    (ω : (node ℓ k sub).Edge → Bool) :
    treeWeight μ (node ℓ k sub) ω =
      bitWeight μ ℓ (ω (stemEdge ℓ k sub)) *
        ∏ i, treeWeight μ (sub i) (fun e => ω (subEdge i e)) := by
  unfold treeWeight
  rw [← Fintype.prod_equiv (nodeEdgeEquiv ℓ k sub)
    (fun x => bitWeight μ ((node ℓ k sub).label (nodeEdgeEquiv ℓ k sub x))
      (ω (nodeEdgeEquiv ℓ k sub x))) _ (fun _ => rfl),
    Fintype.prod_option, Fintype.prod_sigma]
  rfl

private lemma sum_pi_treeWeight {k : ℕ} (μ : ℝ) (sub : Fin k → PlantedTree ℝ) :
    ∑ ω' : (i : Fin k) → (sub i).Edge → Bool, ∏ i, treeWeight μ (sub i) (ω' i) = 1 := by
  rw [← Fintype.prod_sum (fun i y => treeWeight μ (sub i) y)]
  exact Finset.prod_eq_one fun i _ => sum_treeWeight μ (sub i)

-- `π_T` and `φ_T` as sums over the survival patterns.
private noncomputable def noLeafSum (μ : ℝ) (T : PlantedTree ℝ) : ℝ :=
  ∑ ω, ind (∀ v, ¬ Alive T ω v) * treeWeight μ T ω

private noncomputable def oneLeafSum (μ : ℝ) (T : PlantedTree ℝ) : ℝ :=
  ∑ ω, ind (∃! v, Alive T ω v) * treeWeight μ T ω

private lemma noLeafSum_leaf (μ ℓ : ℝ) : noLeafSum μ (leaf ℓ) = 1 - exp (-(μ * ℓ)) := by
  unfold noLeafSum
  rw [sum_leafPattern]
  simp [alive_leaf, treeWeight_leaf, bitWeight, ind]

private lemma oneLeafSum_leaf (μ ℓ : ℝ) : oneLeafSum μ (leaf ℓ) = exp (-(μ * ℓ)) := by
  unfold oneLeafSum
  rw [sum_leafPattern]
  simp [alive_leaf, treeWeight_leaf, bitWeight, ind]

private lemma noLeafSum_node (μ ℓ : ℝ) {k : ℕ} (sub : Fin k → PlantedTree ℝ) :
    noLeafSum μ (node ℓ k sub) =
      (1 - exp (-(μ * ℓ))) + exp (-(μ * ℓ)) * ∏ i, noLeafSum μ (sub i) := by
  rw [noLeafSum, sum_nodePattern, Fintype.sum_bool]
  simp only [treeWeight_node, ind_congr (noneAlive_node _), nodePatternEquiv_symm_stemEdge,
    nodePatternEquiv_symm_subEdge, Bool.true_eq_false, false_or, bitWeight, ite_true,
    Bool.false_eq_true, ite_false, true_or, ind_pos trivial, one_mul]
  have h1 : ∑ x : (i : Fin k) → (sub i).Edge → Bool,
      ind (∀ i v, ¬ Alive (sub i) (x i) v) * (exp (-(μ * ℓ)) * ∏ i, treeWeight μ (sub i) (x i)) =
      exp (-(μ * ℓ)) * ∏ i, noLeafSum μ (sub i) := by
    simp_rw [mul_left_comm _ (exp (-(μ * ℓ)))]
    rw [← Finset.mul_sum, sum_pi_ind_mul_prod (fun i y => treeWeight μ (sub i) y)
      (fun i y => ∀ v, ¬ Alive (sub i) y v)]
    rfl
  have h2 : ∑ x : (i : Fin k) → (sub i).Edge → Bool,
      (1 - exp (-(μ * ℓ))) * ∏ i, treeWeight μ (sub i) (x i) = 1 - exp (-(μ * ℓ)) := by
    rw [← Finset.mul_sum, sum_pi_treeWeight, mul_one]
  rw [h1, h2, add_comm]

private lemma oneLeafSum_node (μ ℓ : ℝ) {k : ℕ} (sub : Fin k → PlantedTree ℝ) :
    oneLeafSum μ (node ℓ k sub) =
      exp (-(μ * ℓ)) * ∑ i, oneLeafSum μ (sub i) * ∏ j ∈ univ.erase i, noLeafSum μ (sub j) := by
  rw [oneLeafSum, sum_nodePattern, Fintype.sum_bool]
  simp only [treeWeight_node, ind_congr (oneAlive_node _), nodePatternEquiv_symm_stemEdge,
    nodePatternEquiv_symm_subEdge, Bool.false_eq_true, false_and, ind_neg not_false, zero_mul,
    Finset.sum_const_zero, add_zero, true_and, bitWeight, ite_true]
  have hQ : ∀ x : (i : Fin k) → (sub i).Edge → Bool,
      ind (∃ i, (∃! v, Alive (sub i) (x i) v) ∧ ∀ j, j ≠ i → ∀ v, ¬ Alive (sub j) (x j) v) =
        ∑ i, ind (∀ j, if j = i then (∃! v, Alive (sub j) (x j) v)
          else ∀ v, ¬ Alive (sub j) (x j) v) := by
    intro x
    rw [ind_exists_of_unique]
    · refine Fintype.sum_congr _ _ fun i => ind_congr ⟨fun ⟨h1, h2⟩ j => ?_, fun h => ?_⟩
      · by_cases hj : j = i
        · subst hj
          simpa using h1
        · simpa [hj] using h2 j hj
      · exact ⟨by simpa using h i, fun j hj => by simpa [hj] using h j⟩
    · rintro i j ⟨⟨v, hv, -⟩, -⟩ ⟨-, hj2⟩
      by_contra hne
      exact hj2 i hne v hv
  simp only [hQ, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  simp_rw [mul_left_comm _ (exp (-(μ * ℓ)))]
  rw [← Finset.mul_sum, sum_pi_ind_mul_prod (fun j y => treeWeight μ (sub j) y)
    (fun j y => if j = i then (∃! v, Alive (sub j) y v) else ∀ v, ¬ Alive (sub j) y v),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 2
  · simp [oneLeafSum]
  · refine Finset.prod_congr rfl fun j hj => ?_
    simp [noLeafSum, Finset.ne_of_mem_erase hj]

private lemma noLeafProb_eq_noLeafSum {μ : ℝ} (hμ : 0 < μ) {T : PlantedTree ℝ}
    (hT : ∀ e, 0 ≤ T.label e) : noLeafProb μ T = noLeafSum μ T := by
  have hset : {τ : T.Edge → ℝ | ∀ v, ¬ Retained T τ v} =
      {τ | (fun e => decide (T.label e < τ e)) ∈ {ω | ∀ v, ¬ Alive T ω v}} := by
    ext τ
    simp only [Set.mem_ofPred_eq, retained_iff_alive]
  rw [noLeafProb, lossTimes, hset, measureReal_survival hμ hT]
  rfl

private lemma lastOneOutProb_eq_oneLeafSum {μ : ℝ} (hμ : 0 < μ) {T : PlantedTree ℝ}
    (hT : ∀ e, 0 ≤ T.label e) : lastOneOutProb μ T = oneLeafSum μ T := by
  have hset : {τ : T.Edge → ℝ | ∃! v, Retained T τ v} =
      {τ | (fun e => decide (T.label e < τ e)) ∈ {ω | ∃! v, Alive T ω v}} := by
    ext τ
    simp only [Set.mem_ofPred_eq, retained_iff_alive]
  rw [lastOneOutProb, lossTimes, hset, measureReal_survival hμ hT]
  rfl

private lemma measurableSet_lastOneOut (T : PlantedTree ℝ) :
    MeasurableSet {τ : T.Edge → ℝ | ∃! v, Retained T τ v} := by
  have hS : Measurable fun (τ : T.Edge → ℝ) (e : T.Edge) => decide (T.label e < τ e) :=
    measurable_pi_iff.2 fun e => (measurable_decide_lt (T.label e)).comp (measurable_pi_apply e)
  have hset : {τ : T.Edge → ℝ | ∃! v, Retained T τ v} =
      (fun (τ : T.Edge → ℝ) (e : T.Edge) => decide (T.label e < τ e)) ⁻¹'
        {ω | ∃! v, Alive T ω v} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, retained_iff_alive]
  rw [hset]
  exact hS (Set.toFinite _).measurableSet

end Patterns

/-! ### The recursion -/

-- The edges of a node with nonnegative lengths: its stem and those of its subtrees.
lemma label_node_nonneg {ℓ : ℝ} {k : ℕ} {sub : Fin k → PlantedTree ℝ}
    (hT : ∀ e, 0 ≤ (node ℓ k sub).label e) : 0 ≤ ℓ ∧ ∀ i e, 0 ≤ (sub i).label e :=
  forall_edge_node.mp hT

-- The base case: a leaf edge of length `ℓ ≥ 0`.
lemma lastOneOutProb_leaf {μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : 0 ≤ ℓ) :
    lastOneOutProb μ (leaf ℓ) = exp (-(μ * ℓ)) := by
  rw [lastOneOutProb_eq_oneLeafSum (T := leaf ℓ) hμ fun _ => hℓ, oneLeafSum_leaf]

lemma noLeafProb_leaf {μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : 0 ≤ ℓ) :
    noLeafProb μ (leaf ℓ) = 1 - exp (-(μ * ℓ)) := by
  rw [noLeafProb_eq_noLeafSum (T := leaf ℓ) hμ fun _ => hℓ, noLeafSum_leaf]

-- The recursion at a node whose edges have nonnegative lengths, for any number of subtrees.
lemma noLeafProb_node {μ ℓ : ℝ} {k : ℕ} {sub : Fin k → PlantedTree ℝ} (hμ : 0 < μ)
    (hT : ∀ e, 0 ≤ (node ℓ k sub).label e) :
    noLeafProb μ (node ℓ k sub) =
      (1 - exp (-(μ * ℓ))) + exp (-(μ * ℓ)) * ∏ i, noLeafProb μ (sub i) := by
  rw [noLeafProb_eq_noLeafSum hμ hT, noLeafSum_node]
  congr 2
  exact Finset.prod_congr rfl fun i _ =>
    (noLeafProb_eq_noLeafSum hμ ((label_node_nonneg hT).2 i)).symm

lemma lastOneOutProb_node {μ ℓ : ℝ} {k : ℕ} {sub : Fin k → PlantedTree ℝ} (hμ : 0 < μ)
    (hT : ∀ e, 0 ≤ (node ℓ k sub).label e) :
    lastOneOutProb μ (node ℓ k sub) =
      exp (-(μ * ℓ)) *
        ∑ i, lastOneOutProb μ (sub i) * ∏ j ∈ univ.erase i, noLeafProb μ (sub j) := by
  have h := (label_node_nonneg hT).2
  rw [lastOneOutProb_eq_oneLeafSum hμ hT, oneLeafSum_node]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lastOneOutProb_eq_oneLeafSum hμ (h i)]
  congr 1
  exact Finset.prod_congr rfl fun j _ => (noLeafProb_eq_noLeafSum hμ (h j)).symm

-- The gene survives the stem of length `ℓ ≥ 0` with probability `e^{-μℓ}`.
lemma lossTimes_stem_survival {μ ℓ : ℝ} {k : ℕ} {sub : Fin k → PlantedTree ℝ} (hμ : 0 < μ)
    (hℓ : 0 ≤ ℓ) :
    (lossTimes μ (node ℓ k sub)).real {τ | ℓ < τ (stemEdge ℓ k sub)} = exp (-(μ * ℓ)) := by
  have := isProbabilityMeasure_expMeasure hμ
  have hmp : MeasurePreserving (Function.eval (stemEdge ℓ k sub)) (lossTimes μ (node ℓ k sub))
      (expMeasure μ) :=
    measurePreserving_eval (fun _ : (node ℓ k sub).Edge => expMeasure μ) _
  have hset : {τ : (node ℓ k sub).Edge → ℝ | ℓ < τ (stemEdge ℓ k sub)} =
      Function.eval (stemEdge ℓ k sub) ⁻¹' Set.Ioi ℓ := rfl
  rw [hset, hmp.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
    expMeasure_real_Ioi hμ hℓ]

/-! ### Binomial number of last-one-out genes -/

-- With `n` genes present at the top of the stem and lost independently, the number of genes
-- retained at exactly one leaf has the binomial law with parameters `n` and `φ_T`.
lemma lastOneOutCount_binomial {μ : ℝ} (hμ : 0 < μ) (T : PlantedTree ℝ) (n j : ℕ) :
    (Measure.pi fun _ : Fin n => lossTimes μ T).real
        {τ | {g | ∃! v, Retained T (τ g) v}.ncard = j} =
      n.choose j * lastOneOutProb μ T ^ j * (1 - lastOneOutProb μ T) ^ (n - j) := by
  have := isProbabilityMeasure_lossTimes hμ T
  set A := {τ : T.Edge → ℝ | ∃! v, Retained T τ v} with hAdef
  have hA : MeasurableSet A := measurableSet_lastOneOut T
  let E (g : Fin n) : Set (Fin n → T.Edge → ℝ) := Function.eval g ⁻¹' A
  have hE : ∀ g, MeasurableSet (E g) := fun g => measurable_pi_apply g hA
  have hi : iIndepSet E (Measure.pi fun _ => lossTimes μ T) := by
    apply (iIndepSet_iff_meas_biInter hE).2
    intro s
    apply (iIndepFun_pi (μ := fun _ : Fin n => lossTimes μ T) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)).meas_biInter
    exact fun _ _ => ⟨A, hA, rfl⟩
  have hp : ∀ g, (Measure.pi fun _ => lossTimes μ T).real (E g) = lastOneOutProb μ T :=
    fun g => (measurePreserving_eval (fun _ : Fin n => lossTimes μ T) g).measureReal_preimage
      hA.nullMeasurableSet
  exact hi.measureReal_ncard_eq hE hp j

/-! ### The dynamic program -/

-- Runs one computation for each index; the cost is the sum of their costs.
def runAll {k : ℕ} {β : Type*} (f : Fin k → TimeM ℕ β) : TimeM ℕ (Fin k → β) :=
  ⟨fun i => (f i).ret, ∑ i, (f i).time⟩

-- Merges the pairs `c i = (φ i, π i)` of the children, from the last to the first, into
-- `(∏ π, ∑ φ i ∏_{j ≠ i} π j)`, at a cost of `4` per child.
def mergeChildren : (k : ℕ) → (Fin k → ℝ × ℝ) → TimeM ℕ (ℝ × ℝ)
  | 0, _ => pure (1, 0)
  | k + 1, c => do
    let pf ← mergeChildren k (Fin.tail c)
    ✓[4] pure (pf.1 * (c 0).2, pf.2 * (c 0).2 + pf.1 * (c 0).1)

/-- **Dynamic program for the last-one-out model.** For the loss rate `μ`, the computation in
`TimeM ℕ` that runs from the leaves to the root of `T` and returns the tree of the shape of `T`
with a pair of reals on the stem of every subtree, computing `s = e^{-μℓ}` once for each edge of
length `ℓ`: a leaf edge gets `(s, 1 - s)`, at a cost of `4`; at `node ℓ k sub` it first runs on
each subtree `sub i`, at the sum of their costs, then merges the pairs `(f_i, p_i)` on their stems
into `(P, F)`, from `(1, 0)` by `(P, F) ↦ (P p_i, F p_i + P f_i)`, at a cost of `4` per subtree
(`mergeChildren`), and the node gets `(s F, (1 - s) + s P)`, at a cost of `7`. -/
noncomputable def lastOneOutDP (μ : ℝ) : PlantedTree ℝ → TimeM ℕ (PlantedTree (ℝ × ℝ))
  | leaf ℓ => do
    let s := exp (-(μ * ℓ))
    ✓[4] pure (leaf (s, 1 - s))
  | node ℓ k sub => do
    let outs ← runAll fun i => lastOneOutDP μ (sub i)
    let pf ← mergeChildren k fun i => (outs i).stemLabel
    let s := exp (-(μ * ℓ))
    ✓[7] pure (node (s * pf.2, (1 - s) + s * pf.1) k outs)

lemma time_mergeChildren (k : ℕ) (c : Fin k → ℝ × ℝ) : (mergeChildren k c).time = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mergeChildren, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih]
    push_cast
    ring

private lemma prod_erase_eq_prod_ite {k : ℕ} (f : Fin k → ℝ) (i : Fin k) :
    ∏ j ∈ univ.erase i, f j = ∏ j, if j = i then 1 else f j := by
  rw [← Finset.mul_prod_erase univ (fun j => if j = i then 1 else f j) (mem_univ i)]
  simp only [ite_true, one_mul]
  exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

lemma ret_mergeChildren (k : ℕ) (c : Fin k → ℝ × ℝ) :
    (mergeChildren k c).ret = (∏ i, (c i).2, ∑ i, (c i).1 * ∏ j ∈ univ.erase i, (c j).2) := by
  induction k with
  | zero => simp [mergeChildren]
  | succ k ih =>
    simp only [mergeChildren, TimeM.ret_bind, TimeM.ret_pure, ih]
    simp only [prod_erase_eq_prod_ite, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.tail]
    ext
    · simp only
      ring
    · simp only [Fin.succ_ne_zero, ite_false, ite_true, one_mul, Fin.succ_inj]
      rw [Finset.sum_mul, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [ite_eq_right (Fin.succ_ne_zero x).symm]
        ring

lemma ret_lastOneOutDP {μ : ℝ} (hμ : 0 < μ) (T : PlantedTree ℝ) (hT : ∀ e, 0 ≤ T.label e) :
    (lastOneOutDP μ T).ret = T.subtreeMap fun S => (lastOneOutProb μ S, noLeafProb μ S) := by
  induction T with
  | leaf ℓ =>
    simp only [lastOneOutDP, TimeM.ret_bind, TimeM.ret_pure, subtreeMap,
      lastOneOutProb_leaf (ℓ := ℓ) hμ (hT default), noLeafProb_leaf (ℓ := ℓ) hμ (hT default)]
  | node ℓ k sub ih =>
    have h := label_node_nonneg hT
    have ih' : ∀ i, (lastOneOutDP μ (sub i)).ret =
        (sub i).subtreeMap fun S => (lastOneOutProb μ S, noLeafProb μ S) :=
      fun i => ih i (h.2 i)
    simp only [lastOneOutDP, TimeM.ret_bind, TimeM.ret_pure, runAll, ret_mergeChildren, ih',
      stemLabel_subtreeMap, subtreeMap, lastOneOutProb_node hμ hT, noLeafProb_node hμ hT]

lemma time_lastOneOutDP (μ : ℝ) (T : PlantedTree ℝ) :
    (lastOneOutDP μ T).time + 4 ≤ 11 * Fintype.card T.Edge := by
  induction T with
  | leaf ℓ =>
    simp [lastOneOutDP]
  | node ℓ k sub ih =>
    simp only [lastOneOutDP, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, runAll,
      time_mergeChildren, card_edge_node]
    have hsum : ∑ i, ((lastOneOutDP μ (sub i)).time + 4) ≤ ∑ i, 11 * Fintype.card (sub i).Edge :=
      Finset.sum_le_sum fun i _ => ih i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum] at hsum
    simp only [smul_eq_mul] at hsum
    omega

/-! ### The star tree -/

private lemma label_star_nonneg {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∀ e, 0 ≤ (node 0 N fun _ => (leaf h : PlantedTree ℝ)).label e :=
  forall_edge_node.mpr ⟨le_rfl, fun _ _ => hh⟩

-- The star tree with `N` leaf edges of length `h ≥ 0` below a stem of length `0`.
lemma lastOneOutProb_star {μ h : ℝ} (hμ : 0 < μ) (hh : 0 ≤ h) (N : ℕ) :
    lastOneOutProb μ (node 0 N fun _ => leaf h) =
      N * exp (-(μ * h)) * (1 - exp (-(μ * h))) ^ (N - 1) := by
  rw [lastOneOutProb_node hμ (label_star_nonneg hh N)]
  simp only [lastOneOutProb_leaf hμ hh, noLeafProb_leaf hμ hh, mul_zero, neg_zero, exp_zero,
    one_mul, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.sum_const, nsmul_eq_mul]
  ring

-- The maximum of `N x (1 - x)^{N-1}` on `[0, 1]`, attained only at `x = 1/N`, by the weighted
-- AM-GM inequality for `N (1 - x) / (N - 1)` and `N x` with the weights `(N - 1)/N` and `1/N`.
private lemma star_bound {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    N * x * (1 - x) ^ (N - 1) ≤ (1 - 1 / N) ^ (N - 1) ∧
      (x ≠ 1 / N → N * x * (1 - x) ^ (N - 1) < (1 - 1 / N) ^ (N - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  simp only [Nat.add_sub_cancel]
  set n : ℝ := ((m + 1 : ℕ) : ℝ) with hn
  have hnm : n = m + 1 := by rw [hn]; push_cast; ring
  have hn0 : 0 < n := by rw [hnm]; linarith
  have h1x : 0 ≤ 1 - x := by linarith
  have hp₁ : 0 ≤ n * (1 - x) / m := by positivity
  have hp₂ : 0 ≤ n * x := by positivity
  have hw : m / n + 1 / n = 1 := by field_simp; linarith
  have hrhs : m / n * (n * (1 - x) / m) + 1 / n * (n * x) = 1 := by
    field_simp
    ring
  -- the `n`-th power of the geometric mean
  have hG : ((n * (1 - x) / m) ^ (m / n) * (n * x) ^ (1 / n)) ^ (m + 1) =
      n * x * (1 - x) ^ m * (n / m) ^ m := by
    rw [mul_pow, ← Real.rpow_mul_natCast hp₁, ← Real.rpow_mul_natCast hp₂]
    have e1 : m / n * ((m + 1 : ℕ) : ℝ) = (m : ℝ) := by rw [← hn]; field_simp
    have e2 : 1 / n * ((m + 1 : ℕ) : ℝ) = (1 : ℝ) := by rw [← hn]; field_simp
    rw [e1, e2, Real.rpow_natCast, Real.rpow_one, div_pow, div_pow, mul_pow]
    ring
  have h1n : 1 - 1 / n = m / n := by
    field_simp
    linarith
  have hpos : 0 < (n / m) ^ m := by positivity
  have hdiv : (m / n) ^ m = 1 / (n / m) ^ m := by rw [div_pow, div_pow, one_div_div]
  have hge : 0 ≤ (n * (1 - x) / m) ^ (m / n) * (n * x) ^ (1 / n) := by positivity
  rw [h1n, hdiv, le_div_iff₀ hpos, lt_div_iff₀ hpos, ← hG]
  refine ⟨pow_le_one₀ hge ?_, fun hx => pow_lt_one₀ hge ?_ (by omega)⟩
  · have := Real.geom_mean_le_arith_mean2_weighted (w₁ := m / n) (w₂ := 1 / n)
      (p₁ := n * (1 - x) / m) (p₂ := n * x) (by positivity) (by positivity) hp₁ hp₂ hw
    rwa [hrhs] at this
  · have hne : n * (1 - x) / m ≠ n * x := by
      intro heq
      apply hx
      rw [div_eq_iff hm0.ne'] at heq
      have h' : 1 - x = x * m := mul_left_cancel₀ hn0.ne' (by rw [heq]; ring)
      rw [eq_div_iff hn0.ne', hnm]
      linarith
    have h2 := (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos univ ![m / n, 1 / n]
      ![n * (1 - x) / m, n * x]
      (fun i _ => by fin_cases i; exacts [div_pos hm0 hn0, one_div_pos.mpr hn0])
      (by simpa [Fin.sum_univ_two] using hw)
      (fun i _ => by fin_cases i; exacts [hp₁, hp₂])).mpr
      ⟨0, mem_univ _, 1, mem_univ _, by simpa using hne⟩
    rw [Fin.prod_univ_two, Fin.sum_univ_two] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rwa [hrhs] at h2

private lemma tendsto_star_max :
    Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) ^ (N - 1)) atTop (𝓝 (exp (-1))) := by
  have h1 := Real.tendsto_one_add_div_pow_exp (-1)
  have h2 : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : (1 : ℝ) - 1 / N ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : 1 / (N : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Pi.div_apply]
  rw [pow_succ, neg_div, ← sub_eq_add_neg, mul_div_assoc, div_self hN1, mul_one]

private lemma integral_star_uniform {N : ℕ} (hN : 1 ≤ N) :
    ∫ y in (0 : ℝ)..1, (N : ℝ) * (1 - y) * y ^ (N - 1) = 1 / (N + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have : (fun y : ℝ => ((m + 1 : ℕ) : ℝ) * (1 - y) * y ^ m) =
      fun y => ((m + 1 : ℕ) : ℝ) * y ^ m - ((m + 1 : ℕ) : ℝ) * y ^ (m + 1) := by
    funext y
    ring
  rw [this, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · push_cast
    field_simp
    ring
  · exact (continuous_const.mul (continuous_pow m)).intervalIntegrable _ _
  · exact (continuous_const.mul (continuous_pow (m + 1))).intervalIntegrable _ _

private lemma hasDerivAt_star_antideriv (N : ℕ) {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    HasDerivAt (fun μ => (1 - exp (-(μ * h))) ^ N / h)
      (N * exp (-(μ * h)) * (1 - exp (-(μ * h))) ^ (N - 1)) μ := by
  have h1 : HasDerivAt (fun μ => 1 - exp (-(μ * h))) (h * exp (-(μ * h))) μ := by
    have := ((hasDerivAt_id μ).mul_const h).neg.exp
    simpa [mul_comm] using this.const_sub 1
  have h2 := (h1.pow N).div_const h
  convert h2 using 1
  field_simp

private lemma integral_star_interval (N : ℕ) {h a b : ℝ} (hh : 0 < h) :
    ∫ μ in a..b, (N * exp (-(μ * h)) * (1 - exp (-(μ * h))) ^ (N - 1)) =
      (1 - exp (-(b * h))) ^ N / h - (1 - exp (-(a * h))) ^ N / h := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun μ _ => hasDerivAt_star_antideriv N hh μ) ?_
  exact (by fun_prop : Continuous fun μ : ℝ =>
    (N * exp (-(μ * h)) * (1 - exp (-(μ * h))) ^ (N - 1))).intervalIntegrable _ _

private lemma tendsto_star_interval {h a b : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hab : a < b) :
    Tendsto (fun N : ℕ => (b - a)⁻¹ *
      ∫ μ in a..b, (N * exp (-(μ * h)) * (1 - exp (-(μ * h))) ^ (N - 1))) atTop (𝓝 0) := by
  simp only [integral_star_interval _ hh]
  have hq : ∀ c : ℝ, 0 ≤ c → 0 ≤ 1 - exp (-(c * h)) ∧ 1 - exp (-(c * h)) < 1 := by
    intro c hc
    refine ⟨?_, ?_⟩
    · have : exp (-(c * h)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
      linarith
    · have := exp_pos (-(c * h))
      linarith
  have hb := hq b (by linarith)
  have ha' := hq a ha
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb.1 hb.2).div_const h).sub
    ((tendsto_pow_atTop_nhds_zero_of_lt_one ha'.1 ha'.2).div_const h)
  simpa using this.const_mul (b - a)⁻¹

/-! ### The statement -/

/-- **Probability of a last-one-out gene distribution.** A gene present at the top of the stem of
a planted tree `T` with edge lengths is lost along each lineage after independent exponential
waiting times with rate `μ`, one per edge (`lossTimes μ T`); `lastOneOutProb μ T = φ_T` and
`noLeafProb μ T = π_T` are the probabilities that it is retained at exactly one leaf and at no
leaf. The recursion with its base and binary cases and the binomial count are Proposition 1 of
Bremer, Martin and Steel (2025) and the remark before it; the star-tree formula, its maximum, the
limit `e^{-1}` and the limit `0` of the average under the uniform prior are from their analysis of
the star tree. Then:

* **recursion:** for a loss rate `μ > 0` and a stem of length `ℓ > 0` whose lower end is the
  root of `k ≥ 2` subtrees `T_i = sub i`, each with its own stem edge and all with positive edge
  lengths, the gene survives the stem with probability `s = e^{-μℓ}`, and
  `π_T = (1 - s) + s ∏_i π_i` and `φ_T = s ∑_i φ_i ∏_{j ≠ i} π_j`;
* **binary node:** for `μ > 0`, `ℓ > 0` and two subtrees `T₁`, `T₂` with positive edge lengths,
  `φ_T = s (φ₁ π₂ + φ₂ π₁)`;
* **base case:** for `μ > 0`, a leaf edge of length `ℓ > 0` has `φ = e^{-μℓ}` and
  `π = 1 - e^{-μℓ}`;
* **dynamic programming:** for `μ > 0` and a tree `T` with positive edge lengths,
  `lastOneOutDP μ T` returns the tree of the shape of `T` that labels the stem of every subtree
  `S` with `(φ_S, π_S)` (`subtreeMap`), at a cost of at most `11` times the number of edges of `T`
  in the cost model of the module (`TimeM`);
* **binomial count:** for `μ > 0`, a tree `T` with positive edge lengths and `n` genes present at
  the top of the stem, lost independently (the product of `n` copies of `lossTimes μ T`), the
  number of genes retained at exactly one leaf is `j` with probability
  `C(n, j) φ_T^j (1 - φ_T)^{n - j}`, for every `j`: it has the law `Binomial(n, φ_T)`;
* **star tree:** for `μ > 0` and `N` leaf edges of length `h > 0` below a stem of length `0`, with
  `x = e^{-μh}`, `φ_T = N x (1 - x)^{N - 1}`;
* **maximum:** for `N ≥ 2` and `h > 0`, the loss rate `μ* = (log N)/h` is positive, has
  `e^{-μ* h} = 1/N` and `φ_T = (1 - 1/N)^{N - 1}` at `μ*`, `φ_T ≤ (1 - 1/N)^{N - 1}` for every
  `μ > 0`, and `μ*` is the only `μ > 0` with equality; and `(1 - 1/N)^{N - 1} → e^{-1}` as
  `N → ∞`;
* **averages:** on the star tree with `h > 0`, under a uniform prior on the loss probability
  `y = 1 - e^{-μh}` of a leaf edge in `[0, 1]`, that is at `μ = -log (1 - y) / h`, the average of
  `φ_T` is `1/(N + 1)` for every `N ≥ 1` and tends to `0` as `N → ∞`; and for `0 ≤ a < b` the
  average `(b - a)⁻¹ ∫_a^b φ_T dμ` over a loss rate uniform on `[a, b]` tends to `0` as
  `N → ∞`. -/
theorem lastOneOut_gene_distribution :
    (∀ {μ ℓ : ℝ} {k : ℕ} (sub : Fin k → PlantedTree ℝ), 0 < μ → 0 < ℓ → 2 ≤ k →
      (∀ i e, 0 < (sub i).label e) →
      (lossTimes μ (node ℓ k sub)).real {τ | ℓ < τ (stemEdge ℓ k sub)} = exp (-(μ * ℓ)) ∧
      noLeafProb μ (node ℓ k sub) =
        (1 - exp (-(μ * ℓ))) + exp (-(μ * ℓ)) * ∏ i, noLeafProb μ (sub i) ∧
      lastOneOutProb μ (node ℓ k sub) =
        exp (-(μ * ℓ)) *
          ∑ i, lastOneOutProb μ (sub i) * ∏ j ∈ univ.erase i, noLeafProb μ (sub j)) ∧
    (∀ {μ ℓ : ℝ} (T₁ T₂ : PlantedTree ℝ), 0 < μ → 0 < ℓ → (∀ e, 0 < T₁.label e) →
      (∀ e, 0 < T₂.label e) →
      lastOneOutProb μ (node ℓ 2 ![T₁, T₂]) =
        exp (-(μ * ℓ)) *
          (lastOneOutProb μ T₁ * noLeafProb μ T₂ + lastOneOutProb μ T₂ * noLeafProb μ T₁)) ∧
    (∀ {μ ℓ : ℝ}, 0 < μ → 0 < ℓ →
      lastOneOutProb μ (leaf ℓ) = exp (-(μ * ℓ)) ∧ noLeafProb μ (leaf ℓ) = 1 - exp (-(μ * ℓ))) ∧
    (∀ {μ : ℝ} (T : PlantedTree ℝ), 0 < μ → (∀ e, 0 < T.label e) →
      (lastOneOutDP μ T).ret = T.subtreeMap (fun S => (lastOneOutProb μ S, noLeafProb μ S)) ∧
      (lastOneOutDP μ T).time ≤ 11 * Fintype.card T.Edge) ∧
    (∀ {μ : ℝ} (T : PlantedTree ℝ) (n j : ℕ), 0 < μ → (∀ e, 0 < T.label e) →
      (Measure.pi fun _ : Fin n => lossTimes μ T).real
          {τ | {g | ∃! v, Retained T (τ g) v}.ncard = j} =
        n.choose j * lastOneOutProb μ T ^ j * (1 - lastOneOutProb μ T) ^ (n - j)) ∧
    (∀ {μ h : ℝ} (N : ℕ), 0 < μ → 0 < h →
      lastOneOutProb μ (node 0 N fun _ => leaf h) =
        N * exp (-(μ * h)) * (1 - exp (-(μ * h))) ^ (N - 1)) ∧
    (∀ {h : ℝ} {N : ℕ}, 0 < h → 2 ≤ N →
      0 < Real.log N / h ∧ exp (-(Real.log N / h * h)) = 1 / N ∧
      lastOneOutProb (Real.log N / h) (node 0 N fun _ => leaf h) = (1 - 1 / N) ^ (N - 1) ∧
      (∀ μ, 0 < μ → lastOneOutProb μ (node 0 N fun _ => leaf h) ≤ (1 - 1 / N) ^ (N - 1)) ∧
      ∀ μ, 0 < μ → lastOneOutProb μ (node 0 N fun _ => leaf h) = (1 - 1 / N) ^ (N - 1) →
        μ = Real.log N / h) ∧
    Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) ^ (N - 1)) atTop (𝓝 (exp (-1))) ∧
    (∀ {h : ℝ}, 0 < h →
      (∀ N : ℕ, 1 ≤ N →
        ∫ y in (0 : ℝ)..1, lastOneOutProb (-Real.log (1 - y) / h) (node 0 N fun _ => leaf h) =
          1 / (N + 1)) ∧
      Tendsto (fun N : ℕ =>
        ∫ y in (0 : ℝ)..1, lastOneOutProb (-Real.log (1 - y) / h) (node 0 N fun _ => leaf h))
        atTop (𝓝 0)) ∧
    (∀ {h a b : ℝ}, 0 < h → 0 ≤ a → a < b →
      Tendsto (fun N : ℕ =>
        (b - a)⁻¹ * ∫ μ in a..b, lastOneOutProb μ (node 0 N fun _ => leaf h)) atTop (𝓝 0)) := by
  -- the star tree's `φ_T` as a function of the uniform loss probability `y` of a leaf edge
  have hstar_y : ∀ {h : ℝ}, 0 < h → ∀ (N : ℕ) {y : ℝ}, 0 < y → y < 1 →
      lastOneOutProb (-Real.log (1 - y) / h) (node 0 N fun _ => leaf h) =
        N * (1 - y) * y ^ (N - 1) := by
    intro h hh N y hy0 hy1
    have hlog : Real.log (1 - y) < 0 := Real.log_neg (by linarith) (by linarith)
    have hμ : 0 < -Real.log (1 - y) / h := div_pos (by linarith) hh
    have hx : exp (-(-Real.log (1 - y) / h * h)) = 1 - y := by
      rw [div_mul_cancel₀ _ hh.ne', neg_neg, exp_log (by linarith)]
    rw [lastOneOutProb_star hμ hh.le, hx, sub_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, tendsto_star_max, ?_, ?_⟩
  · intro μ ℓ k sub hμ hℓ _ hsub
    have hT : ∀ e, 0 ≤ (node ℓ k sub).label e :=
      forall_edge_node.mpr ⟨hℓ.le, fun i e => (hsub i e).le⟩
    exact ⟨lossTimes_stem_survival hμ hℓ.le, noLeafProb_node hμ hT, lastOneOutProb_node hμ hT⟩
  · intro μ ℓ T₁ T₂ hμ hℓ h₁ h₂
    have hT : ∀ e, 0 ≤ (node ℓ 2 ![T₁, T₂]).label e := by
      refine forall_edge_node.mpr ⟨hℓ.le, fun i e => ?_⟩
      fin_cases i
      exacts [(h₁ e).le, (h₂ e).le]
    rw [lastOneOutProb_node hμ hT, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have e0 : (univ.erase (0 : Fin 2)) = {1} := by decide
    have e1 : (univ.erase (1 : Fin 2)) = {0} := by decide
    rw [e0, e1, Finset.prod_singleton, Finset.prod_singleton]
    simp
  · intro μ ℓ hμ hℓ
    exact ⟨lastOneOutProb_leaf hμ hℓ.le, noLeafProb_leaf hμ hℓ.le⟩
  · intro μ T hμ hT
    refine ⟨ret_lastOneOutDP hμ T fun e => (hT e).le, ?_⟩
    have := time_lastOneOutDP μ T
    omega
  · intro μ T n j hμ _
    exact lastOneOutCount_binomial hμ T n j
  · intro μ h N hμ hh
    exact lastOneOutProb_star hμ hh.le N
  · intro h N hh hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hN0 : (0 : ℝ) < N := by linarith
    have hlogpos : 0 < Real.log N := Real.log_pos hN1
    have hμ : 0 < Real.log N / h := div_pos hlogpos hh
    have hx : exp (-(Real.log N / h * h)) = 1 / N := by
      rw [div_mul_cancel₀ _ hh.ne', exp_neg, exp_log hN0, one_div]
    have hb : ∀ μ, 0 < μ → 0 ≤ exp (-(μ * h)) ∧ exp (-(μ * h)) ≤ 1 :=
      fun μ hμ' => ⟨(exp_pos _).le, exp_le_one_iff.mpr (by nlinarith)⟩
    refine ⟨hμ, hx, ?_, fun μ hμ' => ?_, fun μ hμ' heq => ?_⟩
    · rw [lastOneOutProb_star hμ hh.le, hx]
      field_simp
    · rw [lastOneOutProb_star hμ' hh.le]
      exact (star_bound hN (hb μ hμ').1 (hb μ hμ').2).1
    · by_contra hne
      have hxne : exp (-(μ * h)) ≠ 1 / N := by
        rw [← hx]
        intro hexp
        apply hne
        have := exp_injective hexp
        field_simp at this ⊢
        linarith
      rw [lastOneOutProb_star hμ' hh.le] at heq
      exact absurd heq ((star_bound hN (hb μ hμ').1 (hb μ hμ').2).2 hxne).ne
  · intro h hh
    have havg : ∀ N : ℕ, 1 ≤ N →
        ∫ y in (0 : ℝ)..1, lastOneOutProb (-Real.log (1 - y) / h) (node 0 N fun _ => leaf h) =
          1 / (N + 1) := by
      intro N hN
      rw [← integral_star_uniform hN]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ y : ℝ, y ≠ 1 := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne] with y hy hyI
      rw [Set.uIoc_of_le zero_le_one] at hyI
      exact hstar_y hh N hyI.1 (lt_of_le_of_ne hyI.2 hy)
    refine ⟨havg, ?_⟩
    have hlim : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (havg N hN).symm
  · intro h a b hh ha hab
    refine (tendsto_star_interval hh ha hab).congr fun N => ?_
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun μ hμI => ?_)
    rw [Set.uIoc_of_le hab.le] at hμI
    exact (lastOneOutProb_star (lt_of_le_of_lt ha hμI.1) hh.le N).symm

end Domains.Biology.Phylogenetics.LastOneOutGenes
