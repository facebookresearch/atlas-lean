/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Wakeley's cyclical pedigree as a random directed multigraph

Each vertex has two labelled outgoing slots. Their targets are sampled independently and
uniformly once; every later step uses the same graph. Loops and parallel edges are allowed.

## References

* J. Blath, S. Kadow and M. Ortgiese, *The largest strongly connected component in the cyclical
  pedigree model of Wakeley et al.*, Theor. Popul. Biol. 98 (2014), 28–37, arXiv:1405.7276,
  Section 2 of the preprint.
-/

@[expose] public section

open MeasureTheory Matrix

namespace Domains.Biology.PopulationGenetics.CyclicalPedigree

/-- A labelled directed pedigree: each pair `(v, i)` chooses the target of outgoing slot `i`
of vertex `v`. In particular, the two slots may have the same target. -/
abbrev Pedigree (n : ℕ) := Fin n × Fin 2 → Fin n

variable {n : ℕ}

namespace Pedigree

variable (p : Pedigree n)

/-- The number of edges from `v` to `w`, counting parallel edges separately. -/
def multiplicity (v w : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin 2 => p (v, i) = w)).card

/-- The in-degree of `w`, counting the labelled outgoing slots that target `w`. -/
def inDegree (w : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n × Fin 2 => p i = w)).card

/-- The directed graph obtained by forgetting edge labels and multiplicities. -/
def digraph : Digraph (Fin n) where
  Adj v w := ∃ i : Fin 2, p (v, i) = w

/-- The outgoing slot labels distinguish parallel edges in this quiver. -/
abbrev quiver : Quiver (Fin n) where
  Hom v w := {i : Fin 2 // p (v, i) = w}

private theorem reachable_of_path {v w : Fin n} (q : @Quiver.Path _ p.quiver v w) :
    Relation.ReflTransGen p.digraph.Adj v w := by
  induction q with
  | nil => exact .refl
  | cons _ e ih => exact ih.tail ⟨e.val, e.property⟩

/-- There is a directed walk from `v` to `w` using at most `k` edges. Removing cycles gives a
path of no greater length. -/
def reachesWithin (v w : Fin n) (k : ℕ) : Prop :=
  ∃ q : @Quiver.Path _ p.quiver v w, @Quiver.Path.length _ p.quiver _ _ q ≤ k

/-- The strongly connected component of `v`: the vertices mutually reachable with `v`. -/
def component (v : Fin n) : Set (Fin n) :=
  {w | Relation.ReflTransGen p.digraph.Adj v w ∧ Relation.ReflTransGen p.digraph.Adj w v}

/-- The nonempty maximal classes of mutual reachability are the strongly connected components. -/
def IsComponent (S : Set (Fin n)) : Prop :=
  ∃ v, S = p.component v

/-- Every edge with source in `S` also has target in `S`. -/
def IsClosed (S : Set (Fin n)) : Prop :=
  ∀ ⦃v w⦄, v ∈ S → p.digraph.Adj v w → w ∈ S

/-- The vertices reachable from `v` by walks staying outside `S`, including `v` if it is
outside `S`. -/
def reachableOutside (S : Set (Fin n)) (v : Fin n) : Set (Fin n) :=
  {w | v ∉ S ∧ w ∉ S ∧
    Relation.ReflTransGen (fun i j => i ∉ S ∧ j ∉ S ∧ p.digraph.Adj i j) v w}

/-- The ancestral random walk's transition matrix. The next vertex is chosen by picking one
of the two slots with probability `1/2` each, even when both slots lead to the same vertex. -/
noncomputable def transition : Matrix (Fin n) (Fin n) ℝ :=
  fun v w => (p.multiplicity v w : ℝ) / 2

/-- A nonnegative vector of mass one that is invariant under the transition matrix. -/
def IsStationary (π : Fin n → ℝ) : Prop :=
  (∀ v, 0 ≤ π v) ∧ (∑ v, π v) = 1 ∧ π ᵥ* p.transition = π

/-- The number of outgoing edges of each vertex, counted with multiplicity, is two. -/
theorem sum_multiplicity (v : Fin n) : ∑ w, p.multiplicity v w = 2 := by
  simp only [multiplicity, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Choosing either outgoing slot with probability `1/2` gives a stochastic matrix. -/
theorem transition_mem_rowStochastic : p.transition ∈ rowStochastic ℝ (Fin n) := by
  refine mem_rowStochastic_iff_sum.mpr ⟨fun _ _ => by unfold transition; positivity, fun v => ?_⟩
  simp only [transition, ← Finset.sum_div, ← Nat.cast_sum, sum_multiplicity, Nat.cast_ofNat]
  norm_num

/-- The transition probability is positive exactly when the underlying digraph has an edge. -/
theorem transition_pos_iff {v w : Fin n} : 0 < p.transition v w ↔ p.digraph.Adj v w := by
  rw [transition, div_pos_iff_of_pos_right (by norm_num), Nat.cast_pos, multiplicity,
    Finset.card_pos]
  simp [digraph, Finset.Nonempty]

/-- A directed walk of bounded length implies ordinary directed reachability. -/
theorem reachesWithin_reachable {v w : Fin n} {k : ℕ} (h : p.reachesWithin v w k) :
    Relation.ReflTransGen p.digraph.Adj v w :=
  let ⟨q, _⟩ := h
  p.reachable_of_path q

/-- A vertex belongs to its own strongly connected component. -/
@[simp] theorem mem_component_self (v : Fin n) : v ∈ p.component v := ⟨.refl, .refl⟩

/-- Vertices in the same strongly connected component have the same component. -/
theorem component_eq_of_mem {v w : Fin n} (h : w ∈ p.component v) :
    p.component w = p.component v := by
  ext u
  exact ⟨fun hu => ⟨h.1.trans hu.1, hu.2.trans h.2⟩,
    fun hu => ⟨h.2.trans hu.1, hu.2.trans h.1⟩⟩

/-- A walk starting in a closed vertex set stays in that set. -/
theorem IsClosed.mem_of_reachable {p : Pedigree n} {S : Set (Fin n)} (hS : p.IsClosed S)
    {v w : Fin n}
    (hv : v ∈ S) (h : Relation.ReflTransGen p.digraph.Adj v w) : w ∈ S := by
  induction h with
  | refl => exact hv
  | tail _ hedge ih => exact hS ih hedge

/-- For a closed set, the vertices reachable without entering it are exactly the reachable
vertices outside it. -/
theorem mem_reachableOutside_iff {S : Set (Fin n)} (hS : p.IsClosed S) {v w : Fin n} :
    w ∈ p.reachableOutside S v ↔ w ∉ S ∧ Relation.ReflTransGen p.digraph.Adj v w := by
  constructor
  · intro h
    refine ⟨h.2.1, ?_⟩
    have hi : (fun i j => i ∉ S ∧ j ∉ S ∧ p.digraph.Adj i j) ≤ p.digraph.Adj :=
      fun _ _ h' => h'.2.2
    exact Relation.ReflTransGen.mono hi _ _ h.2.2
  rintro ⟨hw, h⟩
  have hv : v ∉ S := fun hv => hw (hS.mem_of_reachable hv h)
  refine ⟨hv, hw, ?_⟩
  induction h with
  | refl => exact .refl
  | tail _ hedge ih =>
    have hu : _ ∉ S := fun hu => hw (hS hu hedge)
    exact (ih hu).tail ⟨hu, hw, hedge⟩

/-- Any other strongly connected component lies in the outside reachable set from each of
its vertices. In particular, a uniform size bound on outside reachable sets also bounds the
second-largest component. -/
theorem component_subset_reachableOutside {S : Set (Fin n)} (hS : p.IsClosed S)
    {v : Fin n} (hv : v ∉ S) : p.component v ⊆ p.reachableOutside S v := by
  intro w hw
  exact (p.mem_reachableOutside_iff hS).mpr ⟨fun h => hv (hS.mem_of_reachable h hw.2), hw.1⟩

/-- A bound on all outside reachable sets also bounds every other strongly connected component. -/
theorem other_component_card_le {S T : Set (Fin n)} (hcomp : p.IsComponent S)
    (hS : p.IsClosed S) (hT : p.IsComponent T) (hne : T ≠ S) {b : ℕ}
    (hbound : ∀ v ∉ S, (p.reachableOutside S v).ncard ≤ b) : T.ncard ≤ b := by
  obtain ⟨v, rfl⟩ := hT
  obtain ⟨w, rfl⟩ := hcomp
  have hv : v ∉ p.component w := fun h => hne (p.component_eq_of_mem h)
  exact (Set.ncard_le_ncard (p.component_subset_reachableOutside hS hv)).trans (hbound v hv)

end Pedigree

/-- Wakeley's sampling law for a positive population size: the product of the uniform laws on
`Fin n` over all `2n` labelled slots. -/
noncomputable def law (n : ℕ) [NeZero n] : Measure (Pedigree n) :=
  Measure.pi (fun _ : Fin n × Fin 2 => (PMF.uniformFintype (Fin n)).toMeasure)

instance (n : ℕ) [NeZero n] : IsProbabilityMeasure (law n) :=
  inferInstanceAs <| IsProbabilityMeasure (Measure.pi _)

end Domains.Biology.PopulationGenetics.CyclicalPedigree
