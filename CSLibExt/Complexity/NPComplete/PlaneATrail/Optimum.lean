/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlaneATrail.Circuits
public import MathlibExt.Combinatorics.FourRegularMap.SpanningTree
import Mathlib.Tactic.Linarith
import Mathlib.Data.NNRat.BigOperators

/-!
# The cheapest A-trail through a minimum spanning tree

For a valid connected plane instance and a face two-colouring of its map, the state cost of `S`
is the cost of the "out" transitions at every vertex plus the weight `costIn v - costOut v` of every
vertex of `S`. A-trails correspond to single-curve states, which are the spanning trees of the
Tait graph, so an A-trail of cost at most a bound exists exactly when the Kruskal spanning tree,
taken in increasing order of weight, has state cost at most that bound
(`exists_aTrail_le_iff`).

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), proof of Theorem 3
(Section 5).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

namespace PlaneTurningCostInstance

open MetaMathlibExt.FourRegularMap MetaMathlibExt.SetoidSpanningTree Equiv Equiv.Perm SimpleGraph
  SimpleGraph.EdgeIndexedMultigraph

variable {i : PlaneTurningCostInstance}

namespace Valid

variable (hi : i.Valid) (K : hi.toMap.Colouring)

/- The cost of the transitions that pair each white dart with the next dart. -/
def costIn (v : Fin i.1.1) : ℚ := ∑ s ∈ hi.pairsS K Finset.univ v, (i.1.costs v s : ℚ)

/- The cost of the transitions that pair each white dart with the previous dart. -/
def costOut (v : Fin i.1.1) : ℚ := ∑ s ∈ hi.pairsS K ∅ v, (i.1.costs v s : ℚ)

/-- **Weight of a vertex.** For a face two-colouring, the cost at $v$ of the transition pairs of the
states containing $v$ minus the cost at $v$ of those of the states not containing $v$.

Source: introduced here. -/
def weight (v : Fin i.1.1) : ℚ := hi.costIn K v - hi.costOut K v

theorem stateCost_eq (S : Finset (Fin i.1.1)) :
    (hi.stateCost K S : ℚ) = ∑ v, hi.costOut K v + ∑ v ∈ S, hi.weight K v := by
  unfold stateCost
  simp only [NNRat.cast_sum]
  have h : ∀ v, ∑ s ∈ hi.pairsS K S v, (i.1.costs v s : ℚ) =
      hi.costOut K v + if v ∈ S then hi.weight K v else 0 := by
    intro v
    unfold weight costIn costOut pairsS
    by_cases hv : v ∈ S
    · simp only [hv, ite_true, Finset.mem_univ, Finset.notMem_empty, ite_false]
      ring
    · simp only [hv, ite_false, Finset.mem_univ, ite_true, Finset.notMem_empty, add_zero]
  rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 2
  ext v
  simp

/- **Vertices ordered by weight.** The vertices of the instance, ordered by weight, ties broken
by index. -/
def Keyed (_hi : i.Valid) (_K : _hi.toMap.Colouring) : Type := Fin i.1.1

instance : Fintype (Keyed hi K) := inferInstanceAs (Fintype (Fin i.1.1))

instance : DecidableEq (Keyed hi K) := inferInstanceAs (DecidableEq (Fin i.1.1))

/- The key of a vertex: its weight, then its index. -/
def key (v : Keyed hi K) : ℚ ×ₗ ℕ := toLex (hi.weight K v, Fin.val (n := i.1.1) v)

theorem key_injective : Function.Injective (key hi K) := by
  intro u v h
  have := congrArg (fun x => (ofLex x).2) h
  exact Fin.ext (n := i.1.1) this

instance : LinearOrder (Keyed hi K) := LinearOrder.lift' (key hi K) (key_injective hi K)

theorem lt_iff_key (u v : Keyed hi K) : u < v ↔ key hi K u < key hi K v := Iff.rfl

theorem weight_mono : Monotone fun v : Keyed hi K => hi.weight K v := by
  intro u v huv
  rcases huv.lt_or_eq with h | rfl
  · rw [lt_iff_key] at h
    unfold key at h
    rcases (Prod.Lex.toLex_lt_toLex).1 h with h' | ⟨h', -⟩
    · exact h'.le
    · exact h'.le
  · exact le_rfl

/-- **Kruskal tree.** For a face two-colouring, the Kruskal set of all vertices, ordered by weight
with ties broken by index, for the corners as base partition and, as the edge of each vertex
$v$, the black dart $d$ among $(v, 0)$ and $(v, 1)$ and the opposite dart $\mathrm{rot}^2(d)$.

Source: derived here, following the reduction of minimum-cost A-trails to minimum spanning
trees of the Tait graph in the proof of Theorem 3 (Section 5) of J. A. Ellis-Monaghan,
A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits
with turning costs*, arXiv:1309.4662 (2013). -/
noncomputable def kruskalTree : Finset (Fin i.1.1) :=
  kruskalSet (ι := Keyed hi K) hi.toMap.corners K.blackLow (fun v => rot (rot (K.blackLow v)))
    Finset.univ

/- A vertex as an element of the weight order. -/
def toKeyed (v : Fin i.1.1) : Keyed hi K := v

/- The vertices lighter than `v`. -/
noncomputable def lighter (v : Fin i.1.1) : Finset (Fin i.1.1) :=
  let L : Finset (Keyed hi K) := Finset.univ.filter fun x : Keyed hi K => x < toKeyed hi K v
  L

theorem mem_lighter (u v : Fin i.1.1) : u ∈ hi.lighter K v ↔ toKeyed hi K u < toKeyed hi K v := by
  change toKeyed hi K u ∈ ((Finset.univ : Finset (Keyed hi K)).filter
    fun x : Keyed hi K => x < toKeyed hi K v) ↔ _
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/- Membership in the Kruskal tree. -/
theorem mem_kruskalTree (v : Fin i.1.1) : v ∈ hi.kruskalTree K ↔
    ¬ Map.gen hi.toMap.ψ (K.TB (hi.lighter K v)) (K.blackLow v) (rot (rot (K.blackLow v))) := by
  have := SetoidSpanningTree.mem_kruskalSet (ι := Keyed hi K) (r₀ := hi.toMap.corners)
    (a := K.blackLow) (b := fun v => rot (rot (K.blackLow v))) (E := Finset.univ)
    (e := toKeyed hi K v)
  unfold kruskalTree
  refine this.trans ⟨fun h => ?_, fun h => ⟨Finset.mem_univ _, ?_⟩⟩
  · exact (not_congr (K.R_iff_gen (hi.lighter K v) _ _)).1 h.2
  · exact (not_congr (K.R_iff_gen (hi.lighter K v) _ _)).2 h

/-- **An A-trail within a bound exists exactly when the Kruskal tree is within it.** For a valid
plane instance with at least one edge, a connected underlying graph, $n + F = m + 2$ for its $n$
vertices, $F$ faces and $m$ edges, and a face two-colouring, there is an A-trail of turning cost
at most $c$ if and only if the sum of the out-costs of all vertices plus the weights of the
vertices of the Kruskal tree is at most $c$.

Source: derived here, following the reduction of minimum-cost A-trails to minimum spanning
trees of the Tait graph in the proof of Theorem 3 (Section 5) of J. A. Ellis-Monaghan,
A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits
with turning costs*, arXiv:1309.4662 (2013). -/
theorem exists_aTrail_le_iff (hconn : (i.1.multigraph hi.edgesValid).underlying.Connected)
    (heuler : i.1.1 + i.numFaces = i.1.2.1.length + 2) (hm : 0 < i.1.2.1.length) (c : ℚ≥0) :
    (∃ (u : Fin i.1.1) (p : (i.1.multigraph hi.edgesValid).IndexedWalk u u),
      hi.IsATrail p ∧ p.turningCost i.1.costs ≤ c) ↔
      ∑ v, hi.costOut K v + ∑ v ∈ hi.kruskalTree K, hi.weight K v ≤ (c : ℚ) := by
  have hC := hi.connected hconn
  have hP := hi.isPlane heuler
  have hT : IsSpanningTree (ι := Keyed hi K) hi.toMap.corners K.blackLow
      (fun v => rot (rot (K.blackLow v))) Finset.univ (hi.kruskalTree K) :=
    isSpanningTree_kruskalSet _
  constructor
  · rintro ⟨u, p, hp, hc⟩
    have h2 := hi.cycleQuotientCount_ρ_stateOf K hp hm
    rw [K.cycleQuotientCount_ρ_eq_two_iff_isSpanningTree hC hP] at h2
    have hle := sum_kruskalSet_le (ι := Keyed hi K) (fun v => hi.weight K v)
      (weight_mono hi K) Finset.univ h2
    have hcost := hi.turningCost_eq_stateCost K hp
    have hq : (hi.stateCost K (hi.stateOf K p) : ℚ) ≤ c := by
      rw [← hcost]; exact_mod_cast hc
    rw [hi.stateCost_eq] at hq
    have hle' : ∑ v ∈ hi.kruskalTree K, hi.weight K v ≤ ∑ v ∈ hi.stateOf K p, hi.weight K v := hle
    linarith
  · intro h
    have h2 : cycleQuotientCount (K.ρ (hi.kruskalTree K)) = 2 :=
      (K.cycleQuotientCount_ρ_eq_two_iff_isSpanningTree hC hP _).2 hT
    obtain ⟨u, p, hp, hcost⟩ := hi.exists_aTrail_of_state K _ h2 hm
    refine ⟨u, p, hp, ?_⟩
    have : (p.turningCost i.1.costs : ℚ) ≤ c := by
      rw [hcost, hi.stateCost_eq]; exact h
    exact_mod_cast this

/-! ### Yes-instances -/

omit K in
/- Every vertex of a valid instance has degree four. -/
theorem degree_eq (v : Fin i.1.1) : (i.1.multigraph hi.edgesValid).degree v = 4 := by
  have : {e | (i.1.multigraph hi.edgesValid).Inc v e} =
      Set.range fun j : ZMod 4 => hi.dEdge (v, j) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · exact hi.exists_dart_of_inc
    · rintro ⟨j, rfl⟩; exact hi.inc_dEdge (v, j)
  unfold EdgeIndexedMultigraph.degree
  rw [this, Set.ncard_range_of_injective (fun j j' h => hi.dEdge_inj h), Nat.card_eq_fintype_card,
    ZMod.card]

omit K in
theorem isEulerianGraph (hconn : (i.1.multigraph hi.edgesValid).underlying.Connected) :
    (i.1.multigraph hi.edgesValid).IsEulerianGraph :=
  ⟨hconn, fun v => by rw [hi.degree_eq]; exact ⟨2, rfl⟩⟩

/-- **Yes-instances through the Kruskal tree.** For a valid plane instance with a face
two-colouring, the instance is a yes-instance exactly when it is well formed, it is a connected
plane rotation system, and the sum of the out-costs of all vertices plus the weights of the
vertices of the Kruskal tree is at most the cost bound.

Source: derived here, following the reduction of minimum-cost A-trails to minimum spanning
trees of the Tait graph in the proof of Theorem 3 (Section 5) of J. A. Ellis-Monaghan,
A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity of Eulerian circuits
with turning costs*, arXiv:1309.4662 (2013). -/
theorem isYes_iff : i.IsYes ↔ i.1.WellFormed ∧ i.IsConnectedPlane ∧
    ∑ v, hi.costOut K v + ∑ v ∈ hi.kruskalTree K, hi.weight K v ≤ (i.1.bound : ℚ) := by
  constructor
  · rintro ⟨hw, -, hcp, -, u, p, hpE, hadj, hc⟩
    refine ⟨hw, hcp, ?_⟩
    obtain ⟨-, hm, ⟨h', hconn⟩, heuler⟩ := hcp
    exact (hi.exists_aTrail_le_iff K hconn heuler hm _).1 ⟨u, p, ⟨hpE, hadj⟩, hc⟩
  · rintro ⟨hw, hcp, hc⟩
    obtain ⟨-, hm, ⟨h', hconn⟩, heuler⟩ := hcp
    obtain ⟨u, p, ⟨hpE, hadj⟩, hc'⟩ := (hi.exists_aTrail_le_iff K hconn heuler hm _).2 hc
    exact ⟨hw, hi.isEulerianGraph hconn, ⟨hi.rotSys, hm, ⟨h', hconn⟩, heuler⟩, hi.four, u, p, hpE,
      hadj, hc'⟩

end Valid

end PlaneTurningCostInstance

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
