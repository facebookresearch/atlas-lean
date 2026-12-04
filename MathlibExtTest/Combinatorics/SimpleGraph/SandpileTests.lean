/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.SimpleGraph.Sandpile

/-! Tests of the sandpile API on a multigraph with parallel edges and on an edgeless graph. -/

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph SimpleGraph.EdgeIndexedMultigraph.Sandpile Finset

set_option maxHeartbeats 200000

namespace SandpileTests

private def endpoints (e : Fin 4) : Sym2 (Option Bool) :=
  if e < 2 then s(none, some false)
  else if e = 2 then s(none, some true)
  else s(some false, some true)

private def graph : EdgeIndexedMultigraph (Option Bool) (Fin 4) where
  ends := endpoints
  loopless := by decide

private abbrev Vertex := NonSink (none : Option Bool)

private def left : Vertex := ⟨some false, by decide⟩
private def right : Vertex := ⟨some true, by decide⟩

private def stableMax : Vertex → ℤ := fun v => if v = left then 2 else 1
private def recurrentOnly : Vertex → ℤ := fun v => if v = left then 1 else 0

private theorem parallel_edges : graph.edgeMultiplicity (some false) none = 2 := by
  rw [edgeMultiplicity_comm, edgeMultiplicity_eq_card]
  decide

private theorem no_loop : graph.edgeMultiplicity (some false) (some false) = 0 :=
  edgeMultiplicity_self graph _

private theorem internal_degree : graph.degreeWithin none {left, right} left = 1 := by
  rw [degreeWithin_eq_sum]
  decide

private theorem outside_degree : graph.degreeOutside none {left, right} {left} left = 3 := by
  rw [degreeOutside_eq]
  decide

private theorem disjoint_vertices : Disjoint ({left} : Finset Vertex) {right} := by
  simp [show left ≠ right by decide]

private theorem degree_into_empty : graph.degreeWithin none ∅ left = 0 :=
  degreeWithin_empty graph none left

private theorem degree_monotone : graph.degreeWithin none {right} left ≤
    graph.degreeWithin none {left, right} left :=
  degreeWithin_mono graph none (by decide) left

private theorem degree_disjoint_union :
    graph.degreeWithin none ({left} ∪ {right}) left =
      graph.degreeWithin none {left} left + graph.degreeWithin none {right} left :=
  degreeWithin_union graph none disjoint_vertices left

private theorem degree_into_subset_and_remainder :
    graph.degreeWithin none {left, right} left =
      graph.degreeWithin none {right} left + graph.degreeWithin none {left} left := by
  have h := degreeWithin_split graph none
    (A := ({left, right} : Finset Vertex)) (S := {right}) (by decide) left
  have hrest : ({left, right} : Finset Vertex) \ {right} = {left} := by decide
  simpa only [hrest] using h

private theorem degree_inside_and_outside :
    graph.degree left.1 = graph.degreeWithin none {right} left + graph.degreeOutside none univ {right} left :=
  degree_eq_degreeWithin_add_degreeOutside graph none {right} left

private theorem degree_of_partition : graph.degree left.1 = 3 := by
  rw [degree_eq_sink_add_degrees_of_partition graph none (by decide) disjoint_vertices left]
  decide

private theorem degree_complement_at_left :
    graph.degreeComplement none recurrentOnly left = 2 := by
  rw [degreeComplement_apply, degree_eq_sink_add_degreeWithin graph none left]
  decide

private theorem empty_is_not_forbidden : ¬IsForbidden graph none recurrentOnly ∅ := by
  rw [isForbidden_iff]
  simp

private theorem subtraction_except_left :
    subSinkEdgesExcept graph none recurrentOnly left left = 1 ∧
      subSinkEdgesExcept graph none recurrentOnly left right = -1 := by
  rw [subSinkEdgesExcept_same, subSinkEdgesExcept_ne graph none _ (by decide)]
  decide

private theorem singleton_forbidden_after_subtraction :
    IsForbidden graph none (subSinkEdgesExcept graph none recurrentOnly left) {right} := by
  rw [isForbidden_iff]
  decide

private theorem positive_strong : IsStronglyRecurrent graph none stableMax := by
  simp only [isStronglyRecurrent_iff, isRecurrent_iff, isStable_iff, isMaximalVertex_iff,
    degree_eq_sink_add_degreeWithin graph none]
  decide

private theorem positive_prime : graph.IsPrimeParking none (fun _ => 1) := by
  rw [isPrimeParking_iff]
  refine ⟨(isParking_iff graph none _).mpr ?_, ?_⟩
  · unfold IsParkingOn
    decide
  · rintro ⟨A, B, hpart, _, hB⟩
    obtain ⟨u, hu⟩ := hpart.1
    obtain ⟨v, hv⟩ := hpart.2.1
    have hne : v ≠ u := fun h => Finset.disjoint_left.mp hpart.2.2.1 hu (h ▸ hv)
    have hedge := (show ∀ u v : Vertex, u ≠ v → graph.edgeMultiplicity u.1 v.1 = 1 by decide)
      v u hne
    have hdeg : 1 ≤ graph.degreeWithin none A v := by
      rw [degreeWithin_eq_sum, ← hedge]
      exact Finset.single_le_sum (f := fun w : Vertex => graph.edgeMultiplicity v.1 w.1)
        (fun _ _ => Nat.zero_le _) hu
    have hpos := ((isParkingOn_iff graph none _ _).mp hB).1 v hv
    change 0 < 1 - (graph.degreeWithin none A v : ℤ) at hpos
    omega

private theorem positive_image : graph.IsPrimeParking none (fun _ => 1) := by
  have h := (bijOn_stronglyRecurrent_primeParking graph none).1 positive_strong
  have himage : graph.degreeComplement none stableMax = fun _ => 1 := by
    funext v
    exact (show ∀ w : Vertex, graph.degreeComplement none stableMax w = 1 by decide) v
  change graph.IsPrimeParking none (graph.degreeComplement none stableMax) at h
  rwa [himage] at h

private theorem positive_preimage :
    ∃ c : Vertex → ℤ, IsStronglyRecurrent graph none c ∧
      graph.degreeComplement none c = fun _ => 1 :=
  (bijOn_stronglyRecurrent_primeParking graph none).2.2 positive_prime

private theorem recurrent : IsRecurrent graph none recurrentOnly := by
  simp only [isRecurrent_iff, isStable_iff, degree_eq_sink_add_degreeWithin graph none]
  decide

private theorem not_strong : ¬ IsStronglyRecurrent graph none recurrentOnly := by
  intro h
  have hmax : IsMaximalVertex graph none recurrentOnly left := by
    rw [isMaximalVertex_iff, degree_eq_sink_add_degreeWithin graph none]
    decide
  have hrec := ((isStronglyRecurrent_iff graph none _).mp h).2 left hmax
  have hnonneg := hrec.nonneg right
  rw [subtraction_except_left.2] at hnonneg
  exact (by decide : ¬(0 : ℤ) ≤ -1) hnonneg

private theorem parking_not_prime :
    graph.IsParking none (graph.degreeComplement none recurrentOnly) ∧
      ¬graph.IsPrimeParking none (graph.degreeComplement none recurrentOnly) :=
  ⟨(bijOn_recurrent_parking graph none).1 recurrent,
    fun h => not_strong ((isStronglyRecurrent_iff_isPrimeParking_degreeComplement graph none _).mpr h)⟩

private theorem parking_bounds :
    ∀ v, graph.degreeComplement none recurrentOnly v ≤ graph.degree v.1 :=
  parking_not_prime.1.le_degree

private theorem parking_on_singleton : graph.IsParkingOn none {left} (fun _ => 2) := by
  rw [isParkingOn_iff]
  decide

private theorem connected : graph.underlying.Connected := by
  have leftEdge : graph.underlying.Adj none (some false) :=
    (edgeMultiplicity_pos_iff_adj graph _ _).mp (by decide)
  have rightEdge : graph.underlying.Adj none (some true) :=
    (edgeMultiplicity_pos_iff_adj graph _ _).mp (by decide)
  have reach (v : Option Bool) : graph.underlying.Reachable none v := by
    cases v with
    | none => exact .refl _
    | some b =>
      cases b
      · exact leftEdge.reachable
      · exact rightEdge.reachable
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

private theorem constant_ones : graph.IsParking none (fun _ => 1) :=
  isParking_one graph none connected

private def edgeless : EdgeIndexedMultigraph (Option Bool) (Fin 0) where
  ends := Fin.elim0
  loopless := fun e => Fin.elim0 e

private theorem edgeless_disconnected : ¬ edgeless.underlying.Connected := by
  intro h
  have hw := h.preconnected none (some true)
  rw [reachable_iff_reflTransGen] at hw
  cases hw with
  | tail _ he =>
    obtain ⟨e, _⟩ := edgeless.underlying_adj.mp he
    exact Fin.elim0 e

private theorem not_parking_one_edgeless : ¬ edgeless.IsParking none (fun _ => 1) := by
  intro hp
  rw [isParking_iff, isParkingOn_iff] at hp
  obtain ⟨v, hv, hbound⟩ := hp.2 {right} (Finset.singleton_nonempty _) (Finset.subset_univ _)
  rw [Finset.mem_singleton] at hv
  subst v
  exact (by decide : ¬ (1 : ℤ) ≤ (edgeless.degreeOutside none univ {right} right : ℤ)) hbound

private theorem complement_involutive :
    graph.degreeComplement none (graph.degreeComplement none recurrentOnly) = recurrentOnly :=
  degreeComplement_degreeComplement graph none recurrentOnly

example : ¬ IsStronglyRecurrent graph none recurrentOnly := not_strong

end SandpileTests
