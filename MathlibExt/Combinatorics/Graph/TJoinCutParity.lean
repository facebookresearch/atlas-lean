/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.TJoinDominant

/-!
# Cut parity and existence of T-joins

Route one walk from each terminal to a representative of its connected component. The edge
multiset of a walk changes degree parity only at its two ends. An even number of walks end at
each representative precisely under the component condition.
-/

public section

namespace MathlibExt.Combinatorics.Optimization.TJoin

open SimpleGraph Finset
open ConstrainedForest (cutEdges)

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (M : EdgeIndexedMultigraph V E)

private noncomputable abbrev deg (J : Multiset E) (v : V) := (multisetGraph M J).degree v

private theorem deg_count (J : Multiset E) (v : V) :
    deg M J v = (J.filter (fun e ↦ v ∈ M.ends e)).card := by
  classical
  let p (e : E) : Prop := v ∈ M.ends e
  have H := (multisetGraph M J).filter_inc_card v
  rw [deg, ← H]
  have hfilter : (Finset.univ.filter (fun i : ↥J ↦ (multisetGraph M J).Inc v i)) =
      (Finset.univ.filter (fun i : ↥J ↦ p (i : E))) := Finset.filter_congr (fun _ _ ↦ Iff.rfl)
  rw [hfilter]
  have he : (Finset.univ : Finset ↥J).val.map (fun i : ↥J ↦ (i : E)) = J := by simp
  calc
    _ = (Multiset.filter p ((Finset.univ : Finset ↥J).val.map (fun i : ↥J ↦ (i : E)))).card := by
      rw [Multiset.filter_map, Multiset.card_map]
      rfl
    _ = _ := congrArg (fun j ↦ (j.filter p).card) he

private abbrev bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

-- Adding a walk toggles the parity at its endpoints (twice at the same vertex for a loop).
private theorem route {a b : V} (w : M.underlying.Walk a b) (J : Multiset E) :
    ∃ K : Multiset E, ∀ v, deg M K v % 2 = (deg M J v + bit (v = a) + bit (v = b)) % 2 := by
  classical
  induction w with
  | nil => refine ⟨J, fun v ↦ ?_⟩; unfold bit; split_ifs <;> omega
  | @cons x y z h p ih =>
    obtain ⟨e, he⟩ := M.underlying_adj.mp h
    obtain ⟨K, hK⟩ := ih
    refine ⟨e ::ₘ K, fun v ↦ ?_⟩
    have hd : deg M (e ::ₘ K) v = deg M K v + bit (v = x) + bit (v = y) := by
      rw [deg_count, deg_count]
      by_cases hx : v = x <;> by_cases hy : v = y
      · exact (h.ne (hx.symm.trans hy)).elim
      all_goals simp [bit, he, Sym2.mem_iff, hx, hy, h.ne, h.ne.symm]
    rw [hd]
    have := hK v
    dsimp only [bit] at *
    split_ifs at * <;> omega

-- The parity contributed by the destinations is the number of terminals routed to that vertex.
private theorem route_all (r : V → V) (hr : ∀ v, M.underlying.Reachable v (r v)) (T : Finset V) :
    ∃ J : Multiset E, ∀ v, deg M J v % 2 =
      (bit (v ∈ T) + (T.filter (fun u ↦ r u = v)).card) % 2 := by
  classical
  induction T using Finset.induction_on with
  | empty => refine ⟨0, fun v ↦ ?_⟩; simp [deg_count, bit]
  | @insert a T ha ih =>
    obtain ⟨J, hJ⟩ := ih
    obtain ⟨K, hK⟩ := route M (hr a).some J
    refine ⟨K, fun v ↦ ?_⟩
    have h₀ : Nat.ModEq 2 (deg M J v) _ := hJ v
    have hn : a ∉ T.filter fun u ↦ r u = v := fun h ↦ ha (Finset.mem_filter.mp h).1
    have hmem : bit (v ∈ insert a T) = bit (v ∈ T) + bit (v = a) := by
      by_cases he : v = a
      · subst v; simp [bit, ha]
      · simp [bit, he]
    have hcount : ((insert a T).filter (fun u ↦ r u = v)).card =
        (T.filter (fun u ↦ r u = v)).card + bit (v = r a) := by
      rw [Finset.filter_insert]
      by_cases he : r a = v
      · rw [ite_eq_left he, Finset.card_insert_of_notMem hn, bit, ite_eq_left he.symm]
      · rw [ite_eq_right he, bit, ite_eq_right (Ne.symm he), Nat.add_zero]
    rw [hK, hmem, hcount]
    calc
      _ = _ := (h₀.add_right (bit (v = a))).add_right (bit (v = r a))
      _ = _ := by ac_rfl

variable [Fintype V]

open Classical in
private theorem join_of_even_components (T : Finset V)
    (h : ∀ C : M.underlying.ConnectedComponent, Even (T ∩ C.supp.toFinset).card) :
    ∃ J, IsTJoin M T J := by
  classical
  let comp := M.underlying.connectedComponentMk
  let r (x : V) := (comp x).out
  have hout (C : M.underlying.ConnectedComponent) : comp C.out = C := Quot.out_eq C
  have hr (v : V) : M.underlying.Reachable v (r v) := ConnectedComponent.exact (hout _).symm
  obtain ⟨J, hJ⟩ := route_all M r hr T
  refine ⟨J, ?_⟩
  change oddDegreeVertices _ = T
  ext v
  simp only [oddDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  have he : Even (T.filter fun u ↦ r u = v).card := by
    by_cases hv : r v = v
    · have eqn : (T.filter fun u ↦ r u = v) = T ∩ (comp v).supp.toFinset := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_inter, Set.mem_toFinset,
          ConnectedComponent.mem_supp_iff]
        exact and_congr_right' ⟨fun e ↦ (hout (comp u)).symm.trans (congrArg comp e),
          fun e ↦ (congrArg Quot.out e).trans hv⟩
      rw [eqn]; exact h _
    · have eqn : (T.filter fun u ↦ r u = v) = ∅ := Finset.filter_eq_empty_iff.mpr
        fun u _ e ↦ hv (by rw [← e]; exact congrArg Quot.out (hout (comp u)))
      simp [eqn]
  have hh := hJ v
  change Odd (deg M J v) ↔ _
  rw [Nat.odd_iff, hh]
  rw [Nat.even_iff] at he
  by_cases hv : v ∈ T <;> simp [bit, hv, Nat.add_mod, he]

open Classical in
/-- **Parity and existence of terminal joins.** For a finite undirected loopless multigraph and
terminal set $T$, every multiset $T$-join meets the cut of each $T$-odd vertex set in a positive
odd number of edge occurrences. A $T$-join exists if and only if each connected component
contains an even number of terminals.

Sources:
- A. Frank, A. Sebő and É. Tardos, *Covering directed and odd cuts*,
  [p. 100](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/mpstudy84covering.pdf#page=2),
  for cut parity of edge-set joins in connected graphs with $|T|$ even. Here the graph need not
  be connected, and crossings count edge occurrences with multiplicity.
- N. Kita, *Parity Factors I: General Kotzig-Lovász Decomposition for Grafts*,
  [§2, Fact 2.1, pp. 3–4](https://arxiv.org/pdf/1712.01920v1#page=3), for the existence criterion
  for edge sets. -/
theorem tJoin_cut_parity_and_existence [Finite E] (T : Finset V) :
    (∀ J : Multiset E, IsTJoin M T J → ∀ S, IsTOdd T S →
      let n := (J.filter fun e ↦ M.ends e ∈ cutEdges M.underlying S).card
      Odd n ∧ 1 ≤ n) ∧
    ((∃ J, IsTJoin M T J) ↔
      ∀ C : M.underlying.ConnectedComponent, Even (T ∩ C.supp.toFinset).card) := by
  let _ := Fintype.ofFinite E
  have parity {J : Multiset E} (hJ : IsTJoin M T J) :=
    (tJoin_mem_dominant M T (hJ ▸ even_card_oddDegreeVertices (multisetGraph M J)) J hJ).1
  refine ⟨fun J hJ S hS ↦ ⟨parity hJ S hS, (parity hJ S hS).pos⟩,
    ⟨?_, join_of_even_components M T⟩⟩
  rintro ⟨J, hJ⟩ C
  by_contra h
  have ho := Nat.not_even_iff_odd.mp h
  rw [Finset.inter_comm] at ho
  have hc := parity hJ C.supp.toFinset ho
  have noedge (e : E) : M.ends e ∉ cutEdges M.underlying C.supp.toFinset := by
    intro hcut
    obtain ⟨_, x, hx, y, hy, he⟩ := Finset.mem_filter.mp hcut
    exact hy (Set.mem_toFinset.mpr (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hx)
      (M.underlying_adj.mpr ⟨e, he⟩)))
  simp [Multiset.filter_eq_nil.mpr (fun e _ ↦ noedge e)] at hc

end MathlibExt.Combinatorics.Optimization.TJoin
