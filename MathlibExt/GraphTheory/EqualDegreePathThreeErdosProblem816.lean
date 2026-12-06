/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-edge paths with endpoints of equal degree

Split according to whether the maximum degree `d` is unique or repeated. At a unique
maximum, any neighbour of degree above `2n + 2 - d` has two common neighbours with the
maximum vertex. Its degree cannot repeat within that neighbourhood. Summing the possible
excesses over the cutoff bounds the total degree below twice the edge threshold.

For a pair of maximum-degree vertices, their exclusive neighbourhoods are the only blocks
in which edges can occur among their other neighbours. Bound the contributions from the
remaining vertices by `d` per vertex. Adjacent twins require a separate pigeonhole argument.
Both estimates use the strict edge threshold, not a classification of the equality case.

## References

* K. Chen and J. Ma, *A problem of Erdős and Hajnal on paths with equal-degree endpoints*,
  J. Combin. Theory Ser. B 179 (2026), 1–18, https://doi.org/10.1016/j.jctb.2026.01.006;
  Theorem 2, Lemma 4 and the partition in (19) (numbering as in arXiv:2503.19569v1),
  https://arxiv.org/abs/2503.19569.
* Z. Liu and Q. Zeng, *A complement of the Erdős-Hajnal problem on paths with equal-degree
  endpoints*, arXiv:2505.00523v2 (an unrefereed preprint), §2,
  https://arxiv.org/abs/2505.00523v2.
-/

namespace MathlibExt.GraphTheory.EqualDegreePathThreeErdosProblem816Wanted

open Finset SimpleGraph

open Classical in
/-- `G` has two distinct vertices of equal degree joined by a path of length `3`. -/
@[expose] public def HasEqualDegreePathThree {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ u v : V, u ≠ v ∧ G.degree u = G.degree v ∧ ∃ p : G.Walk u v, p.IsPath ∧ p.length = 3

open Classical in
private theorem path_of_four {V : Type*} [Fintype V] {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d) (had : a ≠ d) (he : G.degree a = G.degree d) :
    HasEqualDegreePathThree G := by
  classical
  refine ⟨a, d, had, he, .cons hab (.cons hbc (.cons hcd .nil)), ?_, rfl⟩
  simp [Walk.isPath_def, hab.ne, hbc.ne, hcd.ne, hac, hbd, had]

open Classical in
private theorem distinct_degree_near {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ¬ HasEqualDegreePathThree G) {v u w : V} (hvu : G.Adj v u) (hvw : G.Adj v w)
    (hne : u ≠ w) (hm : 1 < ((G.neighborFinset u) ∩ (G.neighborFinset v)).card) :
    G.degree u ≠ G.degree w := by
  classical
  intro he
  have hs : ¬ G.neighborFinset u ∩ G.neighborFinset v ⊆ {w} := by
    intro hs
    have := Finset.card_le_card hs
    simp at this
    omega
  obtain ⟨z, hz, hzw⟩ := Finset.not_subset.mp hs
  obtain ⟨huz, hvz⟩ := Finset.mem_inter.mp hz
  simp only [mem_neighborFinset] at huz hvz
  exact h (path_of_four huz hvz.symm hvw hvu.ne.symm (by simpa using hzw) hne he)

-- A collection of distinct positive excesses above a baseline spends at most
-- the sum of the first `r` positive integers, if none of them exceeds `r`.
private theorem twice_excess_le {V : Type*} (s : Finset V) (f : V → ℕ) (r : ℕ)
    (hi : Set.InjOn f s) (hb : ∀ v ∈ s, f v ≤ r) :
    2 * (∑ v ∈ s, f v) ≤ r * (r + 1) := by
  classical
  have hh : s.image f ⊆ range (r + 1) := by
    rintro i hi'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi'
    exact mem_range.mpr (Nat.lt_succ_of_le (hb v hv))
  have hh' := Finset.sum_le_sum_of_subset (f := id) hh
  rw [sum_image (fun a ha b hb hab => hi ha hb hab)] at hh'
  simp only [id_eq] at hh'
  have htri := sum_range_id_mul_two (r + 1)
  simpa [Nat.mul_comm] using (Nat.mul_le_mul_right 2 hh').trans_eq htri

-- Sum of a bounded family of labels: all repetitions occur at or below `m`.
private theorem capped_sum {V : Type*} (s : Finset V) (f : V → ℕ) {m r : ℕ}
    (hb : ∀ v ∈ s, f v ≤ m + r)
    (hi : ∀ v ∈ s, ∀ w ∈ s, m < f v → f v = f w → v = w) :
    2 * (∑ v ∈ s, f v) ≤ 2 * s.card * m + r * (r + 1) := by
  classical
  let t := s.filter (fun v => m < f v)
  have h := twice_excess_le t (fun v => f v - m) r (by
    intro v hv w hw he
    obtain ⟨hv', hx⟩ := mem_filter.mp hv
    obtain ⟨hw', hy⟩ := mem_filter.mp hw
    exact hi v hv' w hw' hx (by dsimp at he; omega)) (by
    intro v hv
    have := hb v (mem_filter.mp hv).1
    omega)
  have hsplit : (∑ v ∈ s, f v) ≤ s.card * m + ∑ v ∈ t, (f v - m) := by
    have heq : (∑ _v ∈ s, m) = s.card * m := by simp
    rw [← heq, show t = s.filter (fun v => m < f v) from rfl, sum_filter, ← sum_add_distrib]
    exact sum_le_sum fun v _ => by split_ifs <;> omega
  rw [Nat.mul_assoc]
  omega

open Classical in
private theorem unique_peak_sum {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (ho : Fintype.card V = 2 * n + 1) (hno : ¬ HasEqualDegreePathThree G)
    (v : V) (hu : ∀ w, w ≠ v → G.degree w < G.degree v)
    (hg : n + 2 ≤ G.degree v) : (∑ w, G.degree w) < 2 * (n ^ 2 + n + 1) := by
  classical
  let N := G.neighborFinset v
  let d := G.degree v
  let b := 2*n+2-d
  let r := d-1-b
  have hd : d ≤ 2*n := by have := G.degree_lt_card_verts v; omega
  have hbr : b + r + 1 = d := by dsimp [b,r]; omega
  have hc : N.card = d := G.card_neighborFinset_eq_degree v
  have ha (w) (hw : w ∈ N) : G.Adj v w := by simpa [N] using hw
  have huN (w) (hw : w ∈ N) : w ≠ v := (ha w hw).ne.symm
  have hinj (w) (hw : w ∈ N) (z) (hz : z ∈ N) (hhi : b < G.degree w)
      (he : G.degree w = G.degree z) : w = z := by
    by_contra hne
    apply distinct_degree_near hno (ha w hw) (ha z hz) hne ?_ he
    have hi := card_union_add_card_inter (G.neighborFinset w) N
    have hj := card_le_univ (G.neighborFinset w ∪ N)
    rw [G.card_neighborFinset_eq_degree, hc] at hi
    change 1 < (G.neighborFinset w ∩ N).card
    dsimp [b] at hhi
    omega
  have hN := capped_sum N (fun w => G.degree w) (m := b) (r := r)
    (fun w hw => by have := hu w (huN w hw); change G.degree w < d at this; omega) hinj
  let F := (univ.erase v) \ N
  have hsub : N ⊆ univ.erase v := fun w hw => mem_erase.mpr ⟨huN w hw, mem_univ _⟩
  have hF : F.card + d = 2*n := by
    have eq := Finset.card_sdiff_add_card_eq_card hsub
    simpa [F, hc, ho, Finset.card_erase_of_mem (mem_univ v)] using eq
  have hFsum : ∑ w ∈ F, G.degree w ≤ F.card * (d-1) := by
    calc
      _ ≤ ∑ _w ∈ F, (d-1) := sum_le_sum fun w hw => by
        have hw' := hu w (mem_erase.mp (mem_sdiff.mp hw).1).1
        change G.degree w < d at hw'
        omega
      _ = _ := by simp
  have hs := sum_sdiff hsub (f := fun w => G.degree w)
  have ht := sum_erase_add univ (fun w => G.degree w) (mem_univ v)
  change (∑ w ∈ F, G.degree w) + _ = _ at hs
  change _ + d = _ at ht
  have hb : b + d = 2*n+2 := by dsimp [b]; omega
  have hdm : d - 1 + 1 = d := by omega
  rw [hc] at hN
  nlinarith [congrArg (fun j => j * (d-1)) hF, congrArg (fun j => j * r) hbr,
    congrArg (fun j => j * d) hb, congrArg (fun j => j * b) hbr,
    congrArg (fun j => j * n) hb, congrArg (fun j => j * (d-1)) hdm]

open Classical in
private noncomputable def incidences {V : Type*} (G : SimpleGraph V) (s t : Finset V) : ℕ :=
  ∑ v ∈ s, ∑ w ∈ t, if G.Adj v w then 1 else 0

private theorem incidences_symm {V : Type*} (G : SimpleGraph V) (s t : Finset V) :
    incidences G s t = incidences G t s := by
  classical
  unfold incidences
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => if_congr (G.adj_comm _ _) rfl rfl

private theorem incidences_union {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {s t : Finset V} (h : Disjoint s t) (a : Finset V) :
    incidences G (s ∪ t) a = incidences G s a + incidences G t a := by
  classical
  exact sum_union h

open Classical in
private theorem incidences_degrees {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Finset V) :
    incidences G s univ = ∑ v ∈ s, G.degree v := by
  classical
  unfold incidences
  apply sum_congr rfl
  intro v _
  have hh : univ.filter (G.Adj v) = G.neighborFinset v := by ext w; simp
  simp only [sum_boole, Nat.cast_id, hh, G.card_neighborFinset_eq_degree]

open Classical in
private theorem split_degree_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Finset V) :
    (∑ w, G.degree w) ≤ incidences G (univ \ F) (univ \ F) + 2 * ∑ w ∈ F, G.degree w := by
  classical
  let H := univ \ F
  have h : Disjoint H F := sdiff_disjoint
  have hU : H ∪ F = univ := sdiff_union_of_subset (subset_univ F)
  have row (s : Finset V) : incidences G univ s = incidences G H s + incidences G F s := by
    conv_lhs => rw [← hU]
    exact incidences_union G h s
  have col (s : Finset V) : incidences G s univ = incidences G s H + incidences G s F := by
    simpa only [incidences_symm G s univ, incidences_symm G s H, incidences_symm G s F] using row s
  rw [← incidences_degrees, ← incidences_degrees, row, col H, incidences_symm G H F, col F]
  change _ ≤ incidences G H H + _
  omega

open Classical in
private theorem two_blocks {V : Type*} (G : SimpleGraph V) (S A B : Finset V)
    (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (he : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B)) :
    incidences G S S ≤ A.card * (A.card - 1) + B.card * (B.card - 1) := by
  classical
  have row (v) (hv : v ∈ S) : (S.filter (G.Adj v)).card ≤
      (if v ∈ A then A.card - 1 else 0) + (if v ∈ B then B.card - 1 else 0) := by
    by_cases hA : v ∈ A
    · have hn := disjoint_left.mp hd hA
      have sub : S.filter (G.Adj v) ⊆ A.erase v := by
        intro w hw
        obtain ⟨hw, hadj⟩ := mem_filter.mp hw
        exact mem_erase.mpr ⟨hadj.ne.symm, ((he v hv w hw hadj).resolve_right (fun h => hn h.1)).2⟩
      simpa [hA, hn, card_erase_of_mem hA] using card_le_card sub
    by_cases hB : v ∈ B
    · have sub : S.filter (G.Adj v) ⊆ B.erase v := by
        intro w hw
        obtain ⟨hw, hadj⟩ := mem_filter.mp hw
        exact mem_erase.mpr ⟨hadj.ne.symm, ((he v hv w hw hadj).resolve_left (fun h => hA h.1)).2⟩
      simpa [hA,hB,card_erase_of_mem hB] using card_le_card sub
    have hz : S.filter (G.Adj v) = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => by
      obtain ⟨hw, hw'⟩ := mem_filter.mp hw
      exact (he v hv w hw hw').elim (fun h => hA h.1) (fun h => hB h.1)
    simp [hz]
  have hh := sum_le_sum row
  have hsum (T : Finset V) (ht : T ⊆ S) (k : ℕ) :
      (∑ v ∈ S, if v ∈ T then k else 0) = T.card * k := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter, inter_eq_right.mpr ht]
  simpa only [incidences, sum_boole, Nat.cast_id, sum_add_distrib, hsum A ha, hsum B hb] using hh

open Classical in
private theorem repeated_pair_edges {V : Type*} [Fintype V] (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (heq : G.degree u = G.degree v) (hno : ¬ HasEqualDegreePathThree G) :
    let U := (G.neighborFinset u).erase v
    let W := (G.neighborFinset v).erase u
    let S := U ∪ W
    incidences G S S ≤ (U \ W).card * ((U \ W).card - 1) +
      (W \ U).card * ((W \ U).card - 1) := by
  classical
  intro U W S
  have noCross (a) (ha : a ∈ U) (b) (hb : b ∈ W) : ¬ G.Adj a b := by
    intro hab
    obtain ⟨hav, hau⟩ := mem_erase.mp ha
    obtain ⟨hbu, hbv⟩ := mem_erase.mp hb
    exact hno (path_of_four ((G.mem_neighborFinset u a).mp hau) hab
      ((G.mem_neighborFinset v b).mp hbv).symm hbu.symm hav hne heq)
  apply two_blocks G S _ _ (sdiff_subset.trans subset_union_left)
    (sdiff_subset.trans subset_union_right) disjoint_sdiff_sdiff
  intro a ha b hb hab
  have hp := mem_union.mp ha
  have hq := mem_union.mp hb
  simp only [mem_sdiff]
  by_cases h : a ∈ U
  · have hbw : b ∉ W := fun hbw => noCross a h b hbw hab
    have hbu := hq.resolve_right hbw
    exact Or.inl ⟨⟨h, fun haw => noCross b hbu a haw hab.symm⟩, hbu, hbw⟩
  · have haw := hp.resolve_left h
    have hbu : b ∉ U := fun hbu => noCross b hbu a haw hab.symm
    exact Or.inr ⟨⟨haw, h⟩, hq.resolve_left hbu, hbu⟩

open Classical in
private theorem remove_pair_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (hne : u ≠ v) (S F : Finset V) (hpart : S ∪ {u,v} = univ \ F)
    (hu : u ∉ S) (hv : v ∉ S) :
    (∑ w, G.degree w) ≤ incidences G S S + 2 * (G.degree u + G.degree v) +
      2 * ∑ w ∈ F, G.degree w := by
  classical
  let p : Finset V := {u,v}
  have hd : Disjoint S p := by simp [p, hu,hv]
  have bound (T : Finset V) : incidences G p T ≤ G.degree u + G.degree v := by
    have le : incidences G p T ≤ incidences G p univ :=
      sum_le_sum fun z _ => Finset.sum_le_sum_of_subset (subset_univ T)
    simpa [incidences_degrees, p, hne] using le
  have hcol : incidences G S (S ∪ p) = incidences G S S + incidences G p S := by
    rw [incidences_symm G S, incidences_union G hd]
  have h := split_degree_sum G F
  rw [← hpart, incidences_union G hd, hcol] at h
  have h₁ := bound S
  have h₂ := bound (S ∪ {u,v})
  omega

open Classical in
private theorem adjacent_twins {V : Type*} [Fintype V] (G : SimpleGraph V) {u v : V}
    (ha : G.Adj u v) (he : G.degree u = G.degree v) (hmax : ∀ w, G.degree w ≤ G.degree u)
    (hdeg : 3 ≤ G.degree u) (ht : (G.neighborFinset u).erase v = (G.neighborFinset v).erase u) :
    HasEqualDegreePathThree G := by
  classical
  by_contra hn
  let S := (G.neighborFinset u).erase v
  have hcard : S.card + 1 = G.degree u := by
    rw [← G.card_neighborFinset_eq_degree u]
    exact card_erase_add_one ((G.mem_neighborFinset u v).mpr ha)
  have adj (w) (hw : w ∈ S) : G.Adj u w ∧ G.Adj v w := by
    have hw' : w ∈ (G.neighborFinset v).erase u := ht ▸ hw
    exact ⟨(G.mem_neighborFinset u w).mp (mem_erase.mp hw).2,
      (G.mem_neighborFinset v w).mp (mem_erase.mp hw').2⟩
  have hmap (w) (hw : w ∈ S) : G.degree w ∈ Ico 2 (G.degree u) := by
    obtain ⟨hu, hv⟩ := adj w hw
    have hlow : {u,v} ⊆ G.neighborFinset w := by simp [insert_subset_iff, hu.symm, hv.symm]
    have hl := card_le_card hlow
    rw [card_pair ha.ne, G.card_neighborFinset_eq_degree] at hl
    refine mem_Ico.mpr ⟨hl, lt_of_le_of_ne (hmax w) ?_⟩
    intro heq
    have hs : ¬ S ⊆ {w} := by
      intro hs
      have := card_le_card hs
      simp at this
      omega
    obtain ⟨z,hz,hzw⟩ := not_subset.mp hs
    obtain ⟨huz,hvz⟩ := adj z hz
    exact hn (path_of_four hv.symm hvz huz.symm (by simpa [ne_comm] using hzw)
      ha.ne.symm hu.ne.symm heq)
  have hi : Set.InjOn (fun w => G.degree w) S := by
    intro w hw z hz eq
    by_contra hne
    exact hn (path_of_four (adj w hw).1.symm ha (adj z hz).2 (adj w hw).2.ne.symm
      (adj z hz).1.ne hne eq)
  have hle := card_le_card_of_injOn (fun w => G.degree w) hmap hi
  rw [Nat.card_Ico] at hle
  omega

open Classical in
private theorem repeated_peak {V : Type*} [Fintype V] (G : SimpleGraph V) {u v : V} {n : ℕ}
    (hn : 2 ≤ n) (ho : Fintype.card V = 2 * n + 1) (hne : u ≠ v) (he : G.degree u = G.degree v)
    (hmax : ∀ w, G.degree w ≤ G.degree u) (hd : n < G.degree u)
    (hsum : 2 * (n ^ 2 + n + 1) ≤ ∑ w, G.degree w) : HasEqualDegreePathThree G := by
  classical
  by_contra hno
  let d := G.degree u
  let U := (G.neighborFinset u).erase v
  let W := (G.neighborFinset v).erase u
  let S := U ∪ W
  let F := univ \ (S ∪ {u,v})
  have hU : u ∉ S := by simp [S,U,W]
  have hV : v ∉ S := by simp [S,U,W]
  have hF : S ∪ {u,v} = univ \ F := by simp [F]
  have hc : F.card + S.card + 2 = 2*n+1 := by
    have hh := card_sdiff_add_card_eq_card (subset_univ (S ∪ {u,v}))
    have hh' : Disjoint S {u,v} := by simp [hU,hV]
    simp only [card_union_of_disjoint hh', card_pair hne, card_univ, ho] at hh
    change F.card + (S.card + 2) = _ at hh
    omega
  have hx := repeated_pair_edges G hne he hno
  let x := (U \ W).card
  have hp : (W \ U).card + U.card = S.card := by
    rw [← card_union_of_disjoint (sdiff_disjoint : Disjoint (W \ U) U), sdiff_union_self_eq_union,
      union_comm]
  have hq : x + W.card = S.card := by
    dsimp only [x,S]
    rw [← card_union_of_disjoint (sdiff_disjoint : Disjoint (U \ W) W), sdiff_union_self_eq_union]
  have cap : ∑ w ∈ F, G.degree w ≤ F.card * d := by
    simpa [d] using (sum_le_sum (s := F) (fun w _ => hmax w))
  have eqU : U.card = W.card := by
    by_cases ha : G.Adj u v <;> simp [U,W,ha,G.adj_comm v u,he]
  have heX : (W \ U).card = x := by omega
  change incidences G S S ≤ x*(x-1) + (W \ U).card*((W \ U).card-1) at hx
  rw [heX] at hx
  have hrem := remove_pair_bound G hne S F hF hU hV
  rw [← he] at hrem
  change _ ≤ incidences G S S + 2*(d+d) + _ at hrem
  have hb : n^2+n+1 ≤ x*(x-1) + 2*d + F.card*d := by omega
  have hxle : x ≤ d := le_trans (card_le_card sdiff_subset) <|
    (card_le_card (erase_subset _ _)).trans_eq (G.card_neighborFinset_eq_degree u)
  have hsquare : 2*n*d + d ≤ n^2+n+d^2 := by
    have h := Nat.sub_add_cancel (show n ≤ d by exact hd.le)
    have h₁ : 1 ≤ d-n := by omega
    nlinarith [Nat.mul_le_mul_left (d-n) h₁, congrArg (fun j => j*j) h,
      congrArg (fun j => n*j) h]
  by_cases ha : G.Adj u v
  · have hu' : U.card + 1 = d := card_erase_add_one ((G.mem_neighborFinset u v).mpr ha)
    have hxpos : 0 < x := by
      by_contra! hx0
      have huW : U ⊆ W := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : x = 0))
      exact hno (adjacent_twins G ha he hmax (by omega) (eq_of_subset_of_card_le huW eqU.ge))
    have hxm : x-1+1 = x := by omega
    have hsize : F.card + x + d = 2*n := by omega
    have he' := Nat.mul_le_mul_left (x-1) hxle
    nlinarith [congrArg (fun j => j*d) hsize, congrArg (fun j => j*d) hxm]
  · have hu' : U.card = d := by simp [U,d,ha]
    have hsize : F.card + x + d + 1 = 2*n := by omega
    have he' := Nat.mul_le_mul_left x (show x-1 ≤ d by omega)
    nlinarith [congrArg (fun j => j*d) hsize]

/-- Erdős Problem 816 in the range proved by Chen and Ma (J. Combin. Theory Ser. B 179 (2026),
1–18): for every `n ≥ 600`, every simple graph on `2n + 1` vertices with at least `n² + n + 1`
edges has two distinct vertices of equal degree joined by a simple path of length exactly three. -/
@[expose] public def equalDegreePathThree : Prop :=
  ∀ n : ℕ, 600 ≤ n → ∀ G : SimpleGraph (Fin (2 * n + 1)), n ^ 2 + n + 1 ≤ G.edgeSet.ncard →
    HasEqualDegreePathThree G

/-- **Erdős Problem 816 for every `n ≥ 2`**: every simple graph on `2n + 1` vertices with at least
`n² + n + 1` edges has two distinct vertices of equal degree joined by a simple path of length
exactly three. This is the edge threshold of Liu and Zeng's Theorem 1.3, as their abstract states
it for all `n ≥ 2`. The source is an unrefereed preprint. -/
public theorem hasEqualDegreePathThree_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin (2 * n + 1))) (hE : n ^ 2 + n + 1 ≤ G.edgeSet.ncard) :
    HasEqualDegreePathThree G := by
  classical
  have ho : Fintype.card (Fin (2 * n + 1)) = 2 * n + 1 := Fintype.card_fin _
  have hsum : 2 * (n ^ 2 + n + 1) ≤ ∑ w, G.degree w := by
    rw [G.sum_degrees_eq_twice_card_edges]
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hE
    exact Nat.mul_le_mul_left _ hE
  obtain ⟨u, _, hu⟩ := exists_max_image (univ : Finset (Fin (2 * n + 1)))
    (fun w => G.degree w) univ_nonempty
  have hmax (w) : G.degree w ≤ G.degree u := hu w (mem_univ _)
  have hd : n < G.degree u := by
    have hall : (∑ w, G.degree w) ≤ (2 * n + 1) * G.degree u := by
      simpa using (sum_le_sum (s := univ) (fun w _ => hmax w))
    by_contra! h
    nlinarith only [hsum, hall, Nat.mul_le_mul_left (2 * n + 1) h]
  by_cases hdup : ∃ v, u ≠ v ∧ G.degree u = G.degree v
  · obtain ⟨v, hne, he⟩ := hdup
    exact repeated_peak G hn ho hne he hmax hd hsum
  have hu' (w) (hw : w ≠ u) : G.degree w < G.degree u :=
    lt_of_le_of_ne (hmax w) (fun he => hdup ⟨w, hw.symm, he.symm⟩)
  by_contra hno
  by_cases hbig : n + 2 ≤ G.degree u
  · exact (unique_peak_sum ho hno u hu' hbig).not_ge hsum
  have hrest : (∑ w ∈ univ.erase u, G.degree w) ≤ 2 * n * n := by
    have hh : ∀ w ∈ univ.erase u, G.degree w ≤ n := fun w hw => by
      have := hu' w (mem_erase.mp hw).1
      omega
    simpa [card_erase_of_mem (mem_univ u)] using sum_le_sum hh
  have htot := sum_erase_add univ (fun w => G.degree w) (mem_univ u)
  nlinarith

/-- Consequence of Chen and Ma's Theorem 2 (J. Combin. Theory Ser. B 179 (2026), 1–18; numbering as
in arXiv:2503.19569v1): for every `n ≥ 600`, every simple graph on `2n + 1` vertices with at least
`n² + n + 1` edges has two distinct vertices of equal degree joined by a simple path of length
exactly three. Liu and Zeng's Theorem 1.3 gives this edge threshold for every `n ≥ 2`;
`hasEqualDegreePathThree_of_two_le` states it in that range. Liu and Zeng's paper is an unrefereed
preprint. -/
public theorem equalDegreePathThree_holds : equalDegreePathThree := by
  intro n hn G hE
  exact hasEqualDegreePathThree_of_two_le (by omega) G hE

end MathlibExt.GraphTheory.EqualDegreePathThreeErdosProblem816Wanted
