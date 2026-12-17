/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The wanted statement is the ATLAS restatement of the R(3,6) table entry in
`SqueezeBench/Problems/Ramsey3/README.md`, leansolving/SqueezeBench,
revision e2e19eef093a77882da57f348def029533ec2d5e. The source names no copyright holder.
Authors: P. Manrique, H. Xia, S. Szeider. Licensed under Apache 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Only the statement is adapted; the proof is new.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import all MathlibExt.Combinatorics.SimpleGraph.RamseyThreeFive
import MathlibExt.Combinatorics.SimpleGraph.SmallRamseyBounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The triangle versus six-vertex independent set Ramsey number

For the upper bound, use the neighborhood argument of D. Cariolaro, *On the Ramsey number
R(3,6)* (2007), Theorem 1, with the regularity shortcut in M. Kejriwal, *Small Ramsey numbers
in Lean*, §4.2, Theorem 4.1 (arXiv:2612.04412v2). No external implementation is used.
The lower bound uses a 17-vertex graph found independently by search; both forbidden clique
sizes are checked with the library's finite-subset verifier.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted

open _root_.SimpleGraph Finset
open MathlibExt.Combinatorics.RamseyErdosLowerBound (classicalRamsey_mono)
open MathlibExt.Combinatorics.SimpleGraph.SmallRamseyBounds (degree_lt_of_no_indepSet
  cliqueFree_induce_nonneighbors card_lt_nine cliqueFree_of_sublists)

namespace ThreeSix

private abbrev V := Fin 18
variable {G : SimpleGraph V}

private lemma indep_le (h6 : Gᶜ.CliqueFree 6) {s : Finset V}
    (hi : G.IsIndepSet s) : s.card ≤ 5 := by
  by_contra! h
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (s := s) (show 6 ≤ s.card by omega)
  exact h6 t ⟨G.isClique_compl.mpr (hi.mono hts), ht⟩

private lemma cross_union {A B : Finset V} (ha : G.IsIndepSet A) (hb : G.IsIndepSet B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : G.IsIndepSet (↑(A ∪ B) : Set V) := by
  intro a ham b hbm hn
  rcases mem_union.mp ham with h1 | h1 <;> rcases mem_union.mp hbm with h2 | h2
  · exact ha h1 h2 hn
  · exact h _ h1 _ h2
  · exact fun he => h _ h2 _ h1 he.symm
  · exact hb h1 h2 hn

variable [DecidableRel G.Adj]

private lemma card_union_bound (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    {v w : V} (hne : v ≠ w) (hn : ¬G.Adj v w) :
    8 ≤ (G.neighborFinset v ∪ G.neighborFinset w).card := by
  classical
  let H := G.induce (Gᶜ.neighborSet v)
  obtain ⟨hH, hI⟩ := cliqueFree_induce_nonneighbors (k := 5) (v := v) h3 h6
  let w' : Gᶜ.neighborSet v := ⟨w, (compl_adj ..).mpr ⟨hne, hn⟩⟩
  obtain ⟨hH', hI'⟩ := cliqueFree_induce_nonneighbors (k := 4) (v := w') hH hI
  have hc := card_lt_nine hH' hI'
  let N := G.neighborFinset v ∪ G.neighborFinset w
  let Q := (insert v (insert w N))ᶜ
  have hmem (x : V) : x ∈ Q ↔ x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x := by
    simp [Q, N, mem_neighborFinset]
  let e : Q ↪ (Hᶜ.neighborSet w') :=
    ⟨fun x => ⟨⟨x.val, (compl_adj ..).mpr ⟨((hmem _).mp x.2).1.symm, ((hmem _).mp x.2).2.2.1⟩⟩,
      (compl_adj ..).mpr ⟨fun he => ((hmem _).mp x.2).2.1 (congrArg Subtype.val he).symm,
        ((hmem _).mp x.2).2.2.2⟩⟩, fun _ _ he => Subtype.ext (congrArg (fun z => z.val.val) he)⟩
  have hq := Fintype.card_le_of_embedding e
  rw [Fintype.card_coe, show Q.card = 18 - (insert v (insert w N)).card by
    simp only [Q, card_compl, Fintype.card_fin]] at hq
  have h1 := card_insert_le v (insert w N)
  have h2 := card_insert_le w N
  change Fintype.card (Hᶜ.neighborSet w') < 9 at hc
  change 8 ≤ N.card
  omega

private lemma neigh_indep (h3 : G.CliqueFree 3) (v : V) :
    G.IsIndepSet (G.neighborFinset v : Set V) := by
  simpa only [G.coe_neighborFinset] using G.isIndepSet_neighborSet_of_triangleFree h3 v

private lemma reg5 (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6) (v : V) :
    (G.neighborFinset v).card = 5 := by
  classical
  have bounds (x : V) : 4 ≤ (G.neighborFinset x).card ∧ (G.neighborFinset x).card ≤ 5 := by
    obtain ⟨ht, hi⟩ := cliqueFree_induce_nonneighbors (k := 5) (v := x) h3 h6
    let H := G.induce (Gᶜ.neighborSet x)
    have h14 : Fintype.card (Gᶜ.neighborSet x) < 14 := by
      by_contra! h
      obtain ⟨y⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (Gᶜ.neighborSet x))
      have hd := degree_lt_of_no_indepSet ht hi y
      obtain ⟨ht', hi'⟩ := cliqueFree_induce_nonneighbors (k := 4) (v := y) ht hi
      have hh := card_lt_nine ht' hi'
      change Fintype.card (Hᶜ.neighborSet y) < 9 at hh
      rw [card_neighborSet_eq_degree, degree_compl] at hh
      change H.degree y < 5 at hd
      omega
    rw [card_neighborSet_eq_degree, degree_compl, Fintype.card_fin] at h14
    exact ⟨by rw [card_neighborFinset_eq_degree]; omega, indep_le h6 (neigh_indep h3 x)⟩
  have hb := bounds v
  by_contra! hv
  have h4 : (G.neighborFinset v).card = 4 := by omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by omega)
  let A := (G.neighborFinset v).erase u
  let B := (G.neighborFinset u).erase v
  have huv : G.Adj v u := (G.mem_neighborFinset _ _).mp hu
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact neigh_indep h3 v hu (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm
      ((G.mem_neighborFinset _ _).mp (mem_erase.mp hy).2)
  have hi := cross_union (G := G) (A := A) (B := B)
    ((neigh_indep h3 v).mono (erase_subset ..)) ((neigh_indep h3 u).mono (erase_subset ..)) (by
      intro x hx y hy he
      have huy := (G.mem_neighborFinset u y).mp (mem_erase.mp hy).2
      have hny : ¬G.Adj v y := fun h =>
        neigh_indep h3 v hu ((G.mem_neighborFinset _ _).mpr h) huy.ne huy
      have h8 := card_union_bound h3 h6 (mem_erase.mp hy).1.symm hny
      have sub : {u, x} ⊆ G.neighborFinset v ∩ G.neighborFinset y := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hu, (G.mem_neighborFinset _ _).mpr huy.symm⟩
        · obtain rfl := mem_singleton.mp hz
          exact mem_inter.mpr ⟨(mem_erase.mp hx).2, (G.mem_neighborFinset _ _).mpr he.symm⟩
      have h2 := card_le_card sub
      rw [card_pair (mem_erase.mp hx).1.symm] at h2
      have := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset y)
      have := (bounds y).2
      omega)
  have hA : A.card = 3 := by simp [A, card_erase_of_mem hu, h4]
  have hB : 3 ≤ B.card := by
    have := (bounds u).1
    simp only [B, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv.symm)]
    omega
  have hc := indep_le h6 hi
  rw [card_union_of_disjoint hdis] at hc
  omega

-- Work in the two layers around one fixed vertex. Its five neighbors form A; the twelve
-- remaining vertices form Q. B(u) is the four-element block of neighbors of u in Q.
private abbrev A (G : SimpleGraph V) [DecidableRel G.Adj] := G.neighborFinset 0
private abbrev Q (G : SimpleGraph V) [DecidableRel G.Adj] := (Gᶜ.neighborFinset 0)
private abbrev B (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) := (Q G).filter (G.Adj u)
private abbrev links (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) := (A G).filter (G.Adj x)

private lemma q_size (reg : ∀ v, (G.neighborFinset v).card = 5) : (Q G).card = 12 := by
  have h := reg 0
  rw [card_neighborFinset_eq_degree] at h
  simp [Q, degree_compl, h]

private lemma apart : Disjoint (A G) (Q G) := by
  refine Finset.disjoint_left.mpr fun _ ha hq => ?_
  exact ((compl_adj ..).mp ((Gᶜ.mem_neighborFinset _ _).mp hq)).2 ((G.mem_neighborFinset _ _).mp ha)

private lemma block_size (h3 : G.CliqueFree 3) (reg : ∀ v, (G.neighborFinset v).card = 5)
    {u : V} (hu : u ∈ A G) : (B G u).card = 4 := by
  have h0u := (G.mem_neighborFinset _ _).mp hu
  have he : B G u = (G.neighborFinset u).erase 0 := by
    ext x
    simp only [B, Q, mem_filter, mem_erase, mem_neighborFinset, compl_adj]
    constructor
    · rintro ⟨⟨hne, -⟩, hux⟩; exact ⟨hne.symm, hux⟩
    · rintro ⟨hne, hux⟩
      exact ⟨⟨hne.symm, fun h0x => neigh_indep h3 0 hu ((G.mem_neighborFinset _ _).mpr h0x)
        hux.ne hux⟩, hux⟩
  rw [he, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr h0u.symm), reg]

private lemma common_le (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    (reg : ∀ v, (G.neighborFinset v).card = 5) {v w : V} (hne : v ≠ w) (hn : ¬G.Adj v w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 2 := by
  have := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have := card_union_bound h3 h6 hne hn
  have := reg v
  have := reg w
  omega

-- An independent subset of the outside layer needs at least its own size in links into A:
-- otherwise add the unused members of A to obtain an independent six-set.
private lemma charge (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    (hA : (A G).card = 5) {I T : Finset V} (hIQ : I ⊆ Q G) (hi : G.IsIndepSet I)
    (hT : T ⊆ A G) (hc : ∀ x ∈ I, links G x ⊆ T) : I.card ≤ T.card := by
  let F := A G \ T
  have hdis : Disjoint F I := Finset.disjoint_left.mpr fun _ hz hz' =>
    Finset.disjoint_left.mp apart (mem_sdiff.mp hz).1 (hIQ hz')
  have hstop := indep_le h6 (cross_union (G := G) (A := F) (B := I)
    ((neigh_indep h3 0).mono sdiff_subset) hi (by
      intro a ha x hx he
      exact (mem_sdiff.mp ha).2 (hc x hx (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, he.symm⟩))))
  rw [card_union_of_disjoint hdis] at hstop
  have hs : F.card + T.card = 5 := (card_sdiff_add_card_eq_card hT).trans hA
  omega

private lemma block_indep (h3 : G.CliqueFree 3) (u : V) : G.IsIndepSet (B G u : Set V) :=
  (neigh_indep h3 u).mono (fun _ hx => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2)

private lemma link_mem {x u : V} (hx : x ∈ Q G) (hu : u ∈ A G) :
    u ∈ links G x ↔ x ∈ B G u := by simp [links, B, hx, hu, G.adj_comm x u]

private lemma cover_size (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    (reg : ∀ v, (G.neighborFinset v).card = 5) {u : V} (hu : u ∈ A G)
    (T : Finset V) (hT : T ⊆ (A G).erase u) :
    ((B G u) ∩ T.biUnion (B G)).card ≤ T.card := by
  have pairBound (w : V) (hw : w ∈ T) : ((B G u) ∩ (B G w)).card ≤ 1 := by
    have ⟨hwu, hwA⟩ := mem_erase.mp (hT hw)
    have hcom := common_le h3 h6 reg hwu.symm (neigh_indep h3 0 hu hwA hwu.symm)
    let C := B G u ∩ B G w
    have hsub : insert 0 C ⊆ G.neighborFinset u ∩ G.neighborFinset w := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm,
          (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hwA).symm⟩
      · obtain ⟨h1, h2⟩ := mem_inter.mp hz
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp h1).2,
          (G.mem_neighborFinset _ _).mpr (mem_filter.mp h2).2⟩
    have hn : 0 ∉ C := fun h => (Gᶜ.loopless.irrefl 0) ((Gᶜ.mem_neighborFinset _ _).mp
      (mem_filter.mp (mem_inter.mp h).1).1)
    have ht := card_le_card hsub
    rw [card_insert_of_notMem hn] at ht
    change C.card ≤ 1
    omega
  have eqU : B G u ∩ T.biUnion (B G) = T.biUnion (fun w => B G u ∩ B G w) := by
    ext x; simp only [mem_inter, mem_biUnion]; aesop
  rw [eqU]
  exact card_biUnion_le.trans ((sum_le_sum pairBound).trans_eq (by simp))

-- Some row has a private vertex: if every outside vertex had at least two links,
-- the same incidences would number at least 24 from Q and exactly 20 from A.
private lemma some_private (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    (reg : ∀ v, (G.neighborFinset v).card = 5) :
    ∃ u ∈ A G, ∃ a ∈ B G u, links G a = {u} := by
  have hx : ∃ a ∈ Q G, (links G a).card < 2 := by
    by_contra! h
    have hsum := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := A G) (t := Q G) G.Adj
    change (∑ u ∈ A G, (B G u).card) = ∑ a ∈ Q G, ((A G).filter fun u => G.Adj u a).card at hsum
    have hrev (a : V) : ((A G).filter fun u => G.Adj u a) = links G a := by
      ext u; simp [links, G.adj_comm u a]
    simp_rw [hrev] at hsum
    have hl : (Q G).card * 2 ≤ ∑ a ∈ Q G, (links G a).card := by
      simpa using (sum_le_sum h)
    have hr : (∑ u ∈ A G, (B G u).card) = 20 := by
      rw [sum_congr rfl (fun u hu => block_size h3 reg hu)]; simp [A, reg]
    rw [q_size reg] at hl
    omega
  obtain ⟨a, ha, hsmall⟩ := hx
  have h1 : 1 ≤ (links G a).card := by
    have := charge h3 h6 (reg 0) (I := {a}) (T := links G a) (singleton_subset_iff.mpr ha)
      (by simp [isIndepSet_iff]) (filter_subset ..) (by simp)
    simpa using this
  obtain ⟨u, hu⟩ := card_eq_one.mp (show (links G a).card = 1 by omega)
  have hul : u ∈ links G a := by simp [hu]
  have huA := (mem_filter.mp hul).1
  exact ⟨u, huA, a, (link_mem ha huA).mp hul, hu⟩

private lemma links_le_two (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    (reg : ∀ v, (G.neighborFinset v).card = 5) {x : V} (hx : x ∈ Q G) : (links G x).card ≤ 2 := by
  obtain ⟨hne, hn⟩ := (compl_adj ..).mp ((Gᶜ.mem_neighborFinset _ _).mp hx)
  have he : links G x = G.neighborFinset 0 ∩ G.neighborFinset x := by
    ext z; simp [links, A, mem_neighborFinset]
  rw [he]
  exact common_le h3 h6 reg hne hn

private lemma disjoint_rows (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    (reg : ∀ v, (G.neighborFinset v).card = 5) :
    ∃ u ∈ A G, ∃ w ∈ A G, u ≠ w ∧ Disjoint (B G u) (B G w) := by
  obtain ⟨u, hu, a, ha, hpriv⟩ := some_private h3 h6 reg
  let partners (b : V) := (links G b).erase u
  let P := ((B G u).erase a).biUnion partners
  have hp : P.card ≤ 3 := by
    calc
      _ ≤ ∑ b ∈ (B G u).erase a, (partners b).card := card_biUnion_le
      _ ≤ ∑ _ ∈ (B G u).erase a, 1 := by
        refine sum_le_sum fun b hb => ?_
        have hb' := (mem_erase.mp hb).2
        have hq := (mem_filter.mp hb').1
        have hu' := (link_mem hq hu).mpr hb'
        have h2 := links_le_two h3 h6 reg hq
        simp only [partners, card_erase_of_mem hu']; omega
      _ = 3 := by simp [card_erase_of_mem ha, block_size h3 reg hu]
  have ha4 : ((A G).erase u).card = 4 := by rw [card_erase_of_mem hu, reg]
  obtain ⟨w, hw, hn⟩ := exists_mem_notMem_of_card_lt_card
    (show P.card < ((A G).erase u).card by omega)
  obtain ⟨hwu, hwA⟩ := mem_erase.mp hw
  refine ⟨u, hu, w, hwA, hwu.symm, Finset.disjoint_left.mpr ?_⟩
  intro b hb hb'
  have hwL := (link_mem (mem_filter.mp hb).1 hwA).mpr hb'
  by_cases he : b = a
  · subst b
    rw [hpriv] at hwL
    exact hwu (mem_singleton.mp hwL)
  · exact hn (mem_biUnion.mpr ⟨b, mem_erase.mpr ⟨he, hb⟩, mem_erase.mpr ⟨hwu, hwL⟩⟩)

-- If two blocks are disjoint, each has exactly one vertex linked only to its owner:
-- three other rows can cover at most three of the four points of the first block.
private lemma unique_private (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    (reg : ∀ v, (G.neighborFinset v).card = 5) {u w : V} (hu : u ∈ A G) (hw : w ∈ A G)
    (hne : u ≠ w) (hd : Disjoint (B G u) (B G w)) :
    ∃ a ∈ B G u, ∀ b ∈ B G u, links G b ⊆ {u} → b = a := by
  let E := ((A G).erase u).erase w
  have hE : E.card = 3 := by
    simp only [E, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hw⟩), card_erase_of_mem hu, reg 0]
  let P := (B G u).filter fun b => links G b ⊆ {u}
  have hcap := cover_size h3 h6 reg hu E (erase_subset ..)
  have hab := block_size h3 reg hu
  obtain ⟨a, hab', hmiss⟩ := exists_mem_notMem_of_card_lt_card
    (show (B G u ∩ E.biUnion (B G)).card < (B G u).card by omega)
  have haP : a ∈ P := by
    refine mem_filter.mpr ⟨hab', fun j hj => ?_⟩
    by_contra hn
    have hju : j ≠ u := fun h => hn (mem_singleton.mpr h)
    have hjA := (mem_filter.mp hj).1
    have haj := (link_mem (mem_filter.mp hab').1 hjA).mp hj
    have hjw : j ≠ w := fun he => Finset.disjoint_left.mp hd hab' (he ▸ haj)
    exact hmiss (mem_inter.mpr ⟨hab', mem_biUnion.mpr
      ⟨j, mem_erase.mpr ⟨hjw, mem_erase.mpr ⟨hju, hjA⟩⟩, haj⟩⟩)
  have hP : P.card ≤ 1 := by
    have hIQ : P ⊆ Q G := (filter_subset ..).trans (filter_subset ..)
    have hc := charge h3 h6 (reg 0) hIQ ((block_indep h3 u).mono (filter_subset ..))
      (singleton_subset_iff.mpr hu) (fun _ hb => (mem_filter.mp hb).2)
    simpa using hc
  exact ⟨a, hab', fun b hb hh => card_le_one.mp hP _ (mem_filter.mpr ⟨hb, hh⟩) _ haP⟩

-- Every vertex d missed by both blocks must be adjacent to the private vertex a of the first
-- block. Discard at most one point of that block per unused link; all remaining points and
-- d would otherwise form an independent set too large for their combined links.
private lemma private_dominates (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6)
    (reg : ∀ v, (G.neighborFinset v).card = 5) {u w a d : V} (hu : u ∈ A G) (hw : w ∈ A G)
    (hne : u ≠ w) (hd : Disjoint (B G u) (B G w)) (hdQ : d ∈ Q G)
    (huD : d ∉ B G u) (hwD : d ∉ B G w)
    (hp : ∀ b ∈ B G u, links G b ⊆ {u} → b = a) : G.Adj a d := by
  by_contra hno
  let E := ((A G).erase u).erase w
  let F := E \ links G d
  let K := B G u \ F.biUnion (B G)
  have hEu : E ⊆ (A G).erase u := erase_subset ..
  have hE : E.card = 3 := by
    simp only [E, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hw⟩), card_erase_of_mem hu, reg 0]
  have hdu : u ∉ links G d := fun hh => huD ((link_mem hdQ hu).mp hh)
  have hdw : w ∉ links G d := fun hh => hwD ((link_mem hdQ hw).mp hh)
  have hlE : links G d ⊆ E := by
    intro j hj
    exact mem_erase.mpr ⟨fun he => hdw (he ▸ hj), mem_erase.mpr
      ⟨fun he => hdu (he ▸ hj), (mem_filter.mp hj).1⟩⟩
  have hpart : F.card + (links G d).card = 3 := (card_sdiff_add_card_eq_card hlE).trans hE
  have hK (b) (hb : b ∈ K) : b ∈ B G u := (mem_sdiff.mp hb).1
  have hlinks (b) (hb : b ∈ K) : links G b ⊆ insert u (links G d) := by
    intro j hj
    by_contra hn
    have hju : j ≠ u := fun he => hn (mem_insert.mpr (Or.inl he))
    have hjd : j ∉ links G d := fun h => hn (mem_insert_of_mem h)
    have hb' := hK b hb
    have hjA := (mem_filter.mp hj).1
    have hjb := (link_mem (mem_filter.mp hb').1 hjA).mp hj
    have hjw : j ≠ w := fun he => Finset.disjoint_left.mp hd hb' (he ▸ hjb)
    exact (mem_sdiff.mp hb).2 (mem_biUnion.mpr ⟨j, mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨hjw, mem_erase.mpr ⟨hju, hjA⟩⟩, hjd⟩, hjb⟩)
  have hind : G.IsIndepSet (↑(insert d K) : Set V) := by
    have hiK : G.IsIndepSet (K : Set V) := (block_indep h3 u).mono (sdiff_subset)
    have hcross : ∀ b ∈ K, ¬G.Adj b d := by
      intro b hb hbd
      have hba : b = a := hp b (hK b hb) (by
        intro j hj
        rcases mem_insert.mp (hlinks b hb hj) with he | hjd
        · exact mem_singleton.mpr he
        · have hbj := (mem_filter.mp hj).2
          have hdj := (mem_filter.mp hjd).2
          exact (neigh_indep h3 j ((G.mem_neighborFinset _ _).mpr hbj.symm)
            ((G.mem_neighborFinset _ _).mpr hdj.symm) hbd.ne hbd).elim)
      exact hno (hba ▸ hbd)
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · exact (hxy rfl).elim
    · exact fun he => hcross _ hy he.symm
    · exact hcross _ hx
    · exact hiK hx hy hxy
  have hcount := charge h3 h6 (reg 0) (I := insert d K) (T := insert u (links G d))
    (insert_subset hdQ (sdiff_subset.trans (filter_subset ..))) hind
    (insert_subset hu (filter_subset ..)) (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact subset_insert ..
      · exact hlinks x hx)
  have hdK : d ∉ K := fun hd => huD (hK d hd)
  rw [card_insert_of_notMem hdK, card_insert_of_notMem hdu] at hcount
  have hcover := cover_size h3 h6 reg hu F (sdiff_subset.trans hEu)
  have hsplit := card_sdiff_add_card_inter (B G u) (F.biUnion (B G))
  change K.card + _ = _ at hsplit
  rw [block_size h3 reg hu] at hsplit
  omega

private lemma ramsey_eighteen : classicalRamsey 3 6 18 := by
  classical
  intro G
  rw [← not_cliqueFree_iff_top_isContained, ← not_cliqueFree_iff_top_isContained]
  by_contra! hh
  obtain ⟨h3, h6⟩ := hh
  have reg := reg5 h3 h6
  obtain ⟨u, hu, w, hw, hn, hd⟩ := disjoint_rows h3 h6 reg
  obtain ⟨a, ha, hp⟩ := unique_private h3 h6 reg hu hw hn hd
  obtain ⟨b, hb, hq⟩ := unique_private h3 h6 reg hw hu hn.symm hd.symm
  have hab : a ≠ b := fun he => Finset.disjoint_left.mp hd (he ▸ ha) hb
  let D := Q G \ (B G u ∪ B G w)
  have hD : D.card = 4 := by
    rw [show D.card = (Q G).card - (B G u ∪ B G w).card from
      card_sdiff_of_subset (union_subset (filter_subset ..) (filter_subset ..)), q_size reg,
      card_union_of_disjoint hd, block_size h3 reg hu, block_size h3 reg hw]
  have both (d : V) (hdD : d ∈ D) : G.Adj a d ∧ G.Adj b d := by
    obtain ⟨hdQ, hnot⟩ := mem_sdiff.mp hdD
    have hnu : d ∉ B G u := fun h => hnot (mem_union_left _ h)
    have hnw : d ∉ B G w := fun h => hnot (mem_union_right _ h)
    exact ⟨private_dominates h3 h6 reg hu hw hn hd hdQ hnu hnw hp,
      private_dominates h3 h6 reg hw hu hn.symm hd.symm hdQ hnw hnu hq⟩
  obtain ⟨d, hdD⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨had, hbd⟩ := both d hdD
  have hnon := neigh_indep h3 d ((G.mem_neighborFinset _ _).mpr had.symm)
    ((G.mem_neighborFinset _ _).mpr hbd.symm) hab
  have h2 := common_le h3 h6 reg hab hnon
  have hsub : D ⊆ G.neighborFinset a ∩ G.neighborFinset b := fun x hx => mem_inter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr (both x hx).1, (G.mem_neighborFinset _ _).mpr (both x hx).2⟩
  have := card_le_card hsub
  omega

-- Row i encodes the neighbors of i in a 17-vertex lower-bound witness. Its origin is not
-- trusted: symmetry, absence of loops and both clique searches are all checked by the kernel.
private def row (i : ℕ) : ℕ := [30, 17729, 45185, 6209, 74753, 37632, 41098, 66372, 10402,
    17568, 6674, 50440, 66604, 16724, 76290, 67684, 53392].getD i 0

private def lowerGraph : SimpleGraph (Fin 17) where
  Adj i j := (row i).testBit j = true
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

private instance : DecidableRel lowerGraph.Adj := fun i j =>
  inferInstanceAs (Decidable ((row i).testBit j = true))

private lemma not_ramsey_seventeen : ¬ classicalRamsey 3 6 17 := by
  have h3 : lowerGraph.CliqueFree 3 := cliqueFree_of_sublists lowerGraph (by decide +kernel)
  have h6 : lowerGraphᶜ.CliqueFree 6 := cliqueFree_of_sublists lowerGraphᶜ (by decide +kernel)
  exact fun h => (h lowerGraph).elim (fun h => h.not_cliqueFree h3) (fun h => h.not_cliqueFree h6)

end ThreeSix

/-- **The value of $R(3, 6)$.** The classical Ramsey number $R(3, 6)$ equals $18$.

Source: G. Kéry, *On a theorem of Ramsey*, Mat. Lapok 15 (1964), 204–224
(upper bound), with the lower bound from Kalbfleisch (1966); Radziszowski,
DS1; OEIS A000791; listed in SqueezeBench
`SqueezeBench/Problems/Ramsey3/README.md`.

Source: D. Cariolaro, *On the Ramsey number R(3,6)*, Australas. J. Combin. 37 (2007),
[Theorem 1, pp. 302–304](https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p301.pdf#page=2), gives a
short proof of the upper bound. -/
public theorem graphRamsey_three_six : graphRamsey 3 6 = 18 := by
  rw [graphRamsey_eq_sInf]
  refine le_antisymm (Nat.sInf_le ThreeSix.ramsey_eighteen)
    (le_csInf ⟨18, ThreeSix.ramsey_eighteen⟩ ?_)
  intro n hn
  by_contra! h
  exact ThreeSix.not_ramsey_seventeen (classicalRamsey_mono (by omega : n ≤ 17) hn)

end MathlibExt.Combinatorics.SimpleGraph.SmallRamseyNumbersWanted
