/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.VertexConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import MathlibExt.AlgebraicTopology.SimplicialComplex.Pseudomanifold

import all MathlibExt.AlgebraicTopology.SimplicialComplex.ManifoldGraphConnectivity.FaceFamily

/-!
# Vertex connectivity of a normal simplicial pseudomanifold

The rank-two connectivity lemmas and Theorem 1.1, promoted from the Formal-Math repository's
FormalizedPapers formalization of Anders Björner and Kathrin Vorwerk,
*On the connectivity of manifold graphs*, arXiv:1207.5381v3.

The bound is `2 * d - b`, where `b` is the banner number and `d + 1` is the facet size.
The subtraction is on natural numbers, giving the bound zero in dimension zero.
-/

open Finset

namespace PseudomanifoldProof

private lemma ridge_two_facets {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    {s F G : Finset V} (hK : NormalPseudomanifold K r) (hs : s ∈ K)
    (hc : s.card + 1 = r) (hF : Facet K F) (hG : Facet K G)
    (hne : F ≠ G) (hsF : s ⊆ F) (hsG : s ⊆ G) :
    ∀ H, Facet K H → s ⊆ H → H = F ∨ H = G := by
  obtain ⟨a, b, hab, ha, hb, he⟩ := hK.2.2.1 hs hc
  obtain ⟨u, hu, rfl⟩ := exists_eq_insert_iff.mpr
    ⟨hsF, hc.trans ((facet_iff hK.2.1).mp hF).2.symm⟩
  obtain ⟨v, hv, rfl⟩ := exists_eq_insert_iff.mpr
    ⟨hsG, hc.trans ((facet_iff hK.2.1).mp hG).2.symm⟩
  have huv : u ≠ v := fun huv => hne (huv ▸ rfl)
  have huab := (he u hu).mp hF.1
  have hvab := (he v hv).mp hG.1
  intro H hH hsH
  obtain ⟨w, hw, rfl⟩ := exists_eq_insert_iff.mpr
    ⟨hsH, hc.trans ((facet_iff hK.2.1).mp hH).2.symm⟩
  have hwab := (he w hw).mp hH.1
  rcases huab with rfl | rfl <;> rcases hvab with rfl | rfl <;>
    rcases hwab with rfl | rfl <;> simp_all

private lemma neighbor_clique {V : Type*} [DecidableEq V] {K : FaceSet V} {s : Finset V} {x : V}
    (hK : IsComplex K) (hs : s ∈ K)
    (hn : ∀ y ∈ s, {x, y} ∈ K) (hx : {x} ∈ K) : Clique K (insert x s) := by
  intro a ha b hb
  by_cases hax : a = x
  · subst a
    by_cases hbx : b = x
    · subst b; simpa using hx
    · exact hn b (mem_of_mem_insert_of_ne hb hbx)
  · have has := mem_of_mem_insert_of_ne ha hax
    by_cases hbx : b = x
    · subst b; simpa [pair_comm] using hn a has
    · have hbs := mem_of_mem_insert_of_ne hb hbx
      exact hK.2 hs (insert_subset_iff.mpr ⟨has, singleton_subset_iff.mpr hbs⟩)

set_option linter.unusedFintypeInType false in
private lemma banner_link {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ} {x : V}
    (hK : IsComplex K) (_hp : IsPure K r) (hb : Banner K r)
    (hr : 3 ≤ r) (hx : {x} ∈ K) : Banner (link K {x}) (r - 1) := by
  have hlK := link_complex hK hx
  constructor
  · intro t ht htcl htcrit
    have htx : x ∉ t := by
      intro hxt
      have := htcl hxt hxt
      have hf : {x} ∈ link K {x} := by simpa using this
      exact vertex_not_in_link (mem_vertices.mpr hf)
    have htclK : Clique K t := fun {a} ha {b} hb => link_face hK (htcl ha hb)
    have hinsertcl : Clique K (insert x t) := by
      intro a ha b hb'
      by_cases hax : a = x
      · subst a
        by_cases hbx : b = x
        · subst b; simpa using hx
        · have hbt := mem_of_mem_insert_of_ne hb' hbx
          have hh := (htcl hbt hbt).2
          simpa [pair_comm] using hh
      · have hat := mem_of_mem_insert_of_ne ha hax
        by_cases hbx : b = x
        · subst b
          have hh := (htcl hat hat).2
          simpa using hh
        · exact htclK hat (mem_of_mem_insert_of_ne hb' hbx)
    obtain ⟨v, hv, htv⟩ := htcrit
    have hvx : v ≠ x := fun he => htx (he ▸ hv)
    have hh : insert x t ∈ K := hb.1 (by rw [card_insert_of_notMem htx, ht]; omega)
      hinsertcl ⟨v, mem_insert_of_mem hv, by simpa [erase_insert_of_ne hvx.symm] using htv.2⟩
    exact ⟨by simpa using htx, by simpa using hh⟩
  · rintro ⟨t, htc, ht⟩
    have htc' : t.card = r := by omega
    have hsubface : ∀ u ⊆ t, u.card < t.card → u ∈ link K {x} := by
      intro u hut huc
      have hne : ¬ t ⊆ u := by intro h; have := card_le_card h; omega
      obtain ⟨v, hv, hvu⟩ := not_subset.mp hne
      exact hlK.2 (ht v hv) (subset_erase.mpr ⟨hut, hvu⟩)
    have htx : x ∉ t := by
      intro hxt
      have hxL := hsubface {x} (by simpa using hxt) (by simp; omega)
      exact vertex_not_in_link (mem_vertices.mpr hxL)
    have hcl : Clique K t := by
      intro a ha b hb'
      apply link_face hK
      apply hsubface {a, b} (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb'⟩)
      have htwo : ({a, b} : Finset V).card ≤ 2 := by
        have := card_pair_eq_one_or_two (a := a) (b := b)
        omega
      omega
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < t.card by omega)
    have htK : t ∈ K := hb.1 htc' hcl ⟨v, hv, link_face hK (ht v hv)⟩
    apply hb.2
    refine ⟨insert x t, by rw [card_insert_of_notMem htx, htc'], ?_⟩
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · simpa [htx] using htK
    · have hux : u ≠ x := fun he => htx (he ▸ hu)
      simpa [erase_insert_of_ne hux.symm] using (ht u hu).2

private lemma banner_ridge_nonedge {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {r : ℕ} {s : Finset V} {x y : V} (hK : NormalPseudomanifold K r) (hb : Banner K r)
    (_hs : s ∈ K) (hc : s.card + 1 = r) (hx : x ∉ s) (hw : y ∉ s)
    (hxy : x ≠ y) (hxs : insert x s ∈ K) (hys : insert y s ∈ K) :
    {x, y} ∉ K := by
  intro hxyK
  apply hb.2
  refine ⟨insert x (insert y s), ?_, ?_⟩
  · rw [card_insert_of_notMem (by simp [hxy, hx]), card_insert_of_notMem hw]
    omega
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · simpa [hxy, hx] using hys
    rcases mem_insert.mp hv with rfl | hv
    · simpa [erase_insert_of_ne hxy, hw] using hxs
    have hvx : v ≠ x := fun he => hx (he ▸ hv)
    have hvy : v ≠ y := fun he => hw (he ▸ hv)
    have hface : insert y (s.erase v) ∈ K := hK.1.2 hys (insert_subset_insert y (erase_subset _ _))
    have hcl : Clique K (insert x (insert y (s.erase v))) := by
      apply neighbor_clique hK.1 hface
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact hxyK
        · exact hK.1.2 hxs (by simp [mem_of_mem_erase hu])
      · exact hK.1.2 hxs (by simp)
    have hxx : x ∉ insert y (s.erase v) := by simp [hxy, hx]
    have hyy : y ∉ s.erase v := notMem_mono (erase_subset _ _) hw
    have hpos : 0 < s.card := card_pos.mpr ⟨v, hv⟩
    have hh : insert x (insert y (s.erase v)) ∈ K := hb.1
      (by rw [card_insert_of_notMem hxx, card_insert_of_notMem hyy, card_erase_of_mem hv]; omega)
      hcl ⟨x, mem_insert_self _ _, by simpa [hxx] using hface⟩
    simpa [erase_insert_of_ne hvx.symm, erase_insert_of_ne hvy.symm] using hh

private lemma banner_neighbor_outside {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {r : ℕ} {x y : V} (hK : NormalPseudomanifold K r) (hb : Banner K r)
    (hxy : x ≠ y) (hxyK : {x, y} ∈ K) :
    ∃ w, w ∈ vertices K ∧ w ≠ x ∧ w ≠ y ∧ {y, w} ∈ K ∧ {x, w} ∉ K := by
  obtain ⟨F, hF, hxyF⟩ := extend_face hK.2.1 hxyK
  have hxF : x ∈ F := hxyF (by simp)
  have hyF : y ∈ F := hxyF (by simp)
  have hs : F.erase x ∈ K := hK.1.2 hF.1 (erase_subset _ _)
  have hc : (F.erase x).card + 1 = r := by
    rw [card_erase_of_mem hxF]
    have := (facet_iff hK.2.1).mp hF |>.2
    have := card_pos.mpr ⟨x, hxF⟩
    omega
  obtain ⟨a, b, hab, ha, hb', he⟩ := hK.2.2.1 hs hc
  have hxv := (he x (notMem_erase _ _)).mp (by simpa [hxF] using hF.1)
  obtain ⟨w, hwx, hw, hwK⟩ : ∃ w, w ≠ x ∧ w ∉ F.erase x ∧ insert w (F.erase x) ∈ K := by
    rcases hxv with rfl | rfl
    · exact ⟨b, hab.symm, hb', (he b hb').mpr (Or.inr rfl)⟩
    · exact ⟨a, hab, ha, (he a ha).mpr (Or.inl rfl)⟩
  have hyE : y ∈ F.erase x := mem_erase.mpr ⟨hxy.symm, hyF⟩
  have hwy : w ≠ y := fun he => hw (he ▸ hyE)
  refine ⟨w, face_vertices hK.1 hwK (mem_insert_self _ _), hwx, hwy, ?_, ?_⟩
  · exact hK.1.2 hwK (insert_subset_iff.mpr
      ⟨mem_insert_of_mem hyE, singleton_subset_iff.mpr (mem_insert_self _ _)⟩)
  · exact banner_ridge_nonedge hK hb hs hc (notMem_erase _ _) hw hwx.symm
      (by simpa [hxF] using hF.1) hwK

private def deleteVertex {V : Type*} (K : FaceSet V) (x : V) : FaceSet V := {s | s ∈ K ∧ x ∉ s}

private lemma delete_complex {V : Type*} {K : FaceSet V} {x : V}
    (hK : IsComplex K) : IsComplex (deleteVertex K x) := by
  refine ⟨⟨hK.1, notMem_empty _⟩, ?_⟩
  intro s hs t hts
  exact ⟨hK.2 hs.1 hts, fun hx => hs.2 (hts hx)⟩

private lemma delete_vertices {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {x : V} : vertices
    (deleteVertex K x) = (vertices K).erase x := by
  ext v
  simp [mem_vertices, deleteVertex, mem_erase, ne_comm, and_comm]

private lemma link_delete {V : Type*} [DecidableEq V] {K : FaceSet V} {s : Finset V} {x : V}
    (hx : x ∉ s) : link (deleteVertex K x) s = deleteVertex (link K s) x := by
  ext t
  simp [link, deleteVertex, hx, and_assoc]

private lemma connected_delete_transfer {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {x : V} (hc : ConnectedOn K ((vertices K).erase x)) :
    ConnectedOn (deleteVertex K x) (vertices (deleteVertex K x)) := by
  rw [delete_vertices]
  refine ⟨hc.1, ?_⟩
  intro a ha b hb
  have hh := hc.2 ha hb
  induction hh with
  | refl => exact .refl
  | tail hp he ih =>
    refine (ih he.1).tail ⟨he.1, he.2.1, he.2.2.1, he.2.2.2, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨(mem_erase.mp he.1).1.symm, (mem_erase.mp he.2.1).1.symm⟩

private lemma remove_vertex_connected {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {r : ℕ} {x : V} (hK : NormalPseudomanifold K r) (hr : 2 ≤ r) :
    ConnectedOn K ((vertices K).erase x) := by
  have hcard := rank_vertices_lower hK (by omega)
  have hn : ((vertices K).erase x).Nonempty := by
    have hh : ({x} : Finset V).card < (vertices K).card := by simp; omega
    simpa [sdiff_singleton_eq_erase] using deletion_nonempty hh
  refine ⟨hn, ?_⟩
  have hc := connected_normal hK hr
  by_cases hx : x ∈ vertices K
  · apply reroute_vertex hK.1 hc.2 hx
    intro a b ha hb
    by_cases hr2 : r = 2
    · subst r
      exact cycle_two_step_avoid hK ha.2.2 hb.2.2
    have hl := normal_link hK (mem_vertices.mp hx)
    have hlc := connected_normal hl (by simp; omega)
    have haL : a ∈ vertices (link K {x}) := mem_vertex_link.mpr ⟨ha.2.2.1.symm, ha.2.2.2⟩
    have hbL : b ∈ vertices (link K {x}) := mem_vertex_link.mpr ⟨hb.2.2.1.symm, hb.2.2.2⟩
    apply reach_mono (fun _ ht => link_face hK.1 ht) _ (hlc.2 haL hbL)
    intro v hv
    exact mem_erase.mpr ⟨(mem_vertex_link.mp hv).1, link_vertices_subset hK.1 hv⟩
  · simpa [erase_eq_of_notMem hx] using hc.2

private lemma opposite_facet {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    {F : Finset V} {x : V} (hK : NormalPseudomanifold K r) (hF : Facet K F) (hx : x ∈ F) :
    ∃ G, Facet K G ∧ x ∉ G ∧ F.erase x ⊆ G := by
  have hs : F.erase x ∈ K := hK.1.2 hF.1 (erase_subset _ _)
  have hc : (F.erase x).card + 1 = r := by
    rw [card_erase_of_mem hx]
    have := (facet_iff hK.2.1).mp hF |>.2
    have := card_pos.mpr ⟨x, hx⟩
    omega
  obtain ⟨a, b, hab, ha, hb, he⟩ := hK.2.2.1 hs hc
  have hxv := (he x (notMem_erase _ _)).mp (by simpa [hx] using hF.1)
  obtain ⟨w, hwx, hw, hwK⟩ : ∃ w, w ≠ x ∧ w ∉ F.erase x ∧ insert w (F.erase x) ∈ K := by
    rcases hxv with rfl | rfl
    · exact ⟨b, hab.symm, hb, (he b hb).mpr (Or.inr rfl)⟩
    · exact ⟨a, hab, ha, (he a ha).mpr (Or.inl rfl)⟩
  refine ⟨insert w (F.erase x), (facet_iff hK.2.1).mpr ⟨hwK, ?_⟩, ?_, subset_insert _ _⟩
  · rw [card_insert_of_notMem hw, hc]
  · simp [hwx.symm]

private lemma delete_pure {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ} {x : V}
    (hK : NormalPseudomanifold K r) : IsPure (deleteVertex K x) r := by
  intro s hs
  obtain ⟨F, hF, hsF⟩ := extend_face hK.2.1 hs.1
  by_cases hx : x ∈ F
  · obtain ⟨G, hG, hxG, hFG⟩ := opposite_facet hK hF hx
    exact ⟨G, ⟨hG.1, hxG⟩, (subset_erase.mpr ⟨hsF, hs.2⟩).trans hFG,
      ((facet_iff hK.2.1).mp hG).2⟩
  · exact ⟨F, ⟨hF.1, hx⟩, hsF, ((facet_iff hK.2.1).mp hF).2⟩

private lemma delete_strong {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    {x : V} (hK : NormalPseudomanifold K r) : StronglyConnected (deleteVertex K x) r := by
  apply strong_of_normal (delete_complex hK.1) (delete_pure hK)
  intro s hs hc
  rw [link_delete hs.2]
  apply connected_delete_transfer
  exact remove_vertex_connected (normal_link hK hs.1) (by omega)

private lemma delete_facet_iff {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    {F : Finset V} {x : V} (hK : NormalPseudomanifold K r) :
    Facet (deleteVertex K x) F ↔ Facet K F ∧ x ∉ F := by
  rw [facet_iff (delete_pure hK), facet_iff hK.2.1]
  change ((F ∈ K ∧ x ∉ F) ∧ F.card = r) ↔ ((F ∈ K ∧ F.card = r) ∧ x ∉ F)
  tauto

private noncomputable def outside {V : Type*} [Fintype V] [DecidableEq V] (K : FaceSet V) (x : V) : Finset V := by
  classical
  exact (vertices K).filter (fun v => v ≠ x ∧ {x, v} ∉ K)

private lemma mem_outside {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {x y : V} :
    y ∈ outside K x ↔ y ∈ vertices K ∧ y ≠ x ∧ {x, y} ∉ K := by
  classical
  simp [outside]

private lemma banner_ridge_outside {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {r : ℕ} {F G : Finset V} {x : V} (hK : NormalPseudomanifold K r) (hb : Banner K r)
    (hx : {x} ∈ K) (h : FacetStep (deleteVertex K x) r F G) :
    ∃ v, v ∈ F ∩ G ∧ v ∈ outside K x := by
  classical
  by_contra! hh
  have hF := (delete_facet_iff hK).mp h.1
  have hG := (delete_facet_iff hK).mp h.2.1
  have hmu : F ∩ G ∈ K := hK.1.2 hF.1.1 inter_subset_left
  have hxm : x ∉ F ∩ G := fun hv => hF.2 (mem_inter.mp hv).1
  have hnei : ∀ v ∈ F ∩ G, {x, v} ∈ K := by
    intro v hv
    by_contra hvx
    exact hh v hv (mem_outside.mpr ⟨face_vertices hK.1 hmu hv,
      fun he => hxm (he ▸ hv), hvx⟩)
  have hcl := neighbor_clique hK.1 hmu hnei hx
  have hface : insert x (F ∩ G) ∈ K := hb.1
    (by rw [card_insert_of_notMem hxm]; exact h.2.2.2) hcl
    ⟨x, mem_insert_self _ _, by simpa [hxm] using hmu⟩
  have hfac : Facet K (insert x (F ∩ G)) := (facet_iff hK.2.1).mpr
    ⟨hface, by rw [card_insert_of_notMem hxm]; exact h.2.2.2⟩
  have he := ridge_two_facets hK hmu h.2.2.2 hF.1 hG.1 h.2.2.1
    inter_subset_left inter_subset_right _ hfac (subset_insert _ _)
  rcases he with he | he
  · exact hF.2 (he ▸ mem_insert_self x (F ∩ G))
  · exact hG.2 (he ▸ mem_insert_self x (F ∩ G))

private lemma outside_preconnected {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {r : ℕ} {x : V} (hK : NormalPseudomanifold K r) (hb : Banner K r)
    (hx : {x} ∈ K) : PreconnectedOn K (outside K x) := by
  intro a ha b hb'
  have haO := mem_outside.mp ha
  have hbO := mem_outside.mp hb'
  obtain ⟨F, hF, haF⟩ := extend_face (delete_pure (x := x) hK)
    (show {a} ∈ deleteVertex K x from ⟨mem_vertices.mp haO.1, by simpa using haO.2.1.symm⟩)
  obtain ⟨G, hG, hbG⟩ := extend_face (delete_pure (x := x) hK)
    (show {b} ∈ deleteVertex K x from ⟨mem_vertices.mp hbO.1, by simpa using hbO.2.1.symm⟩)
  have hpath := (delete_strong (x := x) hK).2 hF hG
  have htransfer : ∀ ⦃H⦄, Relation.ReflTransGen (FacetStep (deleteVertex K x) r) F H →
      ∀ ⦃v⦄, v ∈ H → v ∈ outside K x → Relation.ReflTransGen (Step K (outside K x)) a v := by
    intro H hp
    induction hp with
    | refl =>
      intro v hv hvO
      apply reach_edge ha hvO
      exact hK.1.2 hF.1.1 (by
        simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨haF (mem_singleton_self _), hv⟩)
    | @tail H I hp he ih =>
      intro v hv hvO
      obtain ⟨w, hw, hwO⟩ := banner_ridge_outside hK hb hx he
      have hrw := ih (mem_inter.mp hw).1 hwO
      have hrv : Relation.ReflTransGen (Step K (outside K x)) w v := by
        apply reach_edge hwO hvO
        exact hK.1.2 he.2.1.1.1 (by
          simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨(mem_inter.mp hw).2, hv⟩)
      exact hrw.trans hrv
  exact htransfer hpath (hbG (mem_singleton_self _)) hb'

private lemma reroute_on {V : Type*} [DecidableEq V] {K : FaceSet V} {x : V} {U : Finset V} (hc : PreconnectedOn K U)
    (hr : ∀ ⦃a b⦄, Step K U x a → Step K U x b →
      Relation.ReflTransGen (Step K (U.erase x)) a b) : PreconnectedOn K (U.erase x) := by
  intro a ha b hb
  have hax : a ≠ x := (mem_erase.mp ha).1
  have hreach := hc (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  have hh : ∀ ⦃v⦄, Relation.ReflTransGen (Step K U) a v →
      (v ≠ x → Relation.ReflTransGen (Step K (U.erase x)) a v) ∧
      (v = x → ∃ w, Step K U x w ∧ Relation.ReflTransGen (Step K (U.erase x)) a w) := by
    intro v hv
    induction hv with
    | refl => exact ⟨fun _ => .refl, fun he => False.elim (hax he)⟩
    | @tail u v hpath he ih =>
      constructor
      · intro hvx
        by_cases hux : u = x
        · obtain ⟨w, hw, haw⟩ := ih.2 hux
          exact haw.trans (hr hw (hux ▸ he))
        · exact (ih.1 hux).tail ⟨mem_erase.mpr ⟨hux, he.1⟩,
            mem_erase.mpr ⟨hvx, he.2.1⟩, he.2.2⟩
      · intro hvx
        have hux : u ≠ x := by intro hux; exact he.2.2.1 (hux.trans hvx.symm)
        exact ⟨u, hvx ▸ step_symm he, ih.1 hux⟩
  exact (hh hreach).1 (mem_erase.mp hb).1

private lemma local_connectivity {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {k : ℤ}
    (hc : ConnectedOn K (vertices K))
    (hcard : k < (vertices K).card)
    (hloc : ∀ S : Finset V, S ⊆ vertices K → (S.card : ℤ) < k →
      ∀ x ∈ S, ∀ a ∈ vertices K \ S, ∀ b ∈ vertices K \ S,
        {x, a} ∈ K → {x, b} ∈ K →
        Relation.ReflTransGen (Step K (vertices K \ S)) a b) : VertexConnected K k := by
  refine ⟨hcard, ?_⟩
  intro S
  induction S using Finset.induction_on with
  | empty => intro hS hsize; simpa using hc
  | @insert x S hx ih =>
    intro hS hsize
    have hsub : S ⊆ vertices K := (subset_insert _ _).trans hS
    have hsizeS : (S.card : ℤ) < k := by
      rw [card_insert_of_notMem hx] at hsize
      omega
    have hcS := ih hsub hsizeS
    have heq : vertices K \ insert x S = (vertices K \ S).erase x := by
      ext v
      simp only [mem_sdiff, mem_insert, mem_erase, not_or]
      tauto
    refine ⟨deletion_nonempty (by omega), ?_⟩
    rw [heq]
    apply reroute_on hcS.2
    intro a b ha hb
    have haS : a ∈ vertices K \ insert x S := by
      rw [heq]
      exact mem_erase.mpr ⟨ha.2.2.1.symm, ha.2.1⟩
    have hbS : b ∈ vertices K \ insert x S := by
      rw [heq]
      exact mem_erase.mpr ⟨hb.2.2.1.symm, hb.2.1⟩
    have hh := hloc (insert x S) hS hsize x (mem_insert_self _ _) a haS b hbS
      ha.2.2.2 hb.2.2.2
    simpa [heq] using hh

private lemma connected_mono {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {k l : ℤ}
    (h : VertexConnected K k) (hl : l ≤ k) :
    VertexConnected K l := by
  refine ⟨lt_of_le_of_lt hl h.1, ?_⟩
  intro S hS hc
  exact h.2 S hS (lt_of_lt_of_le hc hl)

private lemma link_deletion_lift {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {x y z : V} (hK : IsComplex K) {S : Finset V}
    (h : Relation.ReflTransGen (Step (link K {x})
      (vertices (link K {x}) \ (S ∩ vertices (link K {x})))) y z) :
    Relation.ReflTransGen (Step K (vertices K \ S)) y z := by
  apply reach_mono (fun _ ht => link_face hK ht) _ h
  intro v hv
  have hh := mem_sdiff.mp hv
  refine mem_sdiff.mpr ⟨link_vertices_subset hK hh.1, ?_⟩
  intro hvS
  exact hh.2 (mem_inter.mpr ⟨hvS, hh.1⟩)

private lemma deleted_neighbor_mem {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {x y : V} {S : Finset V} (hy : y ∈ vertices K \ S)
    (hx : x ∈ S) (hxy : {x, y} ∈ K) :
    y ∈ vertices (link K {x}) \ (S ∩ vertices (link K {x})) := by
  have hyS := mem_sdiff.mp hy
  have hyx : y ≠ x := by intro he; exact hyS.2 (he ▸ hx)
  exact mem_sdiff.mpr ⟨mem_vertex_link.mpr ⟨hyx, hxy⟩,
    fun hh => hyS.2 (mem_inter.mp hh).1⟩

private lemma card_link_deletion {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {x : V} {S : Finset V}
    (hx : x ∈ S) :
    (S ∩ vertices (link K {x})).card + 1 ≤ S.card := by
  have hxL : x ∉ S ∩ vertices (link K {x}) := fun h => vertex_not_in_link (mem_inter.mp h).2
  have hh := card_le_card (insert_subset_iff.mpr ⟨hx, inter_subset_left⟩ :
    insert x (S ∩ vertices (link K {x})) ⊆ S)
  rw [card_insert_of_notMem hxL] at hh
  exact hh

private lemma banner_connected {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V} {r : ℕ}
    (hK : NormalPseudomanifold K r) (hr : 2 ≤ r) (hb : Banner K r) :
    VertexConnected K (2 * (r : ℤ) - 2) := by
  induction r using Nat.strong_induction_on generalizing K with
  | ind r ih =>
    by_cases hr2 : r = 2
    · subst r
      exact rank_two_connected hK
    have hr3 : 3 ≤ r := by omega
    have hlink : ∀ x ∈ vertices K,
        VertexConnected (link K {x}) (2 * (r : ℤ) - 4) := by
      intro x hx
      have hl := normal_link hK (mem_vertices.mp hx)
      have hlb := banner_link hK.1 hK.2.1 hb hr3 (mem_vertices.mp hx)
      have hh := ih (r - 1) (by omega) (by simpa using hl) (by omega) hlb
      have he : 2 * ((r - 1 : ℕ) : ℤ) - 2 = 2 * (r : ℤ) - 4 := by omega
      simpa [he] using hh
    have hcard : 2 * (r : ℤ) - 2 < (vertices K).card := by
      obtain ⟨x, hx⟩ := vertices_nonempty hK.1 hK.2.1 (by omega)
      have hl := hlink x hx
      have hn : (vertices (link K {x})).Nonempty := card_pos.mp (by have := hl.1; omega)
      obtain ⟨y, hy⟩ := hn
      have hxy := mem_vertex_link.mp hy
      obtain ⟨w, hwV, hwx, _, _, hxw⟩ := banner_neighbor_outside hK hb hxy.1.symm hxy.2
      have hwL : w ∉ vertices (link K {x}) := fun hw => hxw (mem_vertex_link.mp hw).2
      have hxwL : x ∉ insert w (vertices (link K {x})) := by simp [hwx.symm, vertex_not_in_link]
      have hsub : insert x (insert w (vertices (link K {x}))) ⊆ vertices K :=
        insert_subset_iff.mpr ⟨hx, insert_subset_iff.mpr ⟨hwV, link_vertices_subset hK.1⟩⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hxwL, card_insert_of_notMem hwL] at hc
      have := hl.1
      omega
    apply local_connectivity (connected_normal hK hr) hcard
    intro S hS hcS x hxS a ha b hb' hxa hxb
    have hxV := hS hxS
    have hl := hlink x hxV
    have haL := deleted_neighbor_mem ha hxS hxa
    have hbL := deleted_neighbor_mem hb' hxS hxb
    let T := S ∩ vertices (link K {x})
    have hTS : T ⊆ S := inter_subset_left
    have hTL : T ⊆ vertices (link K {x}) := inter_subset_right
    have hTcard := card_link_deletion (K := K) hxS
    by_cases hsmall : (T.card : ℤ) < 2 * (r : ℤ) - 4
    · exact link_deletion_lift hK.1 ((hl.2 T hTL hsmall).2 haL hbL)
    have hxe : x ∉ T := fun h => vertex_not_in_link (hTL h)
    have hTeq : insert x T = S := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxS, hTS⟩)
      (by rw [card_insert_of_notMem hxe]; omega)
    have hOS : outside K x ⊆ vertices K \ S := by
      intro v hv
      have hvO := mem_outside.mp hv
      refine mem_sdiff.mpr ⟨hvO.1, ?_⟩
      rw [← hTeq]
      intro hh
      rcases mem_insert.mp hh with hh | hh
      · exact hvO.2.1 hh
      · exact hvO.2.2 (mem_vertex_link.mp (hTL hh)).2
    have hax : x ≠ a := fun he => (mem_sdiff.mp ha).2 (he ▸ hxS)
    have hbx : x ≠ b := fun he => (mem_sdiff.mp hb').2 (he ▸ hxS)
    obtain ⟨u, huV, hux, hua, hau, hxu⟩ := banner_neighbor_outside hK hb hax hxa
    obtain ⟨w, hwV, hwx, hwb, hbw, hxw⟩ := banner_neighbor_outside hK hb hbx hxb
    have huO := mem_outside.mpr ⟨huV, hux, hxu⟩
    have hwO := mem_outside.mpr ⟨hwV, hwx, hxw⟩
    have hp := (outside_preconnected hK hb (mem_vertices.mp hxV)) huO hwO
    exact (reach_edge ha (hOS huO) hau).trans
      ((reach_mono (fun _ h => h) hOS hp).trans
        (reach_edge (hOS hwO) hb' (by simpa [pair_comm] using hbw)))

private lemma banner_number_link {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ} {x : V}
    (hp : IsPure K r) (_hx : {x} ∈ K) (hb : 0 < bannerNumber K r) :
    bannerNumber (link K {x}) (r - 1) ≤ bannerNumber K r - 1 := by
  apply banner_number_le
  intro t ht hc
  have htx : x ∉ t := by simpa using ht.1
  have hcard : (t ∪ {x}).card = bannerNumber K r := by
    rw [card_union_of_disjoint ht.1, card_singleton, hc]
    omega
  have hh := banner_number_property hp (t ∪ {x}) ht.2 hcard
  rw [link_link ht.1]
  have he : r - 1 - (bannerNumber K r - 1) = r - bannerNumber K r := by omega
  simpa [he] using hh

private lemma triangle_rank_le_two {V : Type*} {K : FaceSet V} {r : ℕ}
    (hK : IsComplex K) (hp : IsPure K r) (ht : IsTriangle K) : r ≤ 2 := by
  obtain ⟨F, hF⟩ := exists_facet hK hp
  obtain ⟨s, _, hs⟩ := ht
  have hh := (hs F).mp hF.1 |>.2
  have := (facet_iff hp).mp hF |>.2
  omega

private lemma banner_zero {V : Type*} [DecidableEq V] {K : FaceSet V} {r : ℕ}
    (hK : IsComplex K) (hp : IsPure K r) (hr : 3 ≤ r)
    (hb : bannerNumber K r = 0) : Banner K r := by
  have hh := banner_number_property hp ∅ hK.1 (by simp [hb])
  simp only [hb, Nat.sub_zero, link_empty] at hh
  rcases hh with hh | hh
  · exact hh
  · have := triangle_rank_le_two hK hp hh
    omega

private lemma connectivity_interpolation {V : Type*} [Fintype V] [DecidableEq V] {K : FaceSet V}
    {r : ℕ} (hK : NormalPseudomanifold K r) (hr : 2 ≤ r) :
    VertexConnected K (2 * (r : ℤ) - 2 - (bannerNumber K r : ℤ)) := by
  induction r using Nat.strong_induction_on generalizing K with
  | ind r ih =>
    by_cases hr2 : r = 2
    · subst r
      exact connected_mono (rank_two_connected hK) (by omega)
    have hr3 : 3 ≤ r := by omega
    by_cases hb0 : bannerNumber K r = 0
    · have hh := banner_connected hK hr (banner_zero hK.1 hK.2.1 hr3 hb0)
      simpa [hb0] using hh
    have hbpos : 0 < bannerNumber K r := by omega
    let k : ℤ := 2 * (r : ℤ) - 2 - (bannerNumber K r : ℤ)
    have hlink : ∀ x ∈ vertices K, VertexConnected (link K {x}) (k - 1)
        := by
      intro x hx
      have hl := normal_link hK (mem_vertices.mp hx)
      have hbl := banner_number_link hK.2.1 (mem_vertices.mp hx) hbpos
      have hh := ih (r - 1) (by omega) (by simpa using hl) (by omega)
      apply connected_mono hh
      dsimp [k]
      omega
    have hcard : k < (vertices K).card := by
      obtain ⟨x, hx⟩ := vertices_nonempty hK.1 hK.2.1 (by omega)
      have hl := hlink x hx
      have hc := card_le_card (insert_subset_iff.mpr ⟨hx, link_vertices_subset hK.1⟩ :
        insert x (vertices (link K {x})) ⊆ vertices K)
      rw [card_insert_of_notMem vertex_not_in_link] at hc
      have := hl.1
      omega
    apply local_connectivity (connected_normal hK hr) hcard
    intro S hS hcS x hxS a ha b hb hxa hxb
    have hl := hlink x (hS hxS)
    have haL := deleted_neighbor_mem ha hxS hxa
    have hbL := deleted_neighbor_mem hb hxS hxb
    have hc := card_link_deletion (K := K) hxS
    exact link_deletion_lift hK.1 ((hl.2 (S ∩ vertices (link K {x})) inter_subset_right
      (by omega)).2 haL hbL)

private theorem vertexConnected_two_mul_sub_bannerNumber {V : Type*} [Fintype V] [DecidableEq V]
    (K : FaceSet V) (d : ℕ)
    (hK : NormalPseudomanifold K (d + 1)) :
    VertexConnected K (2 * (d : ℤ) - (bannerNumber K (d + 1) : ℤ)) := by
  by_cases hd0 : d = 0
  · subst d
    have hn := vertices_nonempty hK.1 hK.2.1 (by omega)
    constructor
    · have := hn.card_pos
      omega
    · intro S hS hc
      omega
  have hh := connectivity_interpolation hK (by omega)
  have he : 2 * (d : ℤ) - (bannerNumber K (d + 1) : ℤ) =
      2 * ((d + 1 : ℕ) : ℤ) - 2 - (bannerNumber K (d + 1) : ℤ) := by omega
  rw [he]
  exact hh

private theorem reachable_induce_of_steps {V : Type*} [DecidableEq V] {K : FaceSet V}
    {U : Finset V} {x y : V} (h : Relation.ReflTransGen (Step K U) x y) (hx : x ∈ U) (hy : y ∈ U) :
    ((skeleton K).induce (U : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact .tail (ih hst.1) hst.2.2

/-- For a nonempty vertex set `U`, connectivity of the induced subgraph of the 1-skeleton is
`ConnectedOn`. -/
private theorem connectedOn_iff_connected_induce {V : Type*} [DecidableEq V] {K : FaceSet V} (U : Finset V) :
    ConnectedOn K U ↔ ((skeleton K).induce (U : Set V)).Connected := by
  constructor
  · rintro ⟨⟨u, hu⟩, hpre⟩
    have : Nonempty (U : Set V) := ⟨⟨u, hu⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    exact reachable_induce_of_steps (hpre (mem_coe.mp a.2) (mem_coe.mp b.2)) (mem_coe.mp a.2) (mem_coe.mp b.2)
  · intro hc
    obtain ⟨⟨u, hu⟩⟩ := hc.nonempty
    refine ⟨⟨u, hu⟩, fun x hx y hy => ?_⟩
    have hr := (hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩)
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have key : ∀ {b : (U : Set V)},
        Relation.ReflTransGen ((skeleton K).induce (U : Set V)).Adj ⟨x, hx⟩ b →
          Relation.ReflTransGen (Step K U) x b := by
      intro b hb
      induction hb with
      | refl => exact .refl
      | @tail c e _ hce ih =>
        exact .tail ih ⟨Finset.mem_coe.mp c.2, Finset.mem_coe.mp e.2, hce.1, hce.2⟩
    exact key hr

/-- With every element of `V` a vertex of `K`, `VertexConnected K k` for `k = (n : ℤ)` is the
shared predicate `SimpleGraph.IsVertexConnected n` for the 1-skeleton. Uses only the
definition of `SimpleGraph.IsVertexConnected`. -/
private theorem vertexConnected_natCast_iff {V : Type*} [Fintype V] [DecidableEq V]
    {K : FaceSet V} (hV : ∀ v : V, {v} ∈ K) (n : ℕ) :
    VertexConnected K (n : ℤ) ↔ (skeleton K).IsVertexConnected n := by
  have hvert : vertices K = univ := by
    ext v
    simp [mem_vertices, hV v]
  unfold SimpleGraph.IsVertexConnected
  simp only [VertexConnected, hvert, card_univ, Nat.cast_lt, subset_univ, true_implies]
  refine and_congr Iff.rfl (forall_congr' fun S => ?_)
  have hset : ((univ \ S : Finset V) : Set V) = (S : Set V)ᶜ := by
    ext v
    simp
  rw [connectedOn_iff_connected_induce, hset]

private theorem facesWithEmpty_isVertexConnected {V : Type*} [Fintype V] [DecidableEq V] (K : FaceSet V) (d : ℕ)
    (hV : ∀ v : V, {v} ∈ K) (hK : NormalPseudomanifold K (d + 1)) :
    (skeleton K).IsVertexConnected (2 * d - bannerNumber K (d + 1)) := by
  have h := vertexConnected_two_mul_sub_bannerNumber K d hK
  rw [← vertexConnected_natCast_iff hV]
  by_cases hle : bannerNumber K (d + 1) ≤ 2 * d
  · have : ((2 * d - bannerNumber K (d + 1) : ℕ) : ℤ) =
        2 * (d : ℤ) - (bannerNumber K (d + 1) : ℤ) := by omega
    rw [this]
    exact h
  · have h0 : 2 * d - bannerNumber K (d + 1) = 0 := by omega
    rw [h0]
    refine ⟨?_, fun S _ hS => by simp at hS; omega⟩
    have hn := vertices_nonempty hK.1 hK.2.1 (by omega)
    have := hn.card_pos
    simp only [Nat.cast_zero]
    omega

open PreAbstractSimplicialComplex

private def facesWithEmpty {V : Type*} (K : PreAbstractSimplicialComplex V) : FaceSet V :=
  insert ∅ K.faces

private theorem mem_facesWithEmpty {V : Type*} {s : Finset V} {K : PreAbstractSimplicialComplex V} :
    s ∈ facesWithEmpty K ↔ s = ∅ ∨ s ∈ K :=
  Iff.rfl

private theorem facesWithEmpty_isComplex {V : Type*} (K : PreAbstractSimplicialComplex V) :
    IsComplex (facesWithEmpty K) := by
  refine ⟨Or.inl rfl, ?_⟩
  intro s hs t hts
  rcases hs with rfl | hs
  · exact Or.inl (subset_empty.mp hts)
  · by_cases ht : t.Nonempty
    · exact Or.inr ((K.isRelLowerSet_faces hs).2 hts ht)
    · exact Or.inl (not_nonempty_iff_eq_empty.mp ht)

private theorem facesWithEmpty_link {V : Type*} [DecidableEq V] {s : Finset V} {K : PreAbstractSimplicialComplex V}
    (hs : s ∈ facesWithEmpty K) :
    facesWithEmpty (K.link s) = link (facesWithEmpty K) s := by
  ext t
  change t ∈ facesWithEmpty (K.link s) ↔ Disjoint t s ∧ t ∪ s ∈ facesWithEmpty K
  by_cases ht : t.Nonempty
  · have hts : (t ∪ s).Nonempty := ht.mono subset_union_left
    simp only [mem_facesWithEmpty, ht.ne_empty, false_or, mem_link_iff, ht, true_and, hts.ne_empty]
  · obtain rfl := not_nonempty_iff_eq_empty.mp ht
    exact ⟨fun _ => ⟨by simp, by simpa only [empty_union] using hs⟩, fun _ => Or.inl rfl⟩

private theorem skeleton_facesWithEmpty {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    skeleton (facesWithEmpty K) = K.oneSkeleton := by
  ext x y
  simp only [skeleton, mem_facesWithEmpty, insert_ne_empty, false_or, oneSkeleton_adj]

private theorem clique_facesWithEmpty_iff {V : Type*} [DecidableEq V] {s : Finset V}
    {K : PreAbstractSimplicialComplex V} :
    Clique (facesWithEmpty K) s ↔
      K.oneSkeleton.IsClique (s : Set V) ∧ ∀ x ∈ s, ({x} : Finset V) ∈ K := by
  have pair_mem (x y : V) : ({x, y} : Finset V) ∈ facesWithEmpty K ↔ {x, y} ∈ K := by
    simp [mem_facesWithEmpty]
  constructor
  · intro h
    refine ⟨fun x hx y hy hxy => oneSkeleton_adj.mpr ⟨hxy, (pair_mem x y).mp (h hx hy)⟩, ?_⟩
    intro x hx
    simpa using (pair_mem x x).mp (h hx hx)
  · rintro ⟨h, hv⟩ x hx y hy
    apply (pair_mem x y).mpr
    by_cases hxy : x = y
    · subst y
      simpa using hv x hx
    · exact (oneSkeleton_adj.mp (h hx hy hxy)).2

private theorem banner_facesWithEmpty_iff {V : Type*} [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (r : ℕ) :
    Banner (facesWithEmpty K) r ↔ K.IsBanner r := by
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h _ hc hcl hv => h hc (clique_facesWithEmpty_iff.mpr ⟨hcl, hv⟩),
    fun h _ hc hcl => h hc (clique_facesWithEmpty_iff.mp hcl).1
      (clique_facesWithEmpty_iff.mp hcl).2⟩

private theorem triangle_facesWithEmpty_iff {V : Type*} (K : PreAbstractSimplicialComplex V) :
    IsTriangle (facesWithEmpty K) ↔ K.IsTriangleBoundary := by
  constructor
  · rintro ⟨s, hc, h⟩
    refine ⟨s, hc, fun t => ?_⟩
    constructor
    · intro ht
      exact ⟨(K.isRelLowerSet_faces ht).1, (h t).mp (Or.inr ht)⟩
    · rintro ⟨ht, hsub, hc⟩
      exact ((h t).mpr ⟨hsub, hc⟩).resolve_left ht.ne_empty
  · rintro ⟨s, hc, h⟩
    refine ⟨s, hc, fun t => ?_⟩
    constructor
    · rintro (rfl | ht)
      · simp
      · exact ((h t).mp ht).2
    · intro ht
      by_cases hne : t.Nonempty
      · exact Or.inr ((h t).mpr ⟨hne, ht⟩)
      · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)

private theorem bannerNumber_facesWithEmpty {V : Type*} [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (r : ℕ) :
    bannerNumber (facesWithEmpty K) r = K.bannerNumber r := by
  unfold bannerNumber PreAbstractSimplicialComplex.bannerNumber
  congr 1
  ext j
  change (∀ s ∈ facesWithEmpty K, s.card = j →
    Banner (link (facesWithEmpty K) s) (r - j) ∨ IsTriangle (link (facesWithEmpty K) s)) ↔
    (∀ s ∈ facesWithEmpty K, s.card = j →
      (K.link s).IsBanner (r - j) ∨ (K.link s).IsTriangleBoundary)
  constructor <;> intro h s hs hc <;>
    simpa only [← facesWithEmpty_link hs, banner_facesWithEmpty_iff, triangle_facesWithEmpty_iff]
      using h s hs hc

private theorem connectedOn_facesWithEmpty_iff {V : Type*} [Fintype V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) :
    ConnectedOn (facesWithEmpty K) (vertices (facesWithEmpty K)) ↔
      (K.oneSkeleton.induce {v | {v} ∈ K}).Connected := by
  rw [connectedOn_iff_connected_induce, skeleton_facesWithEmpty]
  have hset : (vertices (facesWithEmpty K) : Set V) = {v | {v} ∈ K} := by
    ext v
    simp [mem_vertices, mem_facesWithEmpty]
  rw [hset]

private theorem normal_facesWithEmpty_iff {V : Type*} [Fintype V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (r : ℕ) :
    NormalPseudomanifold (facesWithEmpty K) r ↔ K.IsNormalPseudomanifold r := by
  have extend_mem (v : V) (s : Finset V) : insert v s ∈ facesWithEmpty K ↔ insert v s ∈ K := by
    simp [mem_facesWithEmpty]
  constructor
  · intro h
    refine ⟨h.2.1, ?_, h.2.2.2.1, ?_⟩
    · intro s hs hc
      simpa only [extend_mem] using h.2.2.1 hs hc
    · intro s hs hc
      simpa only [← facesWithEmpty_link hs, connectedOn_facesWithEmpty_iff]
        using h.2.2.2.2 hs hc
  · intro h
    refine ⟨facesWithEmpty_isComplex K, h.1, ?_, h.2.2.1, ?_⟩
    · intro s hs hc
      simpa only [extend_mem] using h.2.1 hs hc
    · intro s hs hc
      rw [← facesWithEmpty_link hs, connectedOn_facesWithEmpty_iff]
      exact h.2.2.2 hs hc

end PseudomanifoldProof

public section

open PseudomanifoldProof

namespace PreAbstractSimplicialComplex

/-- In the 1-skeleton of a rank-two normal pseudomanifold, every non-isolated vertex
has exactly two neighbors. -/
theorem IsNormalPseudomanifold.isCycles_oneSkeleton {V : Type*} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (hK : K.IsNormalPseudomanifold 2) :
    K.oneSkeleton.IsCycles := by
  intro v hv
  obtain ⟨w, hw⟩ := hv
  have hvK : ({v} : Finset V) ∈ K :=
    (K.isRelLowerSet_faces hw.2).2 (by simp) (singleton_nonempty v)
  obtain ⟨a, b, hab, ha, hb, he⟩ := hK.2.1 (Or.inr hvK) (by simp)
  apply Set.ncard_eq_two.mpr
  refine ⟨a, b, hab, ?_⟩
  ext u
  simp only [SimpleGraph.mem_neighborSet, oneSkeleton_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hau : a ≠ v := by simpa using ha
  have hbu : b ≠ v := by simpa using hb
  constructor
  · intro hu
    apply (he u (by simpa using hu.1.symm)).mp
    simpa [pair_comm] using hu.2
  · intro hu
    have huv : u ≠ v := by rcases hu with rfl | rfl <;> assumption
    refine ⟨huv.symm, ?_⟩
    simpa [pair_comm] using (he u (by simpa using huv)).mpr hu

/-- Two neighbors of a vertex of a finite rank-two normal pseudomanifold can be joined
in the 1-skeleton on the actual vertices after deleting that vertex. -/
theorem IsNormalPseudomanifold.cycle_two_step_avoid {V : Type*} [Finite V] [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {x y z : V} (hK : K.IsNormalPseudomanifold 2)
    (hxy : K.oneSkeleton.Adj x y) (hxz : K.oneSkeleton.Adj x z) :
    (K.oneSkeleton.induce {v : V | {v} ∈ K ∧ v ≠ x}).Reachable
      ⟨y, (K.isRelLowerSet_faces hxy.2).2 (by simp) (singleton_nonempty _), hxy.1.symm⟩
      ⟨z, (K.isRelLowerSet_faces hxz.2).2 (by simp) (singleton_nonempty _), hxz.1.symm⟩ := by
  let _ := Fintype.ofFinite V
  let L := facesWithEmpty K
  have hL := (normal_facesWithEmpty_iff K 2).mpr hK
  have hyz := PseudomanifoldProof.cycle_two_step_avoid (x := x) (y := y) (z := z) hL
    (by rwa [skeleton_facesWithEmpty]) (by rwa [skeleton_facesWithEmpty])
  have hset : ((↑((vertices L).erase x)) : Set V) = {v | {v} ∈ K ∧ v ≠ x} := by
    ext v
    simp [L, mem_vertices, mem_facesWithEmpty, and_comm]
  have hy : y ∈ (vertices L).erase x := by
    rw [← mem_coe, hset]
    exact ⟨(K.isRelLowerSet_faces hxy.2).2 (by simp) (singleton_nonempty _), hxy.1.symm⟩
  have hz : z ∈ (vertices L).erase x := by
    rw [← mem_coe, hset]
    exact ⟨(K.isRelLowerSet_faces hxz.2).2 (by simp) (singleton_nonempty _), hxz.1.symm⟩
  let f : ((skeleton L).induce (↑((vertices L).erase x) : Set V)) →g
      (K.oneSkeleton.induce {v : V | {v} ∈ K ∧ v ≠ x}) :=
    { toFun := fun v => ⟨v.val, hset ▸ v.prop⟩
      map_rel' := fun h => (skeleton_facesWithEmpty K) ▸ h }
  exact (reachable_induce_of_steps hyz hy hz).map f

/-- The 1-skeleton of a finite rank-two normal pseudomanifold, induced on its actual
vertices, is 2-vertex-connected. -/
theorem IsNormalPseudomanifold.isVertexConnected_two_induce {V : Type*} [Finite V]
    [DecidableEq V] {K : PreAbstractSimplicialComplex V} [Fintype {v : V // ({v} : Finset V) ∈ K}]
    (hK : K.IsNormalPseudomanifold 2) :
    (K.oneSkeleton.induce {v : V | {v} ∈ K}).IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  let L := facesWithEmpty K
  have hL := rank_two_connected ((normal_facesWithEmpty_iff K 2).mpr hK)
  let A := {v : V | ({v} : Finset V) ∈ K}
  have hver : ∀ v : V, v ∈ vertices L ↔ v ∈ A := by
    intro v
    simp [L, A, mem_vertices, mem_facesWithEmpty]
  refine ⟨?_, fun S hS => ?_⟩
  · have hc := hK.le_encard_vertices (by decide)
    change (3 : ℕ∞) ≤ A.encard at hc
    rw [← Set.coe_fintypeCard] at hc
    exact Nat.succ_le_iff.mp (by exact_mod_cast hc)
  · let e : A ↪ V := Function.Embedding.subtype _
    have hmap (v : A) : v.val ∈ S.map e ↔ v ∈ S := by
      change e v ∈ S.map e ↔ v ∈ S
      exact mem_map' e
    have hsub : S.map e ⊆ vertices L := by
      intro v hv
      obtain ⟨w, _, rfl⟩ := mem_map.mp hv
      exact (hver w).mpr w.prop
    have hcard : ((S.map e).card : ℤ) < 2 := by
      rw [card_map]
      exact_mod_cast hS
    have hconn := (connectedOn_iff_connected_induce _).mp (hL.2 (S.map e) hsub hcard)
    rw [skeleton_facesWithEmpty] at hconn
    let f : (K.oneSkeleton.induce (↑(vertices L \ S.map e) : Set V)) →g
        ((K.oneSkeleton.induce A).induce (↑S : Set A)ᶜ) :=
      { toFun := fun v =>
          let h := mem_sdiff.mp (mem_coe.mp v.prop)
          ⟨⟨v.val, (hver v).mp h.1⟩, fun hv => h.2 ((hmap _).mpr (mem_coe.mp hv))⟩
        map_rel' := fun he => he }
    refine hconn.map f fun v => ?_
    refine ⟨⟨v.val.val, mem_coe.mpr (mem_sdiff.mpr
      ⟨(hver _).mpr v.val.prop, fun hv => v.prop (mem_coe.mpr ((hmap _).mp hv))⟩)⟩, rfl⟩

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- **Björner–Vorwerk, Theorem 1.1.** For a finite vertex type, the graph of a `d`-dimensional normal simplicial
pseudomanifold is `(2 * d - b)`-vertex-connected, where `b` is its banner number.
The subtraction is on natural numbers, so the dimension-zero bound is zero. -/
theorem oneSkeleton_isVertexConnected {V : Type*} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (d : ℕ)
    (hK : K.toPreAbstractSimplicialComplex.IsNormalPseudomanifold (d + 1)) :
    K.toPreAbstractSimplicialComplex.oneSkeleton.IsVertexConnected
      (2 * d - K.toPreAbstractSimplicialComplex.bannerNumber (d + 1)) := by
  let L := K.toPreAbstractSimplicialComplex
  have h := facesWithEmpty_isVertexConnected (facesWithEmpty L) d
    (fun v => Or.inr (K.singleton_mem v)) ((normal_facesWithEmpty_iff L (d + 1)).mpr hK)
  simpa only [skeleton_facesWithEmpty, bannerNumber_facesWithEmpty] using h

end AbstractSimplicialComplex
