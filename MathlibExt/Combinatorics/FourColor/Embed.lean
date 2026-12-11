/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/embed.v` in https://github.com/math-comp/fourcolor:
(c) Copyright 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.EmbedKernel
public import MathlibExt.Combinatorics.FourColor.BirkhoffMinimal

/-!
# The embedding lemma

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`embed.v`).

This is the crux of the four colour theorem: a C-reducible embeddable configuration `Gc` with
ring `rc` cannot be preembedded in a minimal counterexample `Gm` satisfying Birkhoff's theorem.
The preembedding `h` of the kernel of `rc` is extended to an injective embedding `embedMap` of
the darts off `rc` that commutes with `edge` and `node`; `Gm` is then the patch of the
configuration disk and a remainder map (`EmbedPatch.lean`), and a contract colouring of `Gm`
gives, by C-reducibility, matching colourings of both pieces, hence a colouring of `Gm`.

## Main statements

* `Hypermap.embedMap`, `Hypermap.embedMap_edge`, `Hypermap.embedMap_node`,
  `Hypermap.embedMap_inj`: the extended embedding.
* `Hypermap.not_embed_reducible_of_birkhoff`: Gonthier's `not_embed_reducible`, assuming
  Birkhoff's theorem for `Gm`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

variable {Gm Gc : Hypermap} {rc cc : List Gc.Dart} {h : Gc.Dart → Gm.Dart}

theorem eq_of_cface_of_coloring {G : Hypermap} {k : G.Dart → Color}
    (hk : ∀ x, k (G.face x) = k x) {a b : G.Dart} (hab : G.cface a b) : k a = k b := by
  obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 hab
  clear hab
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', hk]
    exact ih

open Classical in
/-- Gonthier's `embed`: the extension of the preembedding `h` from the kernel of `rc` to the
darts off `rc`, defined case by case from the dart of the kernel among `x`, `edge x`, `node x`
and `node (edge x)`. -/
noncomputable def embedMap (rc : List Gc.Dart) (h : Gc.Dart → Gm.Dart) (x : Gc.Dart) :
    Gm.Dart :=
  if Gc.kernel rc x then h x
  else if Gc.kernel rc (Gc.edge x) then Gm.edge (h (Gc.edge x))
  else if Gc.kernel rc (Gc.node x) then Gm.face (Gm.edge (h (Gc.node x)))
  else Gm.edge (Gm.node (Gm.node (h (Gc.node (Gc.edge x)))))

section Embedding

variable (hm : Gm.MinimalCounterExample) (he : Gc.Embeddable rc)
  (hpre : Preembedding {x | Gc.kernel rc x} h) (hB : Gm.BirkhoffProperty)

include hm he hpre hB in
/-- Gonthier's `pre_embed_inj`: the preembedding is injective on the kernel. -/
theorem preembedding_inj {x y : Gc.Dart} (hx : Gc.kernel rc x) (hy : Gc.kernel rc y)
    (e : h x = h y) : x = y := by
  have e2c := he.plain.edge_edge
  have keex : Gc.kernel rc (Gc.edge (Gc.edge x)) := by rw [e2c]; exact hx
  obtain ⟨p, ⟨xRp, Lp, ntp⟩, -, p_ac⟩ :=
    hpre.simple_path (fun t => Gc.kernel_face rc t) (Gc.edge x) y keex hy
  obtain ⟨z1, p', rfl⟩ := List.exists_cons_of_ne_nil ntp
  have xFz1 : Gc.cface x z1 := by
    have := (List.isChain_cons_cons.1 xRp).1
    change Gc.cface (Gc.edge (Gc.edge x)) z1 at this
    rwa [e2c] at this
  rcases p' with _ | ⟨z2, p''⟩
  · exact cface_inj_preembedding hpre hx (cface_trans xFz1 (by simpa using Lp)) e
  · have z1Rz2 : Gc.rlink z1 z2 :=
      (List.isChain_cons_cons.1 (List.isChain_cons_cons.1 xRp).2).1
    obtain ⟨-, hc_z1⟩ := p_ac z1 List.mem_cons_self
    have ac_z2 := (p_ac z2 (by simp)).1
    have hxFhz1 : Gm.cface (h y) (h z1) := by
      rw [← e]
      exact cface_preembedding hpre hx xFz1
    obtain ⟨t, yFt, Dht⟩ := exists_cface_preembedding hpre hy hxFhz1
    have ac_t : Gc.kernel rc t := kernel_of_cface hy yFt
    have ac_ez1 : Gc.kernel rc (Gc.edge z1) := kernel_of_cface ac_z2 (cface_symm z1Rz2)
    have e1 : Gc.edge t = Gc.edge z1 :=
      embed_full hm he hpre hB ac_t ac_ez1 (by rw [Dht]; exact hc_z1.symm)
    refine cface_inj_preembedding hpre hx (cface_trans xFz1 (cface_symm ?_)) e
    rw [← Gc.edge_injective e1]
    exact yFt

include he hpre in
/-- Gonthier's `embed_cases`: one of `x`, `edge x`, `node x`, `node (edge x)` is in the
kernel. -/
theorem embed_cases (x : Gc.Dart) :
    (Gc.kernel rc x ∨ Gc.kernel rc (Gc.edge x)) ∨
      Gc.kernel rc (Gc.node x) ∨ Gc.kernel rc (Gc.node (Gc.edge x)) := by
  have in_bc : ∀ x, x ∉ rc →
      (Gc.kernel rc x ∨ Gc.kernel rc (Gc.edge x)) ∨ Gc.kernel rc (Gc.node x) := by
    intro x hx
    by_cases hex : Gc.edge x ∈ rc
    · by_cases henx : Gc.edge (Gc.node x) ∈ rc
      · exfalso
        have hfx : Gc.face x ∈ rc := (ring_face_mem_iff he x).2 hex
        have e1 : Gc.face x = Gc.edge (Gc.node x) := he.simple.eq_of_cface hfx henx
          (cface_trans (cface_symm (Gc.cface_face x)) (cface_symm (cface_edge_node x)))
        have hper : Function.IsPeriodicPt Gc.face 2 (Gc.face x) := by
          change Gc.face (Gc.face (Gc.face x)) = Gc.face x
          rw [e1, Gc.face_edge_node]
          exact e1
        have h1 := hper.minimalPeriod_le (by norm_num)
        have h2 := (he.ring_arity _ hfx).1
        unfold arity at h2
        omega
      · have hnx : Gc.node x ∉ rc := fun h' => hx ((ring_node_mem_iff he x).1 h')
        rcases chordless_perimeter he hpre hnx henx with h' | h'
        · exact Or.inr h'
        · left
          left
          rwa [← kernel_face, Gc.face_edge_node] at h'
    · exact Or.inl (chordless_perimeter he hpre hx hex)
  rcases edge_perimeter he x with hx | hex
  · rcases in_bc x hx with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · rcases in_bc _ hex with (h' | h') | h'
    · exact Or.inl (Or.inr h')
    · left
      left
      rwa [he.plain.edge_edge] at h'
    · exact Or.inr (Or.inr h')

include he hpre in
theorem kernel_node_of_not {x : Gc.Dart} (hx : x ∉ rc) (ha : ¬ Gc.kernel rc x)
    (hea : ¬ Gc.kernel rc (Gc.edge x)) : Gc.kernel rc (Gc.node x) := by
  rcases embed_cases he hpre x with (h' | h') | h' | h'
  · exact absurd h' ha
  · exact absurd h' hea
  · exact h'
  · exfalso
    have hex : Gc.edge x ∉ rc := fun h'' =>
      not_mem_of_kernel h' ((ring_node_mem_iff he _).2 h'')
    rcases chordless_perimeter he hpre hx hex with h'' | h''
    · exact ha h''
    · exact hea h''

include hm he hpre in
theorem preembedding_node {v : Gc.Dart} (hv : Gc.kernel rc v) (hnv : Gc.kernel rc (Gc.node v)) :
    h (Gc.node v) = Gm.node (h v) := by
  have hen : Gc.kernel rc (Gc.edge (Gc.node v)) := by
    rw [← kernel_face, Gc.face_edge_node]
    exact hv
  have e1 : h v = Gm.face (Gm.edge (h (Gc.node v))) := by
    conv_lhs => rw [← Gc.face_edge_node v]
    rw [hpre.face _ hen, embed_functor hm he hpre hnv hen]
  rw [e1, Gm.node_face_edge]

include hm he hpre in
/-- Gonthier's `embedE`: the extended embedding commutes with `edge`. -/
theorem embedMap_edge (x : Gc.Dart) :
    embedMap rc h (Gc.edge x) = Gm.edge (embedMap rc h x) := by
  have e2c := he.plain.edge_edge
  have e2m := hm.plain.edge_edge
  have key : ∀ x, x ∉ rc → embedMap rc h (Gc.edge x) = Gm.edge (embedMap rc h x) := by
    intro x hx
    unfold embedMap
    by_cases ha : Gc.kernel rc x <;> by_cases hea : Gc.kernel rc (Gc.edge x)
    · simp only [ha, hea, ↓reduceIte]
      exact embed_functor hm he hpre ha hea
    · simp only [ha, hea, e2c, ↓reduceIte]
    · simp only [ha, hea, e2m, ↓reduceIte]
    · have hnx := kernel_node_of_not he hpre hx ha hea
      have hnex : ¬ Gc.kernel rc (Gc.node (Gc.edge x)) := by
        intro h'
        have hex : Gc.edge x ∉ rc := fun h'' =>
          not_mem_of_kernel h' ((ring_node_mem_iff he _).2 h'')
        rcases chordless_perimeter he hpre hx hex with h'' | h''
        · exact ha h''
        · exact hea h''
      simp only [ha, hea, hnx, hnex, e2c, ↓reduceIte]
      rw [hm.cubic.node_node]
  rcases edge_perimeter he x with hx | hex
  · exact key x hx
  · have := key _ hex
    rw [e2c] at this
    rw [this, e2m]

include hm he hpre in
/-- Gonthier's `embedN`: the extended embedding commutes with `node` off the ring. -/
theorem embedMap_node {x : Gc.Dart} (hx : x ∉ rc) :
    embedMap rc h (Gc.node x) = Gm.node (embedMap rc h x) := by
  have hen : Gc.kernel rc (Gc.edge (Gc.node x)) ↔ Gc.kernel rc x := by
    rw [← kernel_face, Gc.face_edge_node]
  have hnnx : Gc.node (Gc.node x) = Gc.face (Gc.edge x) :=
    node_node_eq_face_edge (he.quasicubic x hx).1
  unfold embedMap
  by_cases ha : Gc.kernel rc x
  · by_cases hna : Gc.kernel rc (Gc.node x)
    · simp only [ha, hna, ↓reduceIte]
      exact preembedding_node hm he hpre ha hna
    · simp only [ha, hna, hen.2 ha, ↓reduceIte]
      have e1 : h x = Gm.face (h (Gc.edge (Gc.node x))) := by
        conv_lhs => rw [← Gc.face_edge_node x]
        exact hpre.face _ (hen.2 ha)
      rw [e1, hm.plain.node_face]
  by_cases hea : Gc.kernel rc (Gc.edge x)
  · have hknn : Gc.kernel rc (Gc.node (Gc.node x)) := by
      rw [hnnx, kernel_face]
      exact hea
    have hnn : h (Gc.node (Gc.node x)) = Gm.face (h (Gc.edge x)) := by
      rw [hnnx]
      exact hpre.face _ hea
    have target : Gm.face (Gm.edge (Gm.face (h (Gc.edge x)))) =
        Gm.node (Gm.edge (h (Gc.edge x))) := by
      rw [← hm.cubic.node_node, hm.plain.node_face]
    have hena : ¬ Gc.kernel rc (Gc.edge (Gc.node x)) := fun h' => ha (hen.1 h')
    by_cases hna : Gc.kernel rc (Gc.node x)
    · simp only [ha, hea, hna, ↓reduceIte]
      have hke : Gc.kernel rc (Gc.edge (Gc.node (Gc.node x))) := by
        rw [← kernel_face, Gc.face_edge_node]
        exact hna
      have e1 : h (Gc.node x) = Gm.face (Gm.edge (h (Gc.node (Gc.node x)))) := by
        conv_lhs => rw [← Gc.face_edge_node (Gc.node x)]
        rw [hpre.face _ hke, embed_functor hm he hpre hknn hke]
      rw [e1, hnn, target]
    · simp only [ha, hea, hna, hena, hknn, ↓reduceIte]
      rw [hnn, target]
  · have hna := kernel_node_of_not he hpre hx ha hea
    simp only [ha, hea, hna, ↓reduceIte]
    rw [Gm.node_face_edge]

include hm he hpre hB in
theorem embedMap_inj_of_kernel {x y : Gc.Dart} (hx : Gc.kernel rc x) (hy : y ∉ rc)
    (e : embedMap rc h x = embedMap rc h y) : x = y := by
  unfold embedMap at e
  simp only [hx, ↓reduceIte] at e
  by_cases ha : Gc.kernel rc y
  · simp only [ha, ↓reduceIte] at e
    exact preembedding_inj hm he hpre hB hx ha e
  by_cases hea : Gc.kernel rc (Gc.edge y)
  · simp only [ha, hea, ↓reduceIte] at e
    have := embed_full hm he hpre hB hea hx e.symm
    rw [he.plain.edge_edge] at this
    exact this.symm
  · have hna := kernel_node_of_not he hpre hy ha hea
    simp only [ha, hea, hna, ↓reduceIte] at e
    have hen : Gc.kernel rc (Gc.edge (Gc.node x)) := by
      rw [← kernel_face, Gc.face_edge_node]
      exact hx
    have e1 : h x = Gm.face (h (Gc.edge (Gc.node x))) := by
      conv_lhs => rw [← Gc.face_edge_node x]
      exact hpre.face _ hen
    rw [e1] at e
    have e2 := embed_full hm he hpre hB hna hen (Gm.face_injective e).symm
    exact Gc.node_injective (Gc.edge_injective e2).symm

include hm he hpre hB in
/-- Gonthier's `embed_inj`: the extended embedding is injective off the ring. -/
theorem embedMap_inj {x y : Gc.Dart} (hx : x ∉ rc) (hy : y ∉ rc)
    (e : embedMap rc h x = embedMap rc h y) : x = y := by
  have hnr : ∀ {z}, z ∉ rc → Gc.node z ∉ rc := fun hz h' => hz ((ring_node_mem_iff he _).1 h')
  by_cases ha : Gc.kernel rc x
  · exact embedMap_inj_of_kernel hm he hpre hB ha hy e
  by_cases hb : Gc.kernel rc y
  · exact (embedMap_inj_of_kernel hm he hpre hB hb hx e.symm).symm
  by_cases hna : Gc.kernel rc (Gc.node x)
  · refine Gc.node_injective (embedMap_inj_of_kernel hm he hpre hB hna (hnr hy) ?_)
    rw [embedMap_node hm he hpre hx, embedMap_node hm he hpre hy, e]
  by_cases hnb : Gc.kernel rc (Gc.node y)
  · refine Gc.node_injective (embedMap_inj_of_kernel hm he hpre hB hnb (hnr hx) ?_).symm
    rw [embedMap_node hm he hpre hx, embedMap_node hm he hpre hy, e]
  have hea : Gc.kernel rc (Gc.edge x) := by
    by_contra h'
    exact hna (kernel_node_of_not he hpre hx ha h')
  have heb : Gc.kernel rc (Gc.edge y) := by
    by_contra h'
    exact hnb (kernel_node_of_not he hpre hy hb h')
  refine Gc.edge_injective (embedMap_inj_of_kernel hm he hpre hB hea (not_mem_of_kernel heb) ?_)
  rw [embedMap_edge hm he hpre, embedMap_edge hm he hpre, e]

include hm he hpre hB in
/-- The extended embedding satisfies the hypotheses of the disk and remainder maps. -/
theorem embedData : EmbedData rc (embedMap rc h) where
  plain_c := he.plain
  plain_m := hm.plain
  cubic_m := hm.cubic
  ring := he.ucycle
  simple := he.simple
  perimeter := edge_perimeter he
  edge := embedMap_edge hm he hpre
  node := fun _ hx => embedMap_node hm he hpre hx
  inj := fun _ _ hx hy e => embedMap_inj hm he hpre hB hx hy e

end Embedding

/-! ### Contracts and the final contradiction -/

theorem EmbedData.insertE_map {h1 : Gc.Dart → Gm.Dart} (D : EmbedData rc h1)
    (p : List Gc.Dart) : Gm.insertE (p.map h1) = (Gc.insertE p).map h1 := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [insertE, ih, D.edge]

theorem EmbedData.iterate_node {h1 : Gc.Dart → Gm.Dart} (D : EmbedData rc h1) (n : ℕ)
    {x : Gc.Dart} (hx : x ∉ rc) :
    h1 (Gc.node^[n] x) = Gm.node^[n] (h1 x) ∧ Gc.node^[n] x ∉ rc := by
  induction n with
  | zero => exact ⟨rfl, hx⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', D.node _ ih.2, ih.1]
    exact ⟨rfl, fun h' => ih.2 ((D.node_mem_iff _).1 h')⟩

theorem EmbedData.cnode_of_map {h1 : Gc.Dart → Gm.Dart} (D : EmbedData rc h1) {a b : Gc.Dart}
    (ha : a ∉ rc) (hb : b ∉ rc) (hc : Gm.cnode (h1 a) (h1 b)) : Gc.cnode a b := by
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hc
  rw [nodePerm_pow_apply] at hn
  have h1n := D.iterate_node n ha
  rw [← h1n.1] at hn
  exact sameCycle_of_pow_eq n (by rw [nodePerm_pow_apply]; exact D.inj _ _ h1n.2 hb hn)

theorem map_node_ring {β : Type*} (he : Gc.Embeddable rc) (F : Gc.Dart → β) :
    rc.map (fun z => F (Gc.node z)) = (rc.map F).rotate 1 := by
  rw [← List.map_rotate]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_rotate]
  congr 1
  have hnd : rc.Nodup := he.ucycle.2
  have hi : i < rc.length := by simpa using h1
  rw [← List.next_getElem rc hnd i hi]
  exact cyclePath_rel_next hnd he.ucycle.1 _ _

theorem reverse_rotate_pred {α : Type*} (l : List α) :
    l.reverse.rotate (l.length - 1) = (l.rotate 1).reverse := by
  rcases l with _ | ⟨a, t⟩
  · simp
  · rw [List.rotate_reverse]
    congr 2
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
    omega

theorem rotate_one_reverse_rotate_one {α : Type*} (l : List α) :
    (l.rotate 1).reverse.rotate 1 = l.reverse := by
  rcases l with _ | ⟨a, t⟩
  · simp
  · simp [List.rotate_cons_succ]

section Final

variable (hm : Gm.MinimalCounterExample) (he : Gc.Embeddable rc)
  (hpre : Preembedding {x | Gc.kernel rc x} h) (hB : Gm.BirkhoffProperty)
  (hred : Gc.CReducible rc cc)

include he in
theorem edge_mem_insertE {p : List Gc.Dart} {x : Gc.Dart} (hx : x ∈ Gc.insertE p) :
    Gc.edge x ∈ Gc.insertE p := by
  rw [mem_insertE he.plain] at hx ⊢
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hy, cedge_edge_left.2 hxy⟩

include hm he hpre hB hred in
/-- Gonthier's `embed_sparse`. -/
theorem embed_sparse : Sparse (Gm.insertE (cc.map (embedMap rc h))) := by
  have D := embedData hm he hpre hB
  rw [D.insertE_map, Sparse, List.pairwise_map]
  exact hred.sparse.imp_of_mem fun {a b} ha hb hab hc =>
    hab (D.cnode_of_map (fun hr => hred.off_ring a hr ha) (fun hr => hred.off_ring b hr hb) hc)

include hm he hpre hB in
theorem cface_embedMap_kernel {x z : Gc.Dart} (hx : Gc.kernel rc x) (hz : z ∉ rc)
    (hc : Gm.cface (embedMap rc h x) (embedMap rc h z)) : Gc.cface x z := by
  have D := embedData hm he hpre hB
  have e1 : embedMap rc h x = h x := by unfold embedMap; simp only [hx, ↓reduceIte]
  rw [e1] at hc
  obtain ⟨t, xFt, ht⟩ := exists_cface_preembedding hpre hx hc
  have hkt : Gc.kernel rc t := kernel_of_cface hx xFt
  have e2 : embedMap rc h t = h t := by unfold embedMap; simp only [hkt, ↓reduceIte]
  rw [← D.inj _ _ (not_mem_of_kernel hkt) hz (by rw [e2, ht])]
  exact xFt

include hm he hpre hB hred in
/-- Gonthier's `embed_valid_contract`: the image of the contract is a valid contract of `Gm`. -/
theorem embed_validContract : Gm.ValidContract [] (cc.map (embedMap rc h)) := by
  have D := embedData hm he hpre hB
  have rc'cc : ∀ x ∈ Gc.insertE cc, x ∉ rc := fun x hx hr => hred.off_ring x hr hx
  refine ⟨by simp, embed_sparse hm he hpre hB hred, by rw [List.length_map]; exact hred.size_pos,
    by rw [List.length_map]; exact hred.size_le, fun h4 => ?_⟩
  obtain ⟨x, hx, hT1, hT2⟩ := hred.triad (by rwa [List.length_map] at h4)
  refine ⟨embedMap rc h x, fun ⟨_, h', _⟩ => by simp at h', ?_, ?_⟩
  · refine lt_of_lt_of_le hT1 (Nat.card_le_card_of_injective
      (fun y => ⟨embedMap rc h y.1, D.cface_map y.2.1, ?_⟩) ?_)
    · obtain ⟨z, hz, hyz⟩ := y.2.2
      rw [D.insertE_map]
      exact ⟨_, List.mem_map_of_mem hz, by rw [← D.edge]; exact D.cface_map hyz⟩
    · intro a b e
      exact Subtype.ext (D.inj _ _ (not_mem_of_kernel (kernel_of_cface hx a.2.1))
        (not_mem_of_kernel (kernel_of_cface hx b.2.1)) (congrArg Subtype.val e))
  · intro hall
    apply hT2
    intro y hy
    have hey := edge_mem_insertE he hy
    have hyr := rc'cc y hy
    have heyr := rc'cc _ hey
    rw [D.insertE_map] at hall
    have h1 := hall _ (List.mem_map_of_mem hy)
    have h2 := hall _ (List.mem_map_of_mem hey)
    rw [D.edge] at h2
    rcases adj11_edge hm hB _ h1 h2 with h' | h'
    · rw [mem_spokeRing, ← D.node _ hyr] at h'
      have := cface_embedMap_kernel hm he hpre hB hx ((D.node_mem_iff _).not.2 hyr) h'
      exact ⟨Gc.node y, this, cface_edge_node y⟩
    · rw [mem_spokeRing, ← D.edge, ← D.node _ heyr] at h'
      have := cface_embedMap_kernel hm he hpre hB hx ((D.node_mem_iff _).not.2 heyr) h'
      refine ⟨Gc.edge (Gc.face y), ?_, ?_⟩
      · have hq := he.quasicubic _ heyr
        have e1 : Gc.face y = Gc.node (Gc.node (Gc.edge y)) := by
          rw [node_node_eq_face_edge hq.1, he.plain.edge_edge]
        rw [e1]
        exact cface_trans this (cface_symm (cface_edge_node _))
      · change Gc.cface (Gc.edge (Gc.edge (Gc.face y))) y
        rw [he.plain.edge_edge]
        exact cface_symm (Gc.cface_face y)

include hm he hpre hred in
/-- Gonthier's `not_embed_reducible`, assuming Birkhoff's theorem for the minimal
counterexample: a C-reducible embeddable configuration cannot be preembedded in a minimal
counterexample. -/
theorem not_embed_reducible_of_birkhoff (hB : Gm.BirkhoffProperty) : False := by
  classical
  have D := embedData hm he hpre hB
  have P := D.embed_patch
  have e2c := he.plain.edge_edge
  have rc'cc : ∀ x ∈ Gc.insertE cc, x ∉ rc := fun x hx hr => hred.off_ring x hr hx
  obtain ⟨k, kE, kF⟩ :=
    hm.contract_coloring_of_birkhoff hB (embed_validContract hm he hpre hB hred)
  rw [D.insertE_map] at kE
  -- the contract colouring of the configuration
  have hk1E : ∀ x, x ∉ rc → (k (embedMap rc h (Gc.edge x)) = k (embedMap rc h x) ↔
      x ∈ Gc.insertE cc) := by
    intro x hx
    rw [D.edge, kE]
    constructor
    · intro hm'
      obtain ⟨z, hz, e⟩ := List.mem_map.1 hm'
      rwa [← D.inj _ _ (rc'cc z hz) hx e]
    · exact fun hm' => List.mem_map_of_mem hm'
  have hk1F : ∀ {a b : Gc.Dart}, Gc.cface a b → k (embedMap rc h a) = k (embedMap rc h b) :=
    fun hab => eq_of_cface_of_coloring kF (D.cface_map hab)
  have k1col : CcColoring cc fun x => k (embedMap rc h x) := by
    refine ⟨fun x => ?_, fun x => (hk1F (Gc.cface_face x)).symm⟩
    rcases edge_perimeter he x with hx | hex
    · exact hk1E x hx
    · have := hk1E _ hex
      rw [e2c] at this
      rw [eq_comm, this]
      constructor
      · intro h'
        have := edge_mem_insertE he h'
        rwa [e2c] at this
      · exact edge_mem_insertE he
  have hct : CcRingTrace cc rc.reverse (trace (rc.reverse.map fun x => k (embedMap rc h x))) :=
    ⟨_, k1col, rfl⟩
  -- the colouring of the remainder
  have hcot : D.embedRem.RingTrace (D.embrRing.rotate (D.embrRing.length - 1))
      (trace (rc.reverse.map fun x => k (embedMap rc h x))) := by
    refine ⟨fun w => k w.1, ⟨fun w => ?_, fun w => ?_⟩, ?_⟩
    · change k (Gm.edge w.1) ≠ k w.1
      rw [Ne, kE]
      intro hm'
      obtain ⟨z, hz, e⟩ := List.mem_map.1 hm'
      exact w.2 ⟨z, rc'cc z hz, rc'cc _ (edge_mem_insertE he hz), e⟩
    · have := (patch_face_r P w (D.embedRem.face w)).1 (D.embedRem.cface_face w)
      exact (eq_of_cface_of_coloring kF this).symm
    · have hlen : D.embrRing.length = (rc.map fun z => k (embedMap rc h (Gc.edge z))).length := by
        rw [← List.length_map (f := D.embr), D.map_embrRing]
        simp
      have e1 : (D.embrRing.rotate (D.embrRing.length - 1)).map (fun w => k w.1) =
          ((rc.map fun z => k (embedMap rc h (Gc.edge z))).reverse).rotate
            ((rc.map fun z => k (embedMap rc h (Gc.edge z))).length - 1) := by
        rw [← hlen, List.map_rotate]
        have : D.embrRing.map (fun w => k w.1) = (D.embrRing.map D.embr).map k := by
          rw [List.map_map]
          rfl
        rw [this, D.map_embrRing, List.map_reverse, List.map_map]
        rfl
      rw [e1, reverse_rotate_pred, ← map_node_ring he]
      congr 1
      rw [List.map_reverse]
      congr 1
      exact List.map_congr_left fun z _ => (hk1F (cface_edge_node z)).symm
  obtain ⟨et, ⟨kc, ⟨kcE, kcF⟩, hkc⟩, ⟨kr, krCol, hkr⟩⟩ :=
    hred.coclosure _ hct _ (D.embed_closure hm.planar) hcot
  apply hm.noncolorable
  refine (colorable_patch P).2 ⟨et.reverse, ⟨fun u => kc u.1, ⟨fun u => ?_, fun u => ?_⟩, ?_⟩,
    ⟨kr, krCol, ?_⟩⟩
  · change kc (if Gc.edge u.1 ∈ rc then Gc.edge (Gc.node (Gc.edge u.1)) else Gc.edge u.1) ≠
      kc u.1
    split_ifs
    · rw [eq_of_cface_of_coloring kcF (cface_edge_node (Gc.edge u.1))]
      exact kcE u.1
    · exact kcE u.1
  · change kc (if Gc.face u.1 ∈ rc then Gc.face (Gc.face u.1) else Gc.face u.1) = kc u.1
    split_ifs
    · rw [kcF, kcF]
    · rw [kcF]
  · -- the trace on the disk border
    have e1 : rc.map kc = (rc.map fun z => kc (Gc.edge z)).rotate 1 := by
      rw [← map_node_ring he]
      exact List.map_congr_left fun z _ => (eq_of_cface_of_coloring kcF (cface_edge_node z)).symm
    have e2 : D.embdRing.map (fun u => kc u.1) = rc.map fun z => kc (Gc.edge z) := by
      have : D.embdRing.map (fun u => kc u.1) = (D.embdRing.map D.embd).map kc := by
        rw [List.map_map]
        rfl
      rw [this, D.map_embdRing, List.map_map]
      rfl
    have h3 : et.rotate 1 = (trace (rc.map fun z => kc (Gc.edge z))).reverse.rotate 1 := by
      rw [hkc, ← trace_rot, List.map_reverse, e1, rotate_one_reverse_rotate_one, trace_rev]
    rw [e2, List.rotate_eq_rotate.1 h3, List.reverse_reverse]
  · -- the trace on the remainder border
    rw [List.reverse_reverse, hkr, List.map_rotate, trace_rot, List.rotate_rotate]
    have hT : (trace (D.embrRing.map kr)).length = D.embrRing.length := by simp
    by_cases h0 : D.embrRing.length = 0
    · rw [List.eq_nil_of_length_eq_zero (hT.trans h0)]
      simp
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0), ← hT, List.rotate_length]

end Final

/-- An embeddable C-reducible configuration cannot be preembedded in a minimal counterexample
(Gonthier's `not_embed_reducible`). -/
theorem not_embed_reducible (hm : Gm.MinimalCounterExample) (he : Gc.Embeddable rc)
    (hpre : Preembedding {x | Gc.kernel rc x} h) (hred : Gc.CReducible rc cc) : False :=
  not_embed_reducible_of_birkhoff hm he hpre hred hm.birkhoff

end Hypermap

end MetaMathlibExt.FourColor
