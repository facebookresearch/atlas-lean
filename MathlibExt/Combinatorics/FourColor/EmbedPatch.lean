/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/embed.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Licensed under the CeCILL-B license (https://cecill.info/licences/Licence_CeCILL-B_V1-en.html).
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Kempe
public import MathlibExt.Combinatorics.FourColor.RevSnip

/-!
# The disk and remainder maps of an embedding

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`embed.v`).

This file contains the second half of `embed.v`: given a configuration map `Gc` with ring `rc`
and an injective embedding `h1` of the darts off `rc` into a plain cubic map `Gm`, commuting with
`edge` and `node` (the hypotheses bundled in `Hypermap.EmbedData`), it builds

* the disk map `EmbedData.embedDisk`, with darts the darts of `Gc` off `rc` and border the edge
  image of `rc` (Gonthier's `embed_disk`);
* the remainder map `EmbedData.embedRem`, with darts the darts of `Gm` off the image of the
  interior of the disk (Gonthier's `embed_rem`);

and proves that `Gm` is their patch (`EmbedData.embed_patch`), so that the remainder map is
planar, plain and quasicubic, and its ring traces are Kempe closed (`EmbedData.embed_closure`).
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

variable {Gm Gc : Hypermap}

/-- The hypotheses on an embedding `h1` of a configuration map `Gc` with ring `rc` into a map
`Gm` used to build the disk and remainder maps of `embed.v`: `Gc` and `Gm` are plain, `Gm` is
cubic, `rc` is a duplicate-free face-simple node cycle no edge of which has both ends on `rc`,
and `h1` commutes with `edge`, commutes with `node` off `rc`, and is injective off `rc`. -/
structure EmbedData (rc : List Gc.Dart) (h1 : Gc.Dart → Gm.Dart) : Prop where
  /-- The configuration map is plain. -/
  plain_c : Gc.Plain
  /-- The target map is plain. -/
  plain_m : Gm.Plain
  /-- The target map is cubic. -/
  cubic_m : Gm.Cubic
  /-- The ring is a duplicate-free node cycle. -/
  ring : UCycle (fun x y => Gc.node x = y) rc
  /-- The ring is face-simple. -/
  simple : Gc.Simple rc
  /-- No edge has both ends on the ring (Gonthier's `edge_perimeter`). -/
  perimeter : ∀ x, x ∉ rc ∨ Gc.edge x ∉ rc
  /-- `h1` commutes with `edge` (Gonthier's `embedE`). -/
  edge : ∀ x, h1 (Gc.edge x) = Gm.edge (h1 x)
  /-- `h1` commutes with `node` off the ring (Gonthier's `embedN`). -/
  node : ∀ x, x ∉ rc → h1 (Gc.node x) = Gm.node (h1 x)
  /-- `h1` is injective off the ring (Gonthier's `embed_inj`). -/
  inj : ∀ x y, x ∉ rc → y ∉ rc → h1 x = h1 y → x = y

namespace EmbedData

variable {rc : List Gc.Dart} {h1 : Gc.Dart → Gm.Dart} (D : EmbedData rc h1)
include D

/-! ### The ring -/

theorem node_mem {x : Gc.Dart} (hx : x ∈ rc) : Gc.node x ∈ rc := D.ring.1.apply_mem hx

theorem node_mem_iff (x : Gc.Dart) : Gc.node x ∈ rc ↔ x ∈ rc :=
  apply_mem_iff_of_closed Gc.nodePerm (P := (· ∈ rc)) (fun _ h => D.node_mem h) x

theorem face_edge_mem_iff (x : Gc.Dart) : Gc.face (Gc.edge x) ∈ rc ↔ x ∈ rc := by
  rw [← D.node_mem_iff, Gc.node_face_edge]

theorem face_mem_iff (x : Gc.Dart) : Gc.face x ∈ rc ↔ Gc.edge x ∈ rc := by
  rw [← D.node_mem_iff, D.plain_c.node_face]

theorem edge_not_mem {z : Gc.Dart} (hz : z ∈ rc) : Gc.edge z ∉ rc :=
  (D.perimeter z).resolve_left (not_not.2 hz)

theorem mem_map_edge_iff (x : Gc.Dart) : x ∈ rc.map Gc.edge ↔ Gc.edge x ∈ rc := by
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [D.plain_c.edge_edge]
  · exact fun h => ⟨_, h, D.plain_c.edge_edge x⟩

theorem nodup : rc.Nodup := D.ring.2

theorem node_eq_next {x : Gc.Dart} (hx : x ∈ rc) : Gc.node x = rc.next x hx :=
  cyclePath_rel_next D.nodup D.ring.1 x hx

/-- The edge image of the ring is face-simple. -/
theorem simple_map_edge : Gc.Simple (rc.map Gc.edge) := by
  refine List.Nodup.pairwise_of_forall_ne
    ((List.nodup_map_iff Gc.edge_injective).2 D.nodup) fun a ha b hb hab hF => hab ?_
  rw [D.mem_map_edge_iff] at ha hb
  have hF' : Gc.cface (Gc.face a) (Gc.face b) :=
    cface_trans (cface_symm (Gc.cface_face a)) (cface_trans hF (Gc.cface_face b))
  have := D.simple.eq_of_cface ((D.face_mem_iff a).2 ha) ((D.face_mem_iff b).2 hb) hF'
  have := congrArg Gc.node this
  rwa [D.plain_c.node_face, D.plain_c.node_face, Gc.edge_injective.eq_iff] at this

theorem inj_edge {z z' : Gc.Dart} (hz : z ∈ rc) (hz' : z' ∈ rc)
    (h : h1 (Gc.edge z) = h1 (Gc.edge z')) : z = z' :=
  Gc.edge_injective (D.inj _ _ (D.edge_not_mem hz) (D.edge_not_mem hz') h)

/-! ### The disk map -/

theorem disk_edge_mem (u : {x // x ∉ rc}) :
    (if Gc.edge u ∈ rc then Gc.edge (Gc.node (Gc.edge u)) else Gc.edge u) ∉ rc := by
  split_ifs with h
  · exact D.edge_not_mem ((D.node_mem_iff _).2 h)
  · exact h

theorem disk_face_mem (u : {x // x ∉ rc}) :
    (if Gc.face u ∈ rc then Gc.face (Gc.face u) else Gc.face u) ∉ rc := by
  split_ifs with h
  · rw [D.face_mem_iff]
    exact D.edge_not_mem h
  · exact h

/-- Gonthier's `embed_disk`: the darts of `Gc` off `rc`, with `node` unchanged and `edge` and
`face` skipping over the ring: `edge u = if edge u ∈ rc then edge (node (edge u)) else edge u`
and `face u = if face u ∈ rc then face (face u) else face u`. -/
noncomputable abbrev embedDisk : Hypermap where
  Dart := {x // x ∉ rc}
  instFintype := Fintype.ofFinite _
  edge u := ⟨_, D.disk_edge_mem u⟩
  node u := ⟨Gc.node u, fun h => u.2 ((D.node_mem_iff _).1 h)⟩
  face u := ⟨_, D.disk_face_mem u⟩
  node_face_edge u := by
    apply Subtype.ext
    by_cases h : Gc.edge u.1 ∈ rc
    · simp only [h, ↓reduceIte, Gc.face_edge_node, Gc.node_face_edge]
    · have h' : Gc.face (Gc.edge u.1) ∉ rc := fun h' => u.2 ((D.face_edge_mem_iff _).1 h')
      simp only [h, ↓reduceIte, h', Gc.node_face_edge]

/-- Gonthier's `embd`: the injection of the disk map into `Gc`. -/
def embd : D.embedDisk.Dart → Gc.Dart := Subtype.val

theorem embd_injective : Function.Injective D.embd := Subtype.val_injective

/-- Gonthier's `embd_ring`: the edge image of the ring, as a list of darts of the disk map. -/
noncomputable def embdRing : List D.embedDisk.Dart :=
  rc.pmap (fun z hz => (⟨Gc.edge z, D.edge_not_mem hz⟩ : {x // x ∉ rc})) fun _ h => h

theorem map_embdRing : D.embdRing.map D.embd = rc.map Gc.edge := by
  rw [embdRing, List.map_pmap]
  simp [embd]

theorem mem_embdRing_iff (u : D.embedDisk.Dart) : u ∈ D.embdRing ↔ Gc.edge u.1 ∈ rc := by
  rw [← D.mem_map_edge_iff, ← D.map_embdRing]
  exact (List.mem_map_of_injective D.embd_injective).symm

/-- Gonthier's `cface_embd`: the disk map has the faces of `Gc`. -/
theorem cface_embedDisk (u v : D.embedDisk.Dart) :
    D.embedDisk.cface u v ↔ Gc.cface u.1 v.1 := by
  constructor
  · intro h
    have step : ∀ w : D.embedDisk.Dart, Gc.cface w.1 (D.embedDisk.face w).1 := by
      intro w
      change Gc.cface w.1 (if Gc.face w.1 ∈ rc then Gc.face (Gc.face w.1) else Gc.face w.1)
      split_ifs
      · exact cface_trans (Gc.cface_face _) (Gc.cface_face _)
      · exact Gc.cface_face _
    change D.embedDisk.facePerm.SameCycle u v at h
    rw [sameCycle_iff_eqvGen] at h
    induction h with
    | rel a b hab =>
      rw [← hab]
      exact step a
    | refl a => exact Gc.cface_refl _
    | symm a b _ ih => exact cface_symm ih
    | trans a b c _ _ ih₁ ih₂ => exact cface_trans ih₁ ih₂
  · intro h
    obtain ⟨n, hn⟩ := cface_iff_exists_iterate.1 h
    clear h
    induction n using Nat.strong_induction_on generalizing u with
    | _ n ih =>
      rcases n with _ | n
      · exact (Subtype.ext hn : u = v) ▸ D.embedDisk.cface_refl u
      by_cases hf : Gc.face u.1 ∈ rc
      · rcases n with _ | n
        · exact absurd (hn ▸ hf) v.2
        have hfu : (D.embedDisk.face u).1 = Gc.face (Gc.face u.1) := by
          change (if Gc.face u.1 ∈ rc then Gc.face (Gc.face u.1) else Gc.face u.1) = _
          simp only [hf, ↓reduceIte]
        refine cface_trans (D.embedDisk.cface_face u) (ih n (by omega) _ ?_)
        rw [hfu, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
        exact hn
      · have hfu : (D.embedDisk.face u).1 = Gc.face u.1 := by
          change (if Gc.face u.1 ∈ rc then Gc.face (Gc.face u.1) else Gc.face u.1) = _
          simp only [hf, ↓reduceIte]
        refine cface_trans (D.embedDisk.cface_face u) (ih n (by omega) _ ?_)
        rw [hfu, ← Function.iterate_succ_apply]
        exact hn

/-- Gonthier's `scycle_embd_ring`: the border of the disk map is a face-simple edge cycle. -/
theorem scycle_embdRing :
    D.embedDisk.SCycle (fun x y => D.embedDisk.edge x = y) D.embdRing := by
  refine ⟨?_, ?_⟩
  · have h1 : CyclePath (fun a b => ∃ z ∈ rc, a = Gc.edge z ∧ b = Gc.edge (Gc.node z))
        (D.embdRing.map D.embd) := by
      rw [map_embdRing, cyclePath_map_iff]
      refine cyclePath_imp (fun a b ⟨ha, hab⟩ => ⟨a, ha, rfl, ?_⟩) (cyclePath_next D.nodup)
      rw [D.node_eq_next ha, hab]
    rw [cyclePath_map_iff] at h1
    refine cyclePath_imp (fun a b ⟨z, hz, ha, hb⟩ => Subtype.ext ?_) h1
    change (if Gc.edge a.1 ∈ rc then Gc.edge (Gc.node (Gc.edge a.1)) else Gc.edge a.1) = b.1
    change a.1 = Gc.edge z at ha
    change b.1 = Gc.edge (Gc.node z) at hb
    rw [ha, D.plain_c.edge_edge, hb]
    simp only [hz, ↓reduceIte]
  · have h2 := D.simple_map_edge
    rw [← D.map_embdRing, Simple, List.pairwise_map] at h2
    exact h2.imp fun hab h' => hab ((D.cface_embedDisk _ _).1 h')

/-- Gonthier's `embdd`: the embedding of the disk map into `Gm`. -/
def embdd (u : D.embedDisk.Dart) : Gm.Dart := h1 (D.embd u)

theorem embdd_injective : Function.Injective D.embdd :=
  fun u v h => Subtype.ext (D.inj _ _ u.2 v.2 h)

theorem map_embdd_embdRing : D.embdRing.map D.embdd = rc.map fun z => h1 (Gc.edge z) := by
  have : D.embdRing.map D.embdd = (D.embdRing.map D.embd).map h1 := by
    rw [List.map_map]; rfl
  rw [this, map_embdRing, List.map_map]
  rfl

/-! ### The remainder map -/

omit D in
/-- Gonthier's `rdom'`: the image under `h1` of the darts of the disk map off its border. -/
def rdom (_D : EmbedData rc h1) (y : Gm.Dart) : Prop := ∃ x, x ∉ rc ∧ Gc.edge x ∉ rc ∧ h1 x = y

theorem not_rdom_edge {w : Gm.Dart} (hw : ¬ D.rdom w) : ¬ D.rdom (Gm.edge w) := by
  rintro ⟨x, hx, hex, hxw⟩
  refine hw ⟨Gc.edge x, hex, by rwa [D.plain_c.edge_edge], ?_⟩
  rw [D.edge, hxw, D.plain_m.edge_edge]

theorem not_rdom_ring {z : Gc.Dart} (hz : z ∈ rc) : ¬ D.rdom (h1 (Gc.edge z)) := by
  rintro ⟨x, hx, hex, hxz⟩
  rw [D.inj _ _ hx (D.edge_not_mem hz) hxz, D.plain_c.edge_edge] at hex
  exact hex hz

omit D in
open Classical in
/-- The node function of the remainder map (Gonthier's `embr_node`): on the image
`h1 (edge z)` of the border, `z ∈ rc`, step to `h1 (edge (face (edge z)))`; elsewhere `node`. -/
noncomputable def remNode (_D : EmbedData rc h1) (y : Gm.Dart) : Gm.Dart :=
  if h : ∃ z ∈ rc, h1 (Gc.edge z) = y then h1 (Gc.edge (Gc.face (Gc.edge h.choose)))
  else Gm.node y

omit D in
open Classical in
/-- The face function of the remainder map (Gonthier's `embr_face`): when
`edge y = h1 (edge z)` with `z ∈ rc`, step to `h1 (edge (node z))`; elsewhere `face`. -/
noncomputable def remFace (_D : EmbedData rc h1) (y : Gm.Dart) : Gm.Dart :=
  if h : ∃ z ∈ rc, h1 (Gc.edge z) = Gm.edge y then h1 (Gc.edge (Gc.node h.choose))
  else Gm.face y

theorem remNode_of {z : Gc.Dart} (hz : z ∈ rc) :
    D.remNode (h1 (Gc.edge z)) = h1 (Gc.edge (Gc.face (Gc.edge z))) := by
  unfold remNode
  split_ifs with h
  · rw [D.inj_edge h.choose_spec.1 hz h.choose_spec.2]
  · exact absurd ⟨z, hz, rfl⟩ h

theorem remNode_of_not {y : Gm.Dart} (h : ¬ ∃ z ∈ rc, h1 (Gc.edge z) = y) :
    D.remNode y = Gm.node y := by
  unfold remNode
  split_ifs
  rfl

theorem remFace_of {z : Gc.Dart} {y : Gm.Dart} (hz : z ∈ rc) (hy : h1 (Gc.edge z) = Gm.edge y) :
    D.remFace y = h1 (Gc.edge (Gc.node z)) := by
  unfold remFace
  split_ifs with h
  · rw [D.inj_edge h.choose_spec.1 hz (h.choose_spec.2.trans hy.symm)]
  · exact absurd ⟨z, hz, hy⟩ h

theorem remFace_of_not {y : Gm.Dart} (h : ¬ ∃ z ∈ rc, h1 (Gc.edge z) = Gm.edge y) :
    D.remFace y = Gm.face y := by
  unfold remFace
  split_ifs
  rfl

theorem not_rdom_remNode {w : Gm.Dart} (hw : ¬ D.rdom w) : ¬ D.rdom (D.remNode w) := by
  by_cases h : ∃ z ∈ rc, h1 (Gc.edge z) = w
  · obtain ⟨z, hz, rfl⟩ := h
    rw [D.remNode_of hz]
    exact D.not_rdom_ring ((D.face_edge_mem_iff z).2 hz)
  · rw [D.remNode_of_not h]
    rintro ⟨x, hx, hex, hxw⟩
    have hnx : Gc.node x ∉ rc := fun h' => hx ((D.node_mem_iff _).1 h')
    have hnnx : Gc.node (Gc.node x) ∉ rc := fun h' => hnx ((D.node_mem_iff _).1 h')
    have hw' : w = h1 (Gc.node (Gc.node x)) := by
      rw [D.node _ hnx, D.node _ hx, hxw, D.cubic_m.node_node_node]
    by_cases he : Gc.edge (Gc.node (Gc.node x)) ∈ rc
    · exact h ⟨_, he, by rw [D.plain_c.edge_edge]; exact hw'.symm⟩
    · exact hw ⟨_, hnnx, he, hw'.symm⟩

theorem not_rdom_remFace {w : Gm.Dart} (hw : ¬ D.rdom w) : ¬ D.rdom (D.remFace w) := by
  by_cases h : ∃ z ∈ rc, h1 (Gc.edge z) = Gm.edge w
  · obtain ⟨z, hz, hzw⟩ := h
    rw [D.remFace_of hz hzw]
    exact D.not_rdom_ring (D.node_mem hz)
  · rw [D.remFace_of_not h]
    rintro ⟨x, hx, hex, hxw⟩
    have hew : Gm.edge w = h1 (Gc.node x) := by
      rw [D.node _ hx, hxw, D.plain_m.node_face]
    have hnx : Gc.node x ∉ rc := fun h' => hx ((D.node_mem_iff _).1 h')
    by_cases he : Gc.edge (Gc.node x) ∈ rc
    · exact h ⟨_, he, by rw [D.plain_c.edge_edge, hew]⟩
    · exact D.not_rdom_edge hw ⟨_, hnx, he, hew.symm⟩

/-- Gonthier's `embed_rem`: the darts of `Gm` off the image of the interior of the disk map,
with `edge` unchanged and `node`, `face` given by `remNode`, `remFace`. -/
noncomputable abbrev embedRem : Hypermap where
  Dart := {y // ¬ D.rdom y}
  instFintype := Fintype.ofFinite _
  edge w := ⟨Gm.edge w, D.not_rdom_edge w.2⟩
  node w := ⟨D.remNode w, D.not_rdom_remNode w.2⟩
  face w := ⟨D.remFace w, D.not_rdom_remFace w.2⟩
  node_face_edge w := by
    apply Subtype.ext
    change D.remNode (D.remFace (Gm.edge w.1)) = w.1
    by_cases h : ∃ z ∈ rc, h1 (Gc.edge z) = Gm.edge (Gm.edge w.1)
    · obtain ⟨z, hz, hzw⟩ := h
      rw [D.remFace_of hz hzw, D.remNode_of (D.node_mem hz), Gc.face_edge_node, hzw,
        D.plain_m.edge_edge]
    · rw [D.remFace_of_not h]
      by_cases h' : ∃ z ∈ rc, h1 (Gc.edge z) = Gm.face (Gm.edge w.1)
      · exfalso
        obtain ⟨z, hz, hzw⟩ := h'
        have hw : w.1 = h1 (Gc.node (Gc.edge z)) := by
          rw [D.node _ (D.edge_not_mem hz), hzw, Gm.node_face_edge]
        have hn : Gc.node (Gc.edge z) ∉ rc := fun h'' =>
          D.edge_not_mem hz ((D.node_mem_iff _).1 h'')
        by_cases he : Gc.edge (Gc.node (Gc.edge z)) ∈ rc
        · exact h ⟨_, he, by rw [D.plain_c.edge_edge, ← hw, D.plain_m.edge_edge]⟩
        · exact w.2 ⟨_, hn, he, hw.symm⟩
      · rw [D.remNode_of_not h', Gm.node_face_edge]

/-- Gonthier's `embr`: the injection of the remainder map into `Gm`. -/
def embr : D.embedRem.Dart → Gm.Dart := Subtype.val

theorem embr_injective : Function.Injective D.embr := Subtype.val_injective

theorem not_rdom_of_mem {y : Gm.Dart} (hy : y ∈ (rc.map fun z => h1 (Gc.edge z)).reverse) :
    ¬ D.rdom y := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy)
  exact D.not_rdom_ring hz

/-- Gonthier's `embr_ring`: the border of the remainder map, the reverse of the image of the
border of the disk map. -/
noncomputable def embrRing : List D.embedRem.Dart :=
  (rc.map fun z => h1 (Gc.edge z)).reverse.pmap
    (fun y hy => (⟨y, D.not_rdom_of_mem hy⟩ : {y // ¬ D.rdom y})) fun _ h => h

theorem map_embrRing : D.embrRing.map D.embr = (rc.map fun z => h1 (Gc.edge z)).reverse := by
  rw [embrRing, List.map_pmap]
  simp [embr]

theorem mem_embrRing_iff (w : D.embedRem.Dart) :
    w ∈ D.embrRing ↔ ∃ z ∈ rc, h1 (Gc.edge z) = w.1 := by
  rw [List.mem_map_of_injective D.embr_injective (a := w) |>.symm, map_embrRing,
    List.mem_reverse, List.mem_map]
  rfl

/-- Gonthier's `ucycle_embr_ring`: the border of the remainder map is a duplicate-free node
cycle. -/
theorem ucycle_embrRing : UCycle (fun x y => D.embedRem.node x = y) D.embrRing := by
  refine ⟨?_, ?_⟩
  · have h1' : CyclePath (fun a b => ∃ z ∈ rc, a = h1 (Gc.edge z) ∧
        b = h1 (Gc.edge (Gc.face (Gc.edge z)))) (D.embrRing.map D.embr) := by
      rw [map_embrRing, cyclePath_reverse, cyclePath_map_iff]
      refine cyclePath_imp (fun a b ⟨ha, hab⟩ => ⟨b, hab ▸ List.next_mem _ _ _, rfl, ?_⟩)
        (cyclePath_next D.nodup)
      rw [← hab, ← D.node_eq_next ha, Gc.face_edge_node]
    rw [cyclePath_map_iff] at h1'
    refine cyclePath_imp (fun a b ⟨z, hz, ha, hb⟩ => Subtype.ext ?_) h1'
    change D.remNode a.1 = b.1
    change a.1 = _ at ha
    change b.1 = _ at hb
    rw [ha, hb, D.remNode_of hz]
  · have hnd : (rc.map fun z => h1 (Gc.edge z)).reverse.Nodup :=
      List.nodup_reverse.2 (D.nodup.map_on fun a ha b hb h => D.inj_edge ha hb h)
    rw [← D.map_embrRing] at hnd
    exact hnd.of_map _

/-- Gonthier's `embed_patch`: `Gm` is the patch of the disk and remainder maps. -/
theorem embed_patch : Patch D.embdd D.embr D.embdRing D.embrRing where
  injective_d := D.embdd_injective
  injective_r := D.embr_injective
  cycle_d := D.scycle_embdRing
  cycle_r := D.ucycle_embrRing
  map_ring_r := by rw [map_embrRing, map_embdd_embdRing]
  range_r := by
    intro x
    rw [map_embdd_embdRing]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      by_cases hr : x ∈ Set.range D.embdd
      · obtain ⟨u, rfl⟩ := hr
        right
        have hu : Gc.edge u.1 ∈ rc := by
          by_contra he
          exact hx ⟨u.1, u.2, he, rfl⟩
        exact List.mem_map.2 ⟨_, hu, by rw [D.plain_c.edge_edge]; rfl⟩
      · exact Or.inl hr
    · rintro (h | h)
      · exact ⟨⟨x, fun ⟨x', hx', _, hxx'⟩ => h ⟨⟨x', hx'⟩, hxx'⟩⟩, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
        exact ⟨⟨_, D.not_rdom_ring hz⟩, rfl⟩
  edge_d := by
    intro x hx
    rw [mem_embdRing_iff] at hx
    change h1 (if Gc.edge x.1 ∈ rc then _ else Gc.edge x.1) = Gm.edge (h1 x.1)
    simp only [hx, ↓reduceIte]
    exact D.edge _
  node_d := fun x => D.node x.1 x.2
  edge_r := fun _ => rfl
  node_r := by
    intro x hx
    rw [mem_embrRing_iff] at hx
    exact D.remNode_of_not hx

/-- Gonthier's `planar_embr`. -/
theorem planar_embedRem (hp : Gm.Planar) : D.embedRem.Planar := by
  have := genus_patch D.embed_patch
  unfold Planar at hp ⊢
  omega

/-- Gonthier's `plain_embr`. -/
theorem plain_embedRem : D.embedRem.Plain := ((plain_patch D.embed_patch).1 D.plain_m).2

/-- Gonthier's `cubic_embr`. -/
theorem quasicubic_embedRem : D.embedRem.Quasicubic D.embrRing :=
  ((cubic_patch D.embed_patch).1 D.cubic_m).2

/-- Gonthier's `embed_closure`: the ring traces of the remainder map along `rotr 1` of its
border are Kempe closed. -/
theorem embed_closure (hp : Gm.Planar) :
    KempeClosed (D.embedRem.RingTrace (D.embrRing.rotate (D.embrRing.length - 1))) :=
  kempe_map
    { plain := D.plain_embedRem
      quasicubic := fun x hx => D.quasicubic_embedRem x fun h => hx (List.mem_rotate.mpr h)
      ucycle := (uCycle_rotate _ _ _).mpr D.ucycle_embrRing
      planar := D.planar_embedRem hp }

/-- Gonthier's `cface_h1`: `h1` maps faces of `Gc` into faces of `Gm`. -/
theorem cface_map {x y : Gc.Dart} (h : Gc.cface x y) : Gm.cface (h1 x) (h1 y) := by
  have red : ∀ x, ∃ x', x' ∉ rc ∧ Gc.cface x x' ∧ Gm.cface (h1 x) (h1 x') := by
    intro x
    by_cases hx : x ∈ rc
    · have hfx : Gc.face x ∉ rc := by rw [D.face_mem_iff]; exact D.edge_not_mem hx
      refine ⟨_, hfx, Gc.cface_face x, ?_⟩
      have e : h1 x = Gm.edge (Gm.node (h1 (Gc.face x))) := by
        conv_lhs => rw [← Gc.edge_node_face x]
        rw [D.edge, D.node _ hfx]
      rw [e]
      have := Gm.cface_face (Gm.edge (Gm.node (h1 (Gc.face x))))
      rwa [Gm.face_edge_node] at this
    · exact ⟨x, hx, Gc.cface_refl x, Gm.cface_refl _⟩
  obtain ⟨x', hx', hxx', hhx⟩ := red x
  obtain ⟨y', hy', hyy', hhy⟩ := red y
  have hd : D.embedDisk.cface ⟨x', hx'⟩ ⟨y', hy'⟩ :=
    (D.cface_embedDisk _ _).2 (cface_trans (cface_symm hxx') (cface_trans h hyy'))
  exact cface_trans hhx (cface_trans (patch_face_d' D.embed_patch hd) (cface_symm hhy))

end EmbedData

end Hypermap

end MetaMathlibExt.FourColor
