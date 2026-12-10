/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/patch.v` in https://github.com/math-comp/fourcolor:
(c) Copyright 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.PatchLemmas

/-!
# Patching two hypermaps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`patch.v`).

A hypermap `G` is the *patch* of a "disk" hypermap `Gd` and a "remainder" hypermap `Gr` along
their borders `bGd` (a face-simple edge cycle of `Gd`) and `bGr` (a duplicate-free node cycle of
`Gr`) when `G` is obtained by glueing them along these borders. Patches are used in both
directions: with sewing, to deduce properties of a map glued from two pieces, and with snipping,
to deduce properties of the two pieces obtained by cutting a map along a ring.

## Main definitions

* `Hypermap.Patch hd hr bGd bGr`: `G` is the patch of `Gd` and `Gr` via `hd` and `hr`.
* `Hypermap.outer G hr`: the face closure of the range of `hr`.
* `Hypermap.gcompDisk G z`, `Hypermap.gcompRem G z`: the component of `z` and its complement,
  as hypermaps, with their projections `Hypermap.gcompd` and `Hypermap.gcompr`.

## Main statements

* `Hypermap.card_patch`, `Hypermap.plain_patch`, `Hypermap.cubic_patch`: darts, plainness and
  cubicity of a patch.
* `Hypermap.patch_face_d`, `Hypermap.patch_face_r`, `Hypermap.patch_fcard_face_d`,
  `Hypermap.patch_fcard_face_r`: faces of a patch.
* `Hypermap.genus_patch`, `Hypermap.planar_patch`: the genus of a patch is the sum of the genera
  of its pieces.
* `Hypermap.patch_bridgeless`, `Hypermap.bridgeless_patch`, `Hypermap.patch_connected_r`.
* `Hypermap.colorable_patch`: a patch is four-colourable exactly when its pieces have colourings
  with matching border traces.
* `Hypermap.minimal_counter_example_is_connected`: a minimal counterexample is connected.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Relation

namespace Hypermap

/-- `G` is the patch of `Gd` and `Gr` via `hd : Gd.Dart → G.Dart` and `hr : Gr.Dart → G.Dart`
along `bGd` and `bGr` (Gonthier's `patch`): `hd` and `hr` are injective; `bGd` is a face-simple
edge cycle of `Gd` and `bGr` a duplicate-free node cycle of `Gr`; `bGr.map hr` is the reverse of
`bGd.map hd`; the range of `hr` is the complement of the range of `hd` together with
`bGd.map hd`; `hd` commutes with `edge` off `bGd` and with `node` everywhere; `hr` commutes with
`edge` everywhere and with `node` off `bGr`. -/
structure Patch {G Gd Gr : Hypermap} (hd : Gd.Dart → G.Dart) (hr : Gr.Dart → G.Dart)
    (bGd : List Gd.Dart) (bGr : List Gr.Dart) : Prop where
  /-- `hd` is injective. -/
  injective_d : Function.Injective hd
  /-- `hr` is injective. -/
  injective_r : Function.Injective hr
  /-- The disk border is a face-simple edge cycle. -/
  cycle_d : Gd.SCycle (fun x y => Gd.edge x = y) bGd
  /-- The remainder border is a duplicate-free node cycle. -/
  cycle_r : UCycle (fun x y => Gr.node x = y) bGr
  /-- The two borders have reverse images. -/
  map_ring_r : bGr.map hr = (bGd.map hd).reverse
  /-- The range of `hr` is the complement of the range of `hd`, plus the border. -/
  range_r : ∀ x, x ∈ Set.range hr ↔ x ∉ Set.range hd ∨ x ∈ bGd.map hd
  /-- `hd` commutes with `edge` off the border. -/
  edge_d : ∀ x, x ∉ bGd → hd (Gd.edge x) = G.edge (hd x)
  /-- `hd` commutes with `node`. -/
  node_d : ∀ x, hd (Gd.node x) = G.node (hd x)
  /-- `hr` commutes with `edge`. -/
  edge_r : ∀ x, hr (Gr.edge x) = G.edge (hr x)
  /-- `hr` commutes with `node` off the border. -/
  node_r : ∀ x, x ∉ bGr → hr (Gr.node x) = G.node (hr x)


section PatchLemmas

variable {G Gd Gr : Hypermap} {hd : Gd.Dart → G.Dart} {hr : Gr.Dart → G.Dart}
  {bGd : List Gd.Dart} {bGr : List Gr.Dart}

/-- The outer region of a patch (Gonthier's `outer`): the face closure of the range of `hr`,
the darts `x` with `cface x y` for some `y` in the range of `hr`. -/
def outer (G : Hypermap) {Gr : Hypermap} (hr : Gr.Dart → G.Dart) : Set G.Dart :=
  {x | ∃ y ∈ Set.range hr, G.cface x y}

theorem mem_outer_of_cface (hr : Gr.Dart → G.Dart) {x y : G.Dart} (h : G.cface x y) :
    x ∈ G.outer hr ↔ y ∈ G.outer hr :=
  ⟨fun ⟨z, hz, hxz⟩ => ⟨z, hz, cface_trans (cface_symm h) hxz⟩,
    fun ⟨z, hz, hyz⟩ => ⟨z, hz, cface_trans h hyz⟩⟩

/-- The outer region is face-closed (Gonthier's `closed_outer`). -/
theorem closed_outer (hr : Gr.Dart → G.Dart) (x : G.Dart) :
    G.face x ∈ G.outer hr ↔ x ∈ G.outer hr :=
  (mem_outer_of_cface hr (G.cface_face x)).symm

theorem mem_outer_of_mem_range {x : G.Dart} (h : x ∈ Set.range hr) : x ∈ G.outer hr :=
  ⟨x, h, G.cface_refl x⟩

theorem node_eq_iff_eq_face_edge {a b : G.Dart} : G.node a = b ↔ a = G.face (G.edge b) :=
  ⟨fun h => by rw [← h, G.face_edge_node], fun h => by rw [h, G.node_face_edge]⟩

namespace Patch

variable (P : Patch hd hr bGd bGr)
include P

theorem nodup_d : bGd.Nodup := P.cycle_d.2.nodup

theorem nodup_r : bGr.Nodup := P.cycle_r.2

theorem length_r : bGr.length = bGd.length := by
  simpa using congrArg List.length P.map_ring_r

theorem mem_map_r_iff (x : G.Dart) : x ∈ bGr.map hr ↔ x ∈ bGd.map hd := by
  rw [P.map_ring_r, List.mem_reverse]

theorem range_d (x : G.Dart) : x ∈ Set.range hd ↔ x ∉ Set.range hr ∨ x ∈ bGd.map hd := by
  have := P.range_r x
  have : x ∈ bGd.map hd → x ∈ Set.range hd := fun h => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
    exact ⟨y, rfl⟩
  tauto

theorem mem_range_d_or_r (x : G.Dart) : x ∈ Set.range hd ∨ x ∈ Set.range hr := by
  have := P.range_r x
  tauto

theorem mem_range_d_and_r (x : G.Dart) :
    (x ∈ Set.range hd ∧ x ∈ Set.range hr) ↔ x ∈ bGd.map hd := by
  have := P.range_r x
  have : x ∈ bGd.map hd → x ∈ Set.range hd := fun h => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
    exact ⟨y, rfl⟩
  tauto

theorem hd_mem_range_r (xd : Gd.Dart) : hd xd ∈ Set.range hr ↔ xd ∈ bGd := by
  rw [P.range_r, List.mem_map_of_injective P.injective_d]
  simp

theorem hr_mem_range_d (xr : Gr.Dart) : hr xr ∈ Set.range hd ↔ xr ∈ bGr := by
  rw [P.range_d, ← P.mem_map_r_iff, List.mem_map_of_injective P.injective_r]
  simp

theorem edge_mem_d (xd : Gd.Dart) : Gd.edge xd ∈ bGd ↔ xd ∈ bGd :=
  ⟨fun h => (sameCycle_iff_mem_of_cyclePath (σ := Gd.edgePerm) P.cycle_d.1 h xd).1
    (cedge_symm (Gd.cedge_edge xd)), fun h => P.cycle_d.1.apply_mem h⟩

theorem node_mem_r (xr : Gr.Dart) : Gr.node xr ∈ bGr ↔ xr ∈ bGr :=
  ⟨fun h => (sameCycle_iff_mem_of_cyclePath (σ := Gr.nodePerm) P.cycle_r.1 h xr).1
    (cnode_symm (Gr.cnode_node xr)), fun h => P.cycle_r.1.apply_mem h⟩

theorem cedge_of_mem_d {xd yd : Gd.Dart} (hx : xd ∈ bGd) (hy : yd ∈ bGd) : Gd.cedge xd yd :=
  (sameCycle_iff_mem_of_cyclePath (σ := Gd.edgePerm) P.cycle_d.1 hx yd).2 hy

theorem cnode_of_mem_r {xr yr : Gr.Dart} (hx : xr ∈ bGr) (hy : yr ∈ bGr) : Gr.cnode xr yr :=
  (sameCycle_iff_mem_of_cyclePath (σ := Gr.nodePerm) P.cycle_r.1 hx yr).2 hy

theorem eq_of_cface_d {xd yd : Gd.Dart} (hx : xd ∈ bGd) (hy : yd ∈ bGd) (h : Gd.cface xd yd) :
    xd = yd :=
  P.cycle_d.2.eq_of_cface hx hy h

theorem hr_getElem (j : ℕ) (hj : j < bGr.length) :
    hr bGr[j] = hd (bGd[bGd.length - 1 - j]'(by have := P.length_r; omega)) := by
  have h := List.getElem_of_eq P.map_ring_r (i := j) (by simpa using hj)
  simpa [List.getElem_reverse] using h

theorem hd_getElem_inj {a b : ℕ} {ha : a < bGd.length} {hb : b < bGd.length}
    (h : hd bGd[a] = hd bGd[b]) : a = b :=
  (List.Nodup.getElem_inj_iff P.nodup_d).1 (P.injective_d h)

/-- Gonthier's `hdErN`: the disk border and the remainder border run in opposite directions. -/
theorem edge_hd_eq_iff (xd : Gd.Dart) (xr : Gr.Dart) :
    hd (Gd.edge xd) = hr xr ↔ hd xd = hr (Gr.node xr) := by
  by_cases hb : xd ∈ bGd
  swap
  · have h1 : hd (Gd.edge xd) ∉ Set.range hr := by rw [P.hd_mem_range_r, P.edge_mem_d]; exact hb
    have h2 : hd xd ∉ Set.range hr := by rw [P.hd_mem_range_r]; exact hb
    exact ⟨fun e => absurd ⟨xr, e.symm⟩ h1, fun e => absurd ⟨_, e.symm⟩ h2⟩
  have hn := P.length_r
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  rw [P.cycle_d.1.apply_getElem i hi]
  constructor
  · intro e
    have hxr : xr ∈ bGr := by rw [← P.hr_mem_range_d, ← e]; exact ⟨_, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hxr
    rw [P.hr_getElem] at e
    have e' := P.hd_getElem_inj e
    rw [P.cycle_r.1.apply_getElem j hj, P.hr_getElem]
    refine congrArg hd (List.getElem_idx_congr ?_ _)
    rw [succ_mod_eq hi] at e'
    rw [succ_mod_eq hj]
    split_ifs at * <;> omega
  · intro e
    have hnr : Gr.node xr ∈ bGr := by rw [← P.hr_mem_range_d, ← e]; exact ⟨_, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ((P.node_mem_r xr).1 hnr)
    rw [P.cycle_r.1.apply_getElem j hj, P.hr_getElem] at e
    have e' := P.hd_getElem_inj e
    rw [P.hr_getElem]
    refine congrArg hd (List.getElem_idx_congr ?_ _)
    rw [succ_mod_eq hj] at e'
    rw [succ_mod_eq hi]
    split_ifs at * <;> omega

/-- Gonthier's `bGdP`. -/
theorem exists_of_mem_d {xd : Gd.Dart} (hx : xd ∈ bGd) :
    ∃ xr, hd (Gd.edge xd) = hr xr ∧ hd xd = hr (Gr.node xr) := by
  obtain ⟨yr, hyr⟩ := (P.hd_mem_range_r xd).2 hx
  refine ⟨Gr.face (Gr.edge yr), (P.edge_hd_eq_iff _ _).2 ?_, ?_⟩ <;>
    rw [Gr.node_face_edge, hyr]

/-- Gonthier's `bGrP`. -/
theorem exists_of_mem_r {xr : Gr.Dart} (hx : xr ∈ bGr) :
    ∃ xd, hd (Gd.edge xd) = hr xr ∧ hd xd = hr (Gr.node xr) := by
  obtain ⟨yd, hyd⟩ := (P.hr_mem_range_d xr).2 hx
  refine ⟨Gd.node (Gd.face yd), ?_, (P.edge_hd_eq_iff _ _).1 ?_⟩ <;>
    rw [Gd.edge_node_face, hyd]

/-- Gonthier's `hdF`: `hd` commutes with `face` off the disk border. -/
theorem face_hd (xd : Gd.Dart) (hx : xd ∉ bGd) : hd (Gd.face xd) = G.face (hd xd) := by
  have h1 : Gd.node (Gd.face xd) ∉ bGd := by rw [← P.edge_mem_d, Gd.edge_node_face]; exact hx
  have := P.edge_d _ h1
  rw [Gd.edge_node_face, P.node_d] at this
  rw [this, G.face_edge_node]

/-- Gonthier's `hrF`: `hr` commutes with `face` at darts whose image is off the border. -/
theorem face_hr (xr : Gr.Dart) (hx : Gr.face xr ∉ bGr) : hr (Gr.face xr) = G.face (hr xr) := by
  have : hr xr = G.edge (G.node (hr (Gr.face xr))) := by
    rw [← P.node_r _ hx, ← P.edge_r, Gr.edge_node_face]
  rw [this, G.face_edge_node]

/-- Gonthier's `hdFrF`. -/
theorem face_hd_eq_iff (xd : Gd.Dart) (xr : Gr.Dart) :
    hd (Gd.face xd) = G.face (hr xr) ↔ hd xd = hr (Gr.face xr) := by
  have h1 : G.face (hr xr) = G.face (G.edge (hr (Gr.node (Gr.face xr)))) := by
    rw [← P.edge_r, Gr.edge_node_face]
  rw [h1, ← node_eq_iff_eq_face_edge, ← P.node_d, ← P.edge_hd_eq_iff, Gd.edge_node_face]

/-- The range of `hr` is edge-closed (Gonthier's `closed_Gr`). -/
theorem closed_Gr (x : G.Dart) : G.edge x ∈ Set.range hr ↔ x ∈ Set.range hr :=
  perm_apply_mem_iff G.edgePerm (fun _ ⟨y, hy⟩ => ⟨Gr.edge y, by rw [P.edge_r, hy]; rfl⟩) x

/-- The range of `hd` is node-closed (Gonthier's `closed_Gd`). -/
theorem closed_Gd (x : G.Dart) : G.node x ∈ Set.range hd ↔ x ∈ Set.range hd :=
  perm_apply_mem_iff G.nodePerm (fun _ ⟨y, hy⟩ => ⟨Gd.node y, by rw [P.node_d, hy]; rfl⟩) x

theorem eq_hd_of_not_mem_range_r {x : G.Dart} (hx : x ∉ Set.range hr) :
    ∃ xd, xd ∉ bGd ∧ hd xd = x := by
  obtain ⟨xd, rfl⟩ := (P.mem_range_d_or_r x).resolve_right hx
  exact ⟨xd, by rwa [← P.hd_mem_range_r], rfl⟩

theorem eq_hr_of_not_mem_range_d {x : G.Dart} (hx : x ∉ Set.range hd) :
    ∃ xr, xr ∉ bGr ∧ hr xr = x := by
  obtain ⟨xr, rfl⟩ := (P.mem_range_d_or_r x).resolve_left hx
  exact ⟨xr, by rwa [← P.hr_mem_range_d], rfl⟩

end Patch

variable (P : Patch hd hr bGd bGr)
include P

/-- The two pieces of a patch together have as many darts as `G` plus the border
(Gonthier's `card_patch`). -/
theorem card_patch :
    Fintype.card Gd.Dart + Fintype.card Gr.Dart = bGd.length + Fintype.card G.Dart := by
  classical
  have hs : (Finset.univ.image hd).card = Fintype.card Gd.Dart :=
    Finset.card_image_of_injective _ P.injective_d
  have ht : (Finset.univ.image hr).card = Fintype.card Gr.Dart :=
    Finset.card_image_of_injective _ P.injective_r
  have hu : Finset.univ.image hd ∪ Finset.univ.image hr = Finset.univ := by
    ext x
    simpa using P.mem_range_d_or_r x
  have hi : Finset.univ.image hd ∩ Finset.univ.image hr = (bGd.map hd).toFinset := by
    ext x
    simpa using P.mem_range_d_and_r x
  have hc : (bGd.map hd).toFinset.card = bGd.length := by
    rw [List.toFinset_card_of_nodup (P.nodup_d.map P.injective_d), List.length_map]
  have := Finset.card_union_add_card_inter (Finset.univ.image hd) (Finset.univ.image hr)
  rw [hu, hi, hc, Finset.card_univ, hs, ht] at this
  omega

/-- `G` is plain exactly when the disk is plain off its border and the remainder is plain
(Gonthier's `plain_patch`). -/
theorem plain_patch :
    G.Plain ↔ (∀ x, x ∉ bGd → Gd.edge (Gd.edge x) = x ∧ Gd.edge x ≠ x) ∧ Gr.Plain := by
  constructor
  · intro hG
    refine ⟨fun xd hb => ⟨P.injective_d ?_, fun e => (hG (hd xd)).2 ?_⟩,
      fun xr => ⟨P.injective_r ?_, fun e => (hG (hr xr)).2 ?_⟩⟩
    · have hb' : Gd.edge xd ∉ bGd := by rwa [P.edge_mem_d]
      rw [P.edge_d _ hb', P.edge_d _ hb, (hG _).1]
    · rw [← P.edge_d _ hb, e]
    · rw [P.edge_r, P.edge_r, (hG _).1]
    · rw [← P.edge_r, e]
  · rintro ⟨hGd, hGr⟩ x
    by_cases hx : x ∈ Set.range hr
    · obtain ⟨xr, rfl⟩ := hx
      rw [← P.edge_r, ← P.edge_r, (hGr xr).1]
      exact ⟨rfl, fun e => (hGr xr).2 (P.injective_r e)⟩
    · obtain ⟨xd, hb, rfl⟩ := P.eq_hd_of_not_mem_range_r hx
      have hb' : Gd.edge xd ∉ bGd := by rwa [P.edge_mem_d]
      rw [← P.edge_d _ hb, ← P.edge_d _ hb', (hGd xd hb).1]
      exact ⟨rfl, fun e => (hGd xd hb).2 (P.injective_d e)⟩

/-- `G` is cubic exactly when the disk is cubic and the remainder is cubic off its border
(Gonthier's `cubic_patch`). -/
theorem cubic_patch :
    G.Cubic ↔ Gd.Cubic ∧
      ∀ x, x ∉ bGr → Gr.node (Gr.node (Gr.node x)) = x ∧ Gr.node x ≠ x := by
  constructor
  · intro hG
    refine ⟨fun xd => ⟨P.injective_d ?_, fun e => (hG (hd xd)).2 ?_⟩,
      fun xr hb => ⟨P.injective_r ?_, fun e => (hG (hr xr)).2 ?_⟩⟩
    · rw [P.node_d, P.node_d, P.node_d, (hG _).1]
    · rw [← P.node_d, e]
    · have hb' : Gr.node xr ∉ bGr := by rwa [P.node_mem_r]
      have hb'' : Gr.node (Gr.node xr) ∉ bGr := by rwa [P.node_mem_r]
      rw [P.node_r _ hb'', P.node_r _ hb', P.node_r _ hb, (hG _).1]
    · rw [← P.node_r _ hb, e]
  · rintro ⟨hGd, hGr⟩ x
    by_cases hx : x ∈ Set.range hd
    · obtain ⟨xd, rfl⟩ := hx
      rw [← P.node_d, ← P.node_d, ← P.node_d, (hGd xd).1]
      exact ⟨rfl, fun e => (hGd xd).2 (P.injective_d e)⟩
    · obtain ⟨xr, hb, rfl⟩ := P.eq_hr_of_not_mem_range_d hx
      have hb' : Gr.node xr ∉ bGr := by rwa [P.node_mem_r]
      have hb'' : Gr.node (Gr.node xr) ∉ bGr := by rwa [P.node_mem_r]
      rw [← P.node_r _ hb, ← P.node_r _ hb', ← P.node_r _ hb'', (hGr xr hb).1]
      exact ⟨rfl, fun e => (hGr xr hb).2 (P.injective_r e)⟩

/-- The disk border meets `size bGd` face orbits of the disk (Gonthier's
`patch_fcard_face_d`). -/
theorem patch_fcard_face_d :
    Gd.fcard (fun _ => True) = bGd.length + Gd.fcard (Gd.kernel bGd) := by
  have hcl : RelClosed (fun x y => Gd.face x = y) (Gd.fband bGd) := by
    rintro x y rfl
    exact (Gd.fband_face bGd x).symm
  rw [← fcard_fband_of_simple P.cycle_d.2]
  have := nComp_add_compl hcl
  rw [← nComp_true_eq] at this
  exact this.symm

/-- A disk dart lies in the outer region exactly when it lies in the face band of the disk
border (Gonthier's `outer_hd`). -/
theorem outer_hd (xd : Gd.Dart) : hd xd ∈ G.outer hr ↔ Gd.fband bGd xd := by
  constructor
  · rintro ⟨y, hy, hc⟩
    obtain ⟨n, hn⟩ := cface_iff_exists_iterate.1 hc
    clear hc
    induction n generalizing xd with
    | zero =>
      subst hn
      exact fband_of_mem ((P.hd_mem_range_r xd).1 hy)
    | succ n ih =>
      by_cases hb : xd ∈ bGd
      · exact fband_of_mem hb
      rw [Function.iterate_succ_apply, ← P.face_hd _ hb] at hn
      exact (Gd.fband_face bGd xd).1 (ih _ hn)
  · rintro ⟨zd, hz, hc⟩
    obtain ⟨n, hn⟩ := cface_iff_exists_iterate.1 hc
    clear hc
    induction n generalizing xd with
    | zero =>
      subst hn
      exact mem_outer_of_mem_range ((P.hd_mem_range_r _).2 hz)
    | succ n ih =>
      by_cases hb : xd ∈ bGd
      · exact mem_outer_of_mem_range ((P.hd_mem_range_r _).2 hb)
      rw [Function.iterate_succ_apply] at hn
      have := ih _ hn
      rwa [P.face_hd _ hb, closed_outer] at this

theorem Patch.not_mem_of_not_outer {xd : Gd.Dart} (h : hd xd ∉ G.outer hr) : xd ∉ bGd :=
  fun hb => h ((outer_hd P xd).2 (fband_of_mem hb))

theorem Patch.mem_range_d_of_not_outer {x : G.Dart} (h : x ∉ G.outer hr) :
    x ∈ Set.range hd :=
  (P.mem_range_d_or_r x).resolve_right fun hx => h (mem_outer_of_mem_range hx)

/-- Off the outer region, `hd` reflects and preserves face connectivity (Gonthier's
`patch_face_d`). -/
theorem patch_face_d (xd yd : Gd.Dart) (h : hd xd ∉ G.outer hr) :
    Gd.cface xd yd ↔ G.cface (hd xd) (hd yd) := by
  rw [cface_iff_eqvGen, cface_iff_eqvGen]
  refine eqvGen_iff_of_strict (A := fun x => x ∉ G.outer hr)
    (fun _ _ h => G.reflTransGen_face_symm h) (fun _ _ h => Gd.reflTransGen_face_symm h) ?_
    P.injective_d
    (fun x hx => P.mem_range_d_of_not_outer hx) ?_ h
  · rintro x _ rfl hx
    rwa [closed_outer]
  · intro x' y' hx
    rw [← P.face_hd _ (P.not_mem_of_not_outer hx), P.injective_d.eq_iff]

/-- Gonthier's `cFhd`. -/
theorem Patch.cface_hd_face (xd : Gd.Dart) : G.cface (hd xd) (hd (Gd.face xd)) := by
  by_cases hb : xd ∈ bGd
  · have key : ∀ m yd, Gd.face^[m] yd = xd → G.cface (hd xd) (hd yd) := by
      intro m
      induction m with
      | zero => rintro yd rfl; exact G.cface_refl _
      | succ m ih =>
        intro yd hy
        by_cases hyd : yd ∈ bGd
        · rw [P.eq_of_cface_d hyd hb (hy ▸ Gd.cface_face_iterate yd (m + 1))]
          exact G.cface_refl _
        rw [Function.iterate_succ_apply] at hy
        have := ih _ hy
        rwa [P.face_hd _ hyd, cface_face_right] at this
    obtain ⟨m, hm⟩ := cface_iff_exists_iterate.1 (cface_symm (Gd.cface_face xd))
    exact key m _ hm
  · rw [P.face_hd _ hb]
    exact G.cface_face _

/-- `hd` preserves face connectivity (Gonthier's `patch_face_d'`). -/
theorem patch_face_d' {xd yd : Gd.Dart} (h : Gd.cface xd yd) : G.cface (hd xd) (hd yd) := by
  obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 h
  clear h
  induction n generalizing xd with
  | zero => exact G.cface_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact cface_trans (P.cface_hd_face xd) ih

theorem Patch.cface_edge_hd (xd : Gd.Dart) : G.cface (G.edge (hd xd)) (hd (Gd.edge xd)) := by
  have e : G.edge (hd xd) = G.edge (G.node (hd (Gd.face (Gd.edge xd)))) := by
    rw [← P.node_d, Gd.node_face_edge]
  rw [e]
  refine cface_trans (G.cface_face _) ?_
  rw [G.face_edge_node]
  exact patch_face_d' P (cface_symm (Gd.cface_face _))

/-- `hr` reflects and preserves face connectivity (Gonthier's `patch_face_r`). -/
theorem patch_face_r (xr yr : Gr.Dart) : Gr.cface xr yr ↔ G.cface (hr xr) (hr yr) := by
  have step : ∀ xr, G.cface (hr xr) (hr (Gr.face xr)) := by
    intro xr
    by_cases hb : Gr.face xr ∈ bGr
    · obtain ⟨xd, h1, h2⟩ := P.exists_of_mem_r hb
      have e : hr xr = G.edge (hd xd) := by rw [h2, ← P.edge_r, Gr.edge_node_face]
      rw [e, ← h1]
      exact P.cface_edge_hd xd
    · rw [P.face_hr _ hb]
      exact G.cface_face _
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := cface_iff_exists_iterate.1 h
    clear h
    induction n generalizing xr with
    | zero => exact G.cface_refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact cface_trans (step xr) (ih _)
  · intro h
    let Inv : G.Dart → Gr.Dart → Prop := fun x xr' =>
      (x ∈ Set.range hr → x = hr xr') ∧
        (x ∉ Set.range hr → ∃ xd yd, x = hd xd ∧ hd yd = hr xr' ∧ Gd.cface yd xd)
    have inv_hd : ∀ xd yd xr', hd yd = hr xr' → Gd.cface yd xd → Inv (hd xd) xr' := by
      intro xd yd xr' h1 h2
      refine ⟨fun hx => ?_, fun _ => ⟨xd, yd, rfl, h1, h2⟩⟩
      have hxd := (P.hd_mem_range_r xd).1 hx
      have hyd : yd ∈ bGd := (P.hd_mem_range_r yd).1 ⟨xr', h1.symm⟩
      rw [← P.eq_of_cface_d hyd hxd h2, h1]
    have inv_step : ∀ x xr', Inv x xr' → ∃ xr'', Gr.cface xr' xr'' ∧ Inv (G.face x) xr'' := by
      intro x xr' hinv
      by_cases hx : x ∈ Set.range hr
      · obtain rfl := hinv.1 hx
        refine ⟨Gr.face xr', Gr.cface_face _, ?_⟩
        by_cases hb : Gr.face xr' ∈ bGr
        · obtain ⟨xd, h1, h2⟩ := P.exists_of_mem_r hb
          have e : G.face (hr xr') = hd (Gd.face (Gd.edge xd)) := by
            have : hr xr' = G.edge (G.node (hd (Gd.face (Gd.edge xd)))) := by
              rw [← P.node_d, Gd.node_face_edge, h2, ← P.edge_r, Gr.edge_node_face]
            rw [this, G.face_edge_node]
          rw [e]
          exact inv_hd _ _ _ h1 (Gd.cface_face _)
        · rw [← P.face_hr _ hb]
          exact ⟨fun _ => rfl, fun h => absurd ⟨_, rfl⟩ h⟩
      · obtain ⟨xd, yd, rfl, h1, h2⟩ := hinv.2 hx
        have hb : xd ∉ bGd := by rwa [← P.hd_mem_range_r]
        refine ⟨xr', Gr.cface_refl _, ?_⟩
        rw [← P.face_hd _ hb]
        exact inv_hd _ yd _ h1 (cface_trans h2 (Gd.cface_face _))
    have main : ∀ n x xr', Inv x xr' → G.face^[n] x = hr yr → Gr.cface xr' yr := by
      intro n
      induction n with
      | zero =>
        intro x xr' hinv hn
        rw [Function.iterate_zero, id] at hn
        subst hn
        rw [P.injective_r (hinv.1 ⟨yr, rfl⟩)]
        exact Gr.cface_refl _
      | succ n ih =>
        intro x xr' hinv hn
        obtain ⟨xr'', h1, h2⟩ := inv_step x xr' hinv
        rw [Function.iterate_succ_apply] at hn
        exact cface_trans h1 (ih _ _ h2 hn)
    obtain ⟨n, hn⟩ := cface_iff_exists_iterate.1 h
    exact main n _ _ ⟨fun _ => rfl, fun h => absurd ⟨_, rfl⟩ h⟩ hn

/-- The remainder has as many faces as the outer region of `G` (Gonthier's
`patch_fcard_face_r`). -/
theorem patch_fcard_face_r : Gr.fcard (fun _ => True) = G.fcard (· ∈ G.outer hr) := by
  rw [fcard, fcard, nComp_adjunction (r' := fun x y => Gr.face x = y) ?_ hr ?_ ?_]
  · exact nComp_congr fun xr => ⟨fun _ => mem_outer_of_mem_range ⟨xr, rfl⟩, fun _ => trivial⟩
  · rintro x _ rfl
    exact (closed_outer hr x).symm
  · rintro x ⟨y, ⟨yr, rfl⟩, hxy⟩
    exact ⟨yr, cface_iff_eqvGen.1 hxy⟩
  · intro x' y' _
    rw [← cface_iff_eqvGen, ← cface_iff_eqvGen]
    exact patch_face_r P x' y'

omit P in
/-- The `glink`-closure of the range of `hr` (the set `a` in Gonthier's `genus_patch`): the
darts `glink`-connected to some dart in the range of `hr`. -/
def glinkClosure (G : Hypermap) {Gr : Hypermap} (hr : Gr.Dart → G.Dart) : G.Dart → Prop :=
  fun x => ∃ y ∈ Set.range hr, EqvGen G.glink x y

omit P in
theorem relClosed_glinkClosure : RelClosed G.glink (G.glinkClosure hr) := fun _ _ hxy =>
  ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, (EqvGen.rel _ _ hxy).symm.trans _ _ _ h⟩,
    fun ⟨z, hz, h⟩ => ⟨z, hz, (EqvGen.rel _ _ hxy).trans _ _ _ h⟩⟩

omit P in
theorem glinkClosure_of_mem_range {x : G.Dart} (h : x ∈ Set.range hr) : G.glinkClosure hr x :=
  ⟨x, h, EqvGen.refl _⟩

/-- `hr` reflects and preserves `glink`-connectivity. -/
theorem Patch.eqvGen_glink_r_iff (xr yr : Gr.Dart) :
    EqvGen Gr.glink xr yr ↔ EqvGen G.glink (hr xr) (hr yr) := by
  constructor
  · refine eqvGen_map hr fun a b hab => ?_
    rcases hab with rfl | rfl | rfl
    · exact EqvGen.rel _ _ (Or.inl (P.edge_r a).symm)
    · have h1 : EqvGen G.glink (hr (Gr.node a)) (hr (Gr.edge (Gr.node a))) :=
        EqvGen.rel _ _ (Or.inl (P.edge_r _).symm)
      have h2 : EqvGen G.glink (hr (Gr.edge (Gr.node a))) (hr a) := by
        have := eqvGen_glink_of_cface ((patch_face_r P _ _).1 (Gr.cface_face (Gr.edge (Gr.node a))))
        rwa [Gr.face_edge_node] at this
      exact (h1.trans _ _ _ h2).symm
    · exact eqvGen_glink_of_cface ((patch_face_r P _ _).1 (Gr.cface_face a))
  · intro h
    rw [eqvGen_glink_iff_clink] at h
    have hbr : ∀ a b, a ∈ bGr → b ∈ bGr → EqvGen Gr.glink a b :=
      fun a b ha hb => eqvGen_glink_of_cnode (P.cnode_of_mem_r ha hb)
    have key : ∀ y, ReflTransGen G.clink (hr xr) y → ∃ xr', EqvGen Gr.glink xr xr' ∧
        (y ∈ Set.range hr → y = hr xr') ∧ (y ∉ Set.range hr → xr' ∈ bGr) := by
      intro y hy
      induction hy with
      | refl => exact ⟨xr, EqvGen.refl _, fun _ => rfl, fun h => absurd ⟨xr, rfl⟩ h⟩
      | @tail b c _ hbc ih =>
        obtain ⟨xr', hxr', h1, h2⟩ := ih
        by_cases hb : b ∈ Set.range hr
        · obtain rfl := h1 hb
          rcases hbc with hbc | hbc
          · by_cases hc : c ∈ Set.range hr
            · obtain ⟨yr, rfl⟩ := hc
              by_cases hyb : yr ∈ bGr
              · obtain ⟨yd, hyd⟩ := (P.hr_mem_range_d yr).2 hyb
                have hx'b : xr' ∈ bGr := by
                  rw [← P.hr_mem_range_d, hbc, ← hyd, ← P.node_d]
                  exact ⟨_, rfl⟩
                exact ⟨yr, hxr'.trans _ _ _ (hbr _ _ hx'b hyb), fun _ => rfl,
                  fun h => absurd ⟨yr, rfl⟩ h⟩
              · rw [← P.node_r _ hyb] at hbc
                have := P.injective_r hbc
                exact ⟨yr, hxr'.trans _ _ _
                  (EqvGen.rel (r := Gr.glink) _ _ (Or.inr (Or.inl this.symm))).symm,
                  fun _ => rfl, fun h => absurd ⟨yr, rfl⟩ h⟩
            · obtain ⟨yd, -, rfl⟩ := P.eq_hd_of_not_mem_range_r hc
              have hx'b : xr' ∈ bGr := by
                rw [← P.hr_mem_range_d, hbc, ← P.node_d]
                exact ⟨_, rfl⟩
              exact ⟨xr', hxr', fun h => absurd h hc, fun _ => hx'b⟩
          · by_cases hc : c ∈ Set.range hr
            · obtain ⟨yr, rfl⟩ := hc
              have := (patch_face_r P xr' yr).2 (hbc ▸ G.cface_face _)
              exact ⟨yr, hxr'.trans _ _ _ (eqvGen_glink_of_cface this), fun _ => rfl,
                fun h => absurd ⟨yr, rfl⟩ h⟩
            · have hfb : Gr.face xr' ∈ bGr := by
                by_contra hfb
                exact hc ⟨_, (P.face_hr _ hfb).trans hbc⟩
              exact ⟨Gr.face xr', hxr'.trans _ _ _ (EqvGen.rel _ _ (Or.inr (Or.inr rfl))),
                fun h => absurd h hc, fun _ => hfb⟩
        · have hx'b := h2 hb
          obtain ⟨xd, hxd, rfl⟩ := P.eq_hd_of_not_mem_range_r hb
          by_cases hc : c ∈ Set.range hr
          · obtain ⟨yr, rfl⟩ := hc
            have hyb : yr ∈ bGr := by
              rcases hbc with hbc | hbc
              · by_contra hyb
                rw [← P.node_r _ hyb] at hbc
                exact hb ⟨_, hbc.symm⟩
              · rw [← P.hr_mem_range_d, ← hbc, ← P.face_hd _ hxd]
                exact ⟨_, rfl⟩
            exact ⟨yr, hxr'.trans _ _ _ (hbr _ _ hx'b hyb), fun _ => rfl,
              fun h => absurd ⟨yr, rfl⟩ h⟩
          · exact ⟨xr', hxr', fun h => absurd h hc, fun _ => hx'b⟩
    obtain ⟨xr', h1, h2, -⟩ := key _ h
    rwa [P.injective_r (h2 ⟨yr, rfl⟩)]

theorem Patch.numComponents_r : Gr.numComponents = nComp G.glink (G.glinkClosure hr) := by
  rw [numComponents_eq, nComp_adjunction (r' := Gr.glink) relClosed_glinkClosure hr ?_ ?_]
  · exact nComp_congr fun xr => ⟨fun _ => glinkClosure_of_mem_range ⟨xr, rfl⟩, fun _ => trivial⟩
  · rintro x ⟨y, ⟨yr, rfl⟩, h⟩
    exact ⟨yr, h⟩
  · intro xr yr _
    exact P.eqvGen_glink_r_iff xr yr

theorem Patch.length_eq_zero_r : bGr = [] ↔ bGd = [] := by
  rw [← List.length_eq_zero_iff, P.length_r, List.length_eq_zero_iff]

theorem Patch.nComp_edge_d :
    nComp (fun x y => Gd.edge x = y) (· ∈ bGd) = if bGd = [] then 0 else 1 := by
  split_ifs with h
  · exact nComp_eq_zero (by simp [h])
  · obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ h
    exact nComp_eq_one hx₀ fun y hy => cedge_iff_eqvGen.1 (P.cedge_of_mem_d hx₀ hy)

theorem Patch.nComp_node_r :
    nComp (fun x y => Gr.node x = y) (· ∈ bGr) = if bGd = [] then 0 else 1 := by
  by_cases h : bGd = []
  · simp only [h, ↓reduceIte]
    exact nComp_eq_zero (by simp [P.length_eq_zero_r.2 h])
  · simp only [h, ↓reduceIte]
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ (mt P.length_eq_zero_r.1 h)
    exact nComp_eq_one hx₀ fun y hy => cnode_iff_eqvGen.1 (P.cnode_of_mem_r hx₀ hy)

theorem Patch.nComp_glink_d :
    nComp Gd.glink (fun xd => G.glinkClosure hr (hd xd)) = if bGd = [] then 0 else 1 := by
  split_ifs with h
  · have hr0 : bGr = [] := P.length_eq_zero_r.2 h
    have hcl : RelClosed G.glink (· ∈ Set.range hr) := by
      refine relClosed_of_forward (fun _ _ h => G.reflTransGen_glink_symm h) ?_
      rintro _ y hxy ⟨xr, rfl⟩
      rcases hxy with rfl | rfl | rfl
      · exact ⟨_, P.edge_r xr⟩
      · exact ⟨_, P.node_r xr (by simp [hr0])⟩
      · exact ⟨_, P.face_hr xr (by simp [hr0])⟩
    refine nComp_eq_zero fun xd ⟨y, hy, hxy⟩ => ?_
    have := (P.hd_mem_range_r xd).1 ((hcl.eqvGen hxy).2 hy)
    simp [h] at this
  · obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ h
    refine nComp_eq_one (glinkClosure_of_mem_range ((P.hd_mem_range_r x₀).2 hx₀)) ?_
    rintro yd ⟨z, hz, hyz⟩
    rw [eqvGen_glink_iff_clink] at hyz
    suffices ∀ x, ReflTransGen G.clink x z → ∀ yd, x = hd yd → EqvGen Gd.glink yd x₀ from
      (this _ hyz yd rfl).symm
    have base : ∀ yd, yd ∈ bGd → EqvGen Gd.glink yd x₀ :=
      fun yd hyd => eqvGen_glink_of_cedge (P.cedge_of_mem_d hyd hx₀)
    intro x hx
    induction hx using ReflTransGen.head_induction_on with
    | refl =>
      rintro yd rfl
      exact base yd ((P.hd_mem_range_r yd).1 hz)
    | head hxw _ ih =>
      rintro yd rfl
      by_cases hyd : yd ∈ bGd
      · exact base yd hyd
      rcases hxw with hxw | hxw
      · have hw : _ = hd (Gd.face (Gd.edge yd)) := G.node_injective
          (hxw.symm.trans (by rw [← P.node_d, Gd.node_face_edge]))
        exact (EqvGen.rel (r := Gd.glink) _ _
          (Or.inr (Or.inl (Gd.node_face_edge yd)))).symm.trans _ _ _
          (ih _ hw)
      · exact (EqvGen.rel (r := Gd.glink) _ _ (Or.inr (Or.inr rfl))).trans _ _ _
          (ih _ (by rw [← hxw, P.face_hd _ hyd]))

theorem Patch.relClosed_glinkClosure_d :
    RelClosed Gd.glink (fun xd => G.glinkClosure hr (hd xd)) := by
  refine relClosed_of_forward (fun _ _ h => Gd.reflTransGen_glink_symm h) ?_
  intro x y hxy hx
  have hc := relClosed_glinkClosure (G := G) (hr := hr)
  rcases hxy with rfl | rfl | rfl
  · by_cases hb : x ∈ bGd
    · exact glinkClosure_of_mem_range ((P.hd_mem_range_r _).2 ((P.edge_mem_d x).2 hb))
    · rw [P.edge_d _ hb]
      exact (hc _ _ (Or.inl rfl)).1 hx
  · rw [P.node_d]
    exact (hc _ _ (Or.inr (Or.inl rfl))).1 hx
  · exact (hc.eqvGen (eqvGen_glink_of_cface (P.cface_hd_face x))).1 hx

/-- The genus of a patch is the sum of the genera of its pieces (Gonthier's `genus_patch`). -/
theorem genus_patch : G.genus = Gd.genus + Gr.genus := by
  -- orbit counts of `G`, split along the pieces
  have cE : numOrbits G.edgePerm = nComp (fun x y => G.edge x = y) (· ∈ Set.range hr) +
      nComp (fun x y => G.edge x = y) (· ∉ Set.range hr) := by
    rw [numOrbits_edgePerm_eq, nComp_true_eq, nComp_add_compl]
    rintro x _ rfl
    exact (P.closed_Gr x).symm
  have cN : numOrbits G.nodePerm = nComp (fun x y => G.node x = y) (· ∈ Set.range hd) +
      nComp (fun x y => G.node x = y) (· ∉ Set.range hd) := by
    rw [numOrbits_nodePerm_eq, nComp_true_eq, nComp_add_compl]
    rintro x _ rfl
    exact (P.closed_Gd x).symm
  have cF : numOrbits G.facePerm = nComp (fun x y => G.face x = y) (· ∈ G.outer hr) +
      nComp (fun x y => G.face x = y) (· ∉ G.outer hr) := by
    rw [numOrbits_facePerm_eq, nComp_true_eq, nComp_add_compl]
    rintro x _ rfl
    exact (closed_outer hr x).symm
  have cC : G.numComponents = nComp G.glink (G.glinkClosure hr) +
      nComp G.glink (fun x => ¬ G.glinkClosure hr x) := by
    rw [numComponents_eq, nComp_true_eq, nComp_add_compl relClosed_glinkClosure]
  -- orbit counts of the disk
  have dE : numOrbits Gd.edgePerm = (if bGd = [] then 0 else 1) +
      nComp (fun x y => G.edge x = y) (· ∉ Set.range hr) := by
    have hcl : RelClosed (fun x y => Gd.edge x = y) (· ∈ bGd) := by
      rintro x _ rfl
      exact (P.edge_mem_d x).symm
    rw [numOrbits_edgePerm_eq, nComp_true_eq, ← nComp_add_compl hcl, P.nComp_edge_d,
      nComp_eq_of_strict (r' := fun x y => Gd.edge x = y) (h := hd)
        (fun _ _ h => G.reflTransGen_edge_symm h) (fun _ _ h => Gd.reflTransGen_edge_symm h)
        ?_ P.injective_d (fun x hx => (P.mem_range_d_or_r x).resolve_right hx) ?_]
    · exact congrArg _ (nComp_congr fun xd => not_congr (P.hd_mem_range_r xd).symm)
    · rintro x _ rfl hx
      rwa [P.closed_Gr]
    · intro x' y' hx
      rw [← P.edge_d _ (by rwa [← P.hd_mem_range_r]), P.injective_d.eq_iff]
  have dF : numOrbits Gd.facePerm = bGd.length +
      nComp (fun x y => G.face x = y) (· ∉ G.outer hr) := by
    have := patch_fcard_face_d P
    rw [fcard, fcard] at this
    rw [numOrbits_facePerm_eq, this,
      nComp_eq_of_strict (r' := fun x y => Gd.face x = y) (h := hd) (A := (· ∉ G.outer hr))
        (fun _ _ h => G.reflTransGen_face_symm h) (fun _ _ h => Gd.reflTransGen_face_symm h)
        ?_ P.injective_d (fun x hx => P.mem_range_d_of_not_outer hx) ?_]
    · exact congrArg _ (nComp_congr fun xd => not_congr (outer_hd P xd).symm)
    · rintro x _ rfl hx
      rwa [closed_outer]
    · intro x' y' hx
      rw [← P.face_hd _ (P.not_mem_of_not_outer hx), P.injective_d.eq_iff]
  have dN : numOrbits Gd.nodePerm = nComp (fun x y => G.node x = y) (· ∈ Set.range hd) := by
    rw [numOrbits_nodePerm_eq,
      nComp_eq_of_strict (r' := fun x y => Gd.node x = y) (h := hd) (A := (· ∈ Set.range hd))
        (fun _ _ h => G.reflTransGen_node_symm h) (fun _ _ h => Gd.reflTransGen_node_symm h)
        ?_ P.injective_d (fun x hx => hx) ?_]
    · exact nComp_congr fun xd => ⟨fun _ => ⟨xd, rfl⟩, fun _ => trivial⟩
    · rintro x _ rfl hx
      rwa [P.closed_Gd]
    · intro x' y' _
      rw [← P.node_d, P.injective_d.eq_iff]
  have dC : Gd.numComponents = (if bGd = [] then 0 else 1) +
      nComp G.glink (fun x => ¬ G.glinkClosure hr x) := by
    rw [numComponents_eq, nComp_true_eq, ← nComp_add_compl P.relClosed_glinkClosure_d,
      P.nComp_glink_d,
      nComp_eq_of_strict (r' := Gd.glink) (h := hd) (A := fun x => ¬ G.glinkClosure hr x)
        (fun _ _ h => G.reflTransGen_glink_symm h) (fun _ _ h => Gd.reflTransGen_glink_symm h)
        ?_ P.injective_d ?_ ?_]
    · rintro x y hxy hx
      exact (relClosed_glinkClosure.compl x y hxy).1 hx
    · intro x hx
      exact (P.mem_range_d_or_r x).resolve_right fun h => hx (glinkClosure_of_mem_range h)
    · intro x' y' hx
      have hb : x' ∉ bGd := fun hb =>
        hx (glinkClosure_of_mem_range ((P.hd_mem_range_r x').2 hb))
      simp only [glink, ← P.edge_d _ hb, ← P.node_d, ← P.face_hd _ hb, P.injective_d.eq_iff]
  -- orbit counts of the remainder
  have rE : numOrbits Gr.edgePerm = nComp (fun x y => G.edge x = y) (· ∈ Set.range hr) := by
    rw [numOrbits_edgePerm_eq,
      nComp_eq_of_strict (r' := fun x y => Gr.edge x = y) (h := hr) (A := (· ∈ Set.range hr))
        (fun _ _ h => G.reflTransGen_edge_symm h) (fun _ _ h => Gr.reflTransGen_edge_symm h)
        ?_ P.injective_r (fun x hx => hx) ?_]
    · exact nComp_congr fun xr => ⟨fun _ => ⟨xr, rfl⟩, fun _ => trivial⟩
    · rintro x _ rfl hx
      rwa [P.closed_Gr]
    · intro x' y' _
      rw [← P.edge_r, P.injective_r.eq_iff]
  have rN : numOrbits Gr.nodePerm = (if bGd = [] then 0 else 1) +
      nComp (fun x y => G.node x = y) (· ∉ Set.range hd) := by
    have hcl : RelClosed (fun x y => Gr.node x = y) (· ∈ bGr) := by
      rintro x _ rfl
      exact (P.node_mem_r x).symm
    rw [numOrbits_nodePerm_eq, nComp_true_eq, ← nComp_add_compl hcl, P.nComp_node_r,
      nComp_eq_of_strict (r' := fun x y => Gr.node x = y) (h := hr)
        (fun _ _ h => G.reflTransGen_node_symm h) (fun _ _ h => Gr.reflTransGen_node_symm h)
        ?_ P.injective_r (fun x hx => (P.mem_range_d_or_r x).resolve_left hx) ?_]
    · exact congrArg _ (nComp_congr fun xr => not_congr (P.hr_mem_range_d xr).symm)
    · rintro x _ rfl hx
      rwa [P.closed_Gd]
    · intro x' y' hx
      rw [← P.node_r _ (by rwa [← P.hr_mem_range_d]), P.injective_r.eq_iff]
  have rF : numOrbits Gr.facePerm = nComp (fun x y => G.face x = y) (· ∈ G.outer hr) := by
    rw [numOrbits_facePerm_eq]
    exact patch_fcard_face_r P
  have rC := P.numComponents_r
  have hcard := card_patch P
  have hG := G.eulerLhs_eq
  have hGd := Gd.eulerLhs_eq
  have hGr := Gr.eulerLhs_eq
  simp only [eulerLhs, eulerRhs] at hG hGd hGr
  generalize (if bGd = [] then 0 else 1) = b at dE dC rN
  omega

/-- A patch is planar exactly when both pieces are (Gonthier's `planar_patch`). -/
theorem planar_patch : G.Planar ↔ Gd.Planar ∧ Gr.Planar := by
  simp only [Planar, genus_patch P]
  omega

/-- A patch is four-colourable exactly when its pieces have colourings whose border traces match
(Gonthier's `colorable_patch`): some `et` is a ring trace of `bGd` in `Gd` while
`rot 1 (rev et)` is a ring trace of `bGr` in `Gr`. -/
theorem colorable_patch :
    G.FourColorable ↔ ∃ et, Gd.RingTrace bGd et ∧ Gr.RingTrace bGr (et.reverse.rotate 1) := by
  constructor
  · intro hcol
    obtain ⟨k, hk⟩ := (fourColorable_iff_exists_coloring G).1 hcol
    refine ⟨trace ((bGd.map hd).map k), ⟨k ∘ hd, ⟨fun xd => ?_, fun xd => ?_⟩, by
      rw [List.map_map]⟩, ⟨k ∘ hr, ⟨fun xr => ?_, fun xr => ?_⟩, ?_⟩⟩
    · change k (hd (Gd.edge xd)) ≠ k (hd xd)
      rw [← hk.eq_of_cface (P.cface_edge_hd xd)]
      exact hk.1 _
    · exact (hk.eq_of_cface (patch_face_d' P (Gd.cface_face xd))).symm
    · change k (hr (Gr.edge xr)) ≠ k (hr xr)
      rw [P.edge_r]
      exact hk.1 _
    · exact (hk.eq_of_cface ((patch_face_r P _ _).1 (Gr.cface_face xr))).symm
    · rw [← List.map_map, P.map_ring_r, List.map_reverse, trace_rev]
  · rintro ⟨et, ⟨kd, hkd, rfl⟩, ⟨kr, hkr, hrt⟩⟩
    have ht : trace (bGd.reverse.map kd) = trace (bGr.map kr) := by
      rw [List.map_reverse, trace_rev, hrt]
    obtain ⟨c, hc⟩ := exists_map_add_of_trace_eq ht
    set kd' : Gd.Dart → Color := fun x => c + kd x with hkd'_def
    have hkd' : Coloring kd' := hkd.comp (Color.add_left_injective c)
    have hmap : bGd.reverse.map kd' = bGr.map kr := by
      rw [← hc, List.map_map]
      rfl
    have eq_kdr : ∀ xd xr, hd xd = hr xr → kd' xd = kr xr := by
      intro xd xr e
      have hxr : xr ∈ bGr := by rw [← P.hr_mem_range_d, ← e]; exact ⟨_, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hxr
      rw [P.hr_getElem] at e
      have hk := List.getElem_of_eq hmap (i := j) (by simpa [P.length_r] using hj)
      simp only [List.getElem_map, List.getElem_reverse] at hk
      rw [P.injective_d e]
      exact hk
    classical
    let k : G.Dart → Color := fun x =>
      if hx : x ∈ Set.range hr then kr hx.choose
      else if hy : x ∈ Set.range hd then kd' hy.choose else 0
    have kr_eq : ∀ xr, k (hr xr) = kr xr := by
      intro xr
      have hx : hr xr ∈ Set.range hr := ⟨xr, rfl⟩
      rw [show k (hr xr) = kr hx.choose by simp only [k, hx, ↓reduceDIte],
        P.injective_r hx.choose_spec]
    have kd_eq : ∀ xd, k (hd xd) = kd' xd := by
      intro xd
      by_cases hx : hd xd ∈ Set.range hr
      · rw [show k (hd xd) = kr hx.choose by simp only [k, hx, ↓reduceDIte]]
        exact (eq_kdr _ _ hx.choose_spec.symm).symm
      · have hy : hd xd ∈ Set.range hd := ⟨xd, rfl⟩
        rw [show k (hd xd) = kd' hy.choose by simp only [k, hx, hy, ↓reduceDIte],
          P.injective_d hy.choose_spec]
    refine (fourColorable_iff_exists_coloring G).2 ⟨k, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x ∈ Set.range hr
      · obtain ⟨xr, rfl⟩ := hx
        rw [← P.edge_r, kr_eq, kr_eq]
        exact hkr.1 xr
      · obtain ⟨xd, hb, rfl⟩ := P.eq_hd_of_not_mem_range_r hx
        rw [← P.edge_d _ hb, kd_eq, kd_eq]
        exact hkd'.1 xd
    · by_cases hx : x ∈ Set.range hr
      · obtain ⟨xr, rfl⟩ := hx
        by_cases hf : G.face (hr xr) ∈ Set.range hr
        · obtain ⟨yr, hyr⟩ := hf
          rw [← hyr, kr_eq, kr_eq]
          exact (hkr.eq_of_cface ((patch_face_r P _ _).2 (hyr ▸ G.cface_face _))).symm
        · obtain ⟨yd, -, hyd⟩ := P.eq_hd_of_not_mem_range_r hf
          have e : hd (Gd.face (Gd.edge (Gd.node yd))) = G.face (hr xr) := by
            rw [Gd.face_edge_node, hyd]
          rw [← hyd, kd_eq, kr_eq, ← Gd.face_edge_node yd, hkd'.2,
            eq_kdr _ _ ((P.face_hd_eq_iff _ _).1 e), hkr.2]
      · obtain ⟨xd, hb, rfl⟩ := P.eq_hd_of_not_mem_range_r hx
        rw [← P.face_hd _ hb, kd_eq, kd_eq]
        exact hkd'.2 xd

/-- The pieces of a bridgeless patch are bridgeless (Gonthier's `patch_bridgeless`). -/
theorem patch_bridgeless (hG : G.Bridgeless) : Gd.Bridgeless ∧ Gr.Bridgeless := by
  refine ⟨fun xd h => hG (hd xd) ?_, fun xr h => hG (hr xr) ?_⟩
  · exact cface_trans (patch_face_d' P h) (cface_symm (P.cface_edge_hd xd))
  · rw [← P.edge_r]
    exact (patch_face_r P _ _).1 h

/-- A patch of bridgeless pieces along a chordless disk border is bridgeless (Gonthier's
`bridgeless_patch`). -/
theorem bridgeless_patch (hGd : Gd.Bridgeless) (hGr : Gr.Bridgeless) (hc : Gd.Chordless bGd) :
    G.Bridgeless := by
  intro x hx
  by_cases hxr : x ∈ Set.range hr
  · obtain ⟨xr, rfl⟩ := hxr
    apply hGr xr
    rw [patch_face_r P, P.edge_r]
    exact hx
  obtain ⟨xd, hb, rfl⟩ := P.eq_hd_of_not_mem_range_r hxr
  rw [← P.edge_d _ hb] at hx
  by_cases ho : hd xd ∈ G.outer hr
  swap
  · exact hGd xd ((patch_face_d P _ _ ho).2 hx)
  have ho' : hd (Gd.edge xd) ∈ G.outer hr := (mem_outer_of_cface hr hx).1 ho
  obtain ⟨yd, hy, hxy⟩ := (outer_hd P xd).1 ho
  obtain ⟨zd, hz, hez⟩ := (outer_hd P _).1 ho'
  have hyz : G.cface (hd yd) (hd zd) :=
    cface_trans (patch_face_d' P (cface_symm hxy)) (cface_trans hx (patch_face_d' P hez))
  obtain ⟨yr, h1, h2⟩ := P.exists_of_mem_d hy
  rcases hc yd hy zd hz ⟨xd, cface_symm hxy, hez⟩ with hzp | hzn
  · have hez' : Gd.edge zd = yd := by
      rw [hzp]
      exact P.cycle_d.1.apply_prev P.nodup_d hy
    apply hGr (Gr.node (Gr.node yr))
    rw [← cface_face_right, Gr.face_edge_node, patch_face_r P]
    have e : hd zd = hr (Gr.node (Gr.node yr)) := (P.edge_hd_eq_iff _ _).1 (by rw [hez', h2])
    rw [← e, ← h2]
    exact cface_symm hyz
  · have hzn' : zd = Gd.edge yd := by
      rw [hzn]
      exact P.cycle_d.1.next_eq P.nodup_d hy
    apply hGr (Gr.node yr)
    rw [← cface_face_right, Gr.face_edge_node, patch_face_r P, ← h2, ← h1, ← hzn']
    exact hyz

/-- The remainder of a connected patch is connected, if it has a dart (Gonthier's
`patch_connected_r`). -/
theorem patch_connected_r (hG : G.Connected) (hne : Nonempty Gr.Dart) : Gr.Connected := by
  obtain ⟨xr⟩ := hne
  have hsub : Subsingleton (Quotient (EqvGen.setoid G.glink)) :=
    (Nat.card_eq_one_iff_unique.1 hG).1
  rw [Connected, P.numComponents_r]
  exact nComp_eq_one (glinkClosure_of_mem_range ⟨xr, rfl⟩) fun x _ =>
    Quotient.exact (Subsingleton.elim (Quotient.mk (EqvGen.setoid G.glink) (hr xr)) _)

end PatchLemmas

/-! ### Patching the components of a hypermap -/

section PatchGcomp

variable (G : Hypermap) (z : G.Dart)

/-- The disk of the component of `z` (Gonthier's `gcomp_disk`): the hypermap whose darts are
the darts `x` of `G` with `EqvGen G.glink z x`, with `edge`, `node` and `face` restricted from
`G`. -/
noncomputable abbrev gcompDisk : Hypermap where
  Dart := {x // EqvGen G.glink z x}
  instFintype := Fintype.ofFinite _
  edge u := ⟨G.edge u.1, u.2.trans _ _ _ (EqvGen.rel _ _ (Or.inl rfl))⟩
  node u := ⟨G.node u.1, u.2.trans _ _ _ (EqvGen.rel _ _ (Or.inr (Or.inl rfl)))⟩
  face u := ⟨G.face u.1, u.2.trans _ _ _ (EqvGen.rel _ _ (Or.inr (Or.inr rfl)))⟩
  node_face_edge u := Subtype.ext (G.node_face_edge u.1)

/-- The remainder of the component of `z` (Gonthier's `gcomp_rem`): the hypermap whose darts
are the darts `x` of `G` with `¬ EqvGen G.glink z x`, with `edge`, `node` and `face` restricted
from `G`. -/
noncomputable abbrev gcompRem : Hypermap where
  Dart := {x // ¬ EqvGen G.glink z x}
  instFintype := Fintype.ofFinite _
  edge u := ⟨G.edge u.1, fun h =>
    u.2 (h.trans _ _ _ (EqvGen.rel (r := G.glink) _ _ (Or.inl rfl)).symm)⟩
  node u := ⟨G.node u.1, fun h =>
    u.2 (h.trans _ _ _ (EqvGen.rel (r := G.glink) _ _ (Or.inr (Or.inl rfl))).symm)⟩
  face u := ⟨G.face u.1, fun h =>
    u.2 (h.trans _ _ _ (EqvGen.rel (r := G.glink) _ _ (Or.inr (Or.inr rfl))).symm)⟩
  node_face_edge u := Subtype.ext (G.node_face_edge u.1)

/-- The projection of `gcompDisk G z` into `G` (Gonthier's `gcompd`): `u ↦ u.1`. -/
def gcompd (u : (G.gcompDisk z).Dart) : G.Dart := u.1

/-- The projection of `gcompRem G z` into `G` (Gonthier's `gcompr`): `u ↦ u.1`. -/
def gcompr (u : (G.gcompRem z).Dart) : G.Dart := u.1

/-- `G` is the patch of the component of `z` and its complement along empty borders (Gonthier's
`patch_gcomp`). -/
theorem patch_gcomp : Patch (G.gcompd z) (G.gcompr z) [] [] where
  injective_d := Subtype.val_injective
  injective_r := Subtype.val_injective
  cycle_d := ⟨trivial, List.Pairwise.nil⟩
  cycle_r := ⟨trivial, List.nodup_nil⟩
  map_ring_r := rfl
  range_r x := by
    constructor
    · rintro ⟨u, rfl⟩
      refine Or.inl fun ⟨v, hv⟩ => u.2 ?_
      have hv' : v.1 = u.1 := hv
      exact hv' ▸ v.2
    · rintro (h | h)
      · exact ⟨⟨x, fun hx => h ⟨⟨x, hx⟩, rfl⟩⟩, rfl⟩
      · simp at h
  edge_d _ _ := rfl
  node_d _ := rfl
  edge_r _ := rfl
  node_r _ _ := rfl

end PatchGcomp

/-- A minimal counterexample is connected (Gonthier's `minimal_counter_example_is_connected`). -/
theorem minimal_counter_example_is_connected {G : Hypermap} (h : G.MinimalCounterExample) :
    G.Connected := by
  by_contra hcc
  apply h.noncolorable
  rcases isEmpty_or_nonempty G.Dart with hE | ⟨⟨z⟩⟩
  · exact ⟨fun _ => 0, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  have P := G.patch_gcomp z
  have hpl := (planar_patch P).1 h.planar
  have hbr := patch_bridgeless P h.bridgeless
  have hpn := (plain_patch P).1 h.plain
  have hpd : (G.gcompDisk z).Precubic :=
    precubic_of_node_comm (G.gcompd z) Subtype.val_injective (fun _ => rfl) h.precubic
  have hpr : (G.gcompRem z).Precubic :=
    precubic_of_node_comm (G.gcompr z) Subtype.val_injective (fun _ => rfl) h.precubic
  have hx : ∃ x, ¬ EqvGen G.glink z x := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hcc (Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ z⟩⟩)
    induction a, b using Quotient.inductionOn₂ with
    | h x y => exact Quotient.sound ((hall x).symm.trans _ _ _ (hall y))
  obtain ⟨x, hx⟩ := hx
  have ltd : @Fintype.card _ (G.gcompDisk z).instFintype < Fintype.card G.Dart := by
    classical
    have := Fintype.card_subtype_lt (p := fun x => EqvGen G.glink z x) hx
    convert this
  have ltr : @Fintype.card _ (G.gcompRem z).instFintype < Fintype.card G.Dart := by
    classical
    have := Fintype.card_subtype_lt (p := fun x => ¬ EqvGen G.glink z x) (x := z)
      (not_not.2 (EqvGen.refl z))
    convert this
  refine (colorable_patch P).2 ⟨[], ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (fourColorable_iff_exists_coloring _).1 (h.minimal _
      { planar := hpl.1, bridgeless := hbr.1, plain := fun x => hpn.1 x (by simp),
        precubic := hpd } ltd)
    exact ⟨k, hk, rfl⟩
  · obtain ⟨k, hk⟩ := (fourColorable_iff_exists_coloring _).1 (h.minimal _
      { planar := hpl.2, bridgeless := hbr.2, plain := hpn.2, precubic := hpr } ltr)
    exact ⟨k, hk, rfl⟩

/-- A minimal counterexample is planar, bridgeless, plain and connected (Gonthier's
`minimal_counter_example_is_planar_bridgeless_plain_connected`). -/
theorem MinimalCounterExample.toPlanarBridgelessPlainConnected {G : Hypermap}
    (h : G.MinimalCounterExample) : G.PlanarBridgelessPlainConnected where
  planar := h.planar
  bridgeless := h.bridgeless
  plain := h.plain
  connected := minimal_counter_example_is_connected h

/-- A cubic minimal counterexample is planar, plain, cubic and connected (Gonthier's
`minimal_counter_example_is_planar_plain_cubic_connected`; cubicity of minimal counterexamples is
proved separately). -/
theorem minimal_counter_example_is_planar_plain_cubic_connected {G : Hypermap}
    (h : G.MinimalCounterExample) (hc : G.Cubic) : G.PlanarPlainCubicConnected where
  plain := h.plain
  cubic := hc
  connected := minimal_counter_example_is_connected h
  planar := h.planar

end Hypermap

end MetaMathlibExt.FourColor
