/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`theories/proof/sew.v` in https://github.com/math-comp/fourcolor:
(c) Copyright 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Patch

/-!
# Sewing two hypermaps

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`sew.v`).

Given a "disk" hypermap `Gd` with a face-simple edge cycle `bGd` and a "remainder" hypermap `Gr`
with a duplicate-free node cycle `bGr` of the same length, we glue `Gd` and `Gr` along these
cycles: the `i`-th dart of `bGd` is identified with the `i`-th dart of `bGr.reverse`. The darts
of the sewn map are the darts of `Gd` together with the darts of `Gr` off `bGr`. The sewn map is
a patch of `Gd` and `Gr` along `bGd` and `bGr`.

## Main definitions

* `Hypermap.SewDart Gd bGr`: the darts of the sewn map (Gonthier's `sew_dart`).
* `Hypermap.sewd`, `Hypermap.sewr`: the injections of `Gd` and `Gr` into the sewn map.
* `Hypermap.sewMap`: the sewn hypermap (Gonthier's `sew_map`).

## Main statements

* `Hypermap.inj_sewd`, `Hypermap.inj_sewr`: both injections are injective.
* `Hypermap.sewr_rev_sewd`: `bGr.map sewr = (bGd.map sewd).reverse`.
* `Hypermap.sew_map_patch`: the sewn map is a patch of `Gd` and `Gr`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

/-! ### Auxiliary facts on cycles -/

private theorem getElem_idx_eq {α : Type*} (l : List α) {i j : ℕ} (hij : i = j)
    (hi : i < l.length) : l[i] = l[j]'(hij ▸ hi) := by
  subst hij
  rfl

/-- In a cycle of a function `f`, `f` maps the `i`-th entry to the next one, cyclically. -/
private theorem cyclePath_apply_getElem {α : Type*} {f : α → α} {p : List α}
    (h : CyclePath (fun a b => f a = b) p) (i : ℕ) (hi : i < p.length) :
    f p[i] = p[(i + 1) % p.length]'(Nat.mod_lt _ (by omega)) := by
  rcases p with _ | ⟨x, q⟩
  · simp at hi
  have hi' : i < q.length + 1 := by simpa using hi
  rw [h.getElem i hi', ← Function.iterate_succ_apply' f i x]
  rcases Nat.lt_or_ge (i + 1) (q.length + 1) with hlt | hge
  · have e : (i + 1) % (x :: q).length = i + 1 := Nat.mod_eq_of_lt (by simpa using hlt)
    rw [getElem_idx_eq _ e]
    exact (h.getElem (i + 1) hlt).symm
  · have e1 : i + 1 = q.length + 1 := by omega
    have e : (i + 1) % (x :: q).length = 0 := by simp [e1]
    rw [getElem_idx_eq _ e]
    have hx : f^[i + 1] x = x := by rw [e1]; exact h.iterate_length
    exact hx

/-- A cycle of a permutation is closed under preimages. -/
private theorem mem_of_apply_mem {α : Type*} [Finite α] {σ : Equiv.Perm α} {p : List α}
    (h : CyclePath (fun a b => σ a = b) p) {y : α} (hy : σ y ∈ p) : y ∈ p :=
  (sameCycle_iff_mem_of_cyclePath h hy y).1
    (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ y))

/-! ### The sewn map -/

/-- The darts of the sewn map (Gonthier's `sew_dart`): the darts of `Gd`, tagged `inl`, together
with the darts of `Gr` that are not on `bGr`, tagged `inr`. -/
abbrev SewDart (Gd : Hypermap) {Gr : Hypermap} (bGr : List Gr.Dart) : Type :=
  Gd.Dart ⊕ {xr : Gr.Dart // xr ∉ bGr}

/-- The dart of `bGd` matching a dart `xr` of `bGr` (Gonthier's `hrd`): if `xr` is the `j`-th
entry of `bGr`, it is the `j`-th entry of `bGd.reverse`, i.e. `bGd[bGd.length - 1 - j]`. -/
def sewToDisk {Gd Gr : Hypermap} {bGd : List Gd.Dart} {bGr : List Gr.Dart}
    (hsz : bGd.length = bGr.length) (xr : Gr.Dart) (h : xr ∈ bGr) : Gd.Dart :=
  bGd[bGd.length - 1 - bGr.idxOf xr]'(by have := List.length_pos_of_mem h; omega)

/-- The dart of `bGr` matching a dart `xd` of `bGd` (Gonthier's `hdr`): if `xd` is the `i`-th
entry of `bGd`, it is the `i`-th entry of `bGr.reverse`, i.e. `bGr[bGr.length - 1 - i]`. -/
def sewToRest {Gd Gr : Hypermap} {bGd : List Gd.Dart} {bGr : List Gr.Dart}
    (hsz : bGd.length = bGr.length) (xd : Gd.Dart) (h : xd ∈ bGd) : Gr.Dart :=
  bGr[bGr.length - 1 - bGd.idxOf xd]'(by have := List.length_pos_of_mem h; omega)

/-- The injection of `Gd` into the sewn map (Gonthier's `sewd`): `sewd bGr xd = inl xd`. -/
def sewd {Gd Gr : Hypermap} (bGr : List Gr.Dart) (xd : Gd.Dart) : SewDart Gd bGr :=
  Sum.inl xd

/-- The injection of `Gr` into the sewn map (Gonthier's `sewr`): a dart `xr ∈ bGr` is sent to
`inl (sewToDisk hsz xr _)`, its matching dart of `bGd`, and a dart `xr ∉ bGr` to `inr xr`. -/
def sewr {Gd Gr : Hypermap} {bGd : List Gd.Dart} {bGr : List Gr.Dart}
    (hsz : bGd.length = bGr.length) (xr : Gr.Dart) : SewDart Gd bGr :=
  if h : xr ∈ bGr then Sum.inl (sewToDisk hsz xr h) else Sum.inr ⟨xr, h⟩

/-- The edge function of the sewn map (Gonthier's `sew_edge`): on `inl xd` it is
`sewr (edge (sewToRest xd))` when `xd ∈ bGd` and `inl (edge xd)` otherwise; on `inr xr` it is
`sewr (edge xr)`. -/
def sewEdge {Gd Gr : Hypermap} {bGd : List Gd.Dart} {bGr : List Gr.Dart}
    (hsz : bGd.length = bGr.length) : SewDart Gd bGr → SewDart Gd bGr
  | Sum.inl xd =>
    if h : xd ∈ bGd then sewr hsz (Gr.edge (sewToRest hsz xd h)) else Sum.inl (Gd.edge xd)
  | Sum.inr ur => sewr hsz (Gr.edge ur.1)

/-- The face of a dart of `Gr` in the sewn map (Gonthier's `sew_face_r`): `inl (face xd)` when
`sewr (face xr) = inl xd`, and `sewr (face xr)` otherwise. -/
def sewFaceR {Gd Gr : Hypermap} {bGd : List Gd.Dart} {bGr : List Gr.Dart}
    (hsz : bGd.length = bGr.length) (xr : Gr.Dart) : SewDart Gd bGr :=
  match sewr hsz (Gr.face xr) with
  | Sum.inl xd => Sum.inl (Gd.face xd)
  | Sum.inr ur => Sum.inr ur

/-- The face function of the sewn map (Gonthier's `sew_face`): on `inl xd` it is
`sewFaceR (sewToRest xd)` when `xd ∈ bGd` and `inl (face xd)` otherwise; on `inr xr` it is
`sewFaceR xr`. -/
def sewFace {Gd Gr : Hypermap} {bGd : List Gd.Dart} {bGr : List Gr.Dart}
    (hsz : bGd.length = bGr.length) : SewDart Gd bGr → SewDart Gd bGr
  | Sum.inl xd =>
    if h : xd ∈ bGd then sewFaceR hsz (sewToRest hsz xd h) else Sum.inl (Gd.face xd)
  | Sum.inr ur => sewFaceR hsz ur.1

/-- The node function of the sewn map (Gonthier's `sew_node`): `inl xd ↦ inl (node xd)` and
`inr xr ↦ sewr (node xr)`. -/
def sewNode {Gd Gr : Hypermap} {bGd : List Gd.Dart} {bGr : List Gr.Dart}
    (hsz : bGd.length = bGr.length) : SewDart Gd bGr → SewDart Gd bGr
  | Sum.inl xd => Sum.inl (Gd.node xd)
  | Sum.inr ur => sewr hsz (Gr.node ur.1)

section Sew

variable {Gd Gr : Hypermap} {bGd : List Gd.Dart} {bGr : List Gr.Dart}

private theorem mem_of_edge_mem (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd) {y : Gd.Dart}
    (hy : Gd.edge y ∈ bGd) : y ∈ bGd :=
  mem_of_apply_mem (σ := Gd.edgePerm) hd.1 hy

private theorem mem_of_node_mem (hr : UCycle (fun x y => Gr.node x = y) bGr) {y : Gr.Dart}
    (hy : Gr.node y ∈ bGr) : y ∈ bGr :=
  mem_of_apply_mem (σ := Gr.nodePerm) hr.1 hy

private theorem sewToDisk_mem (hsz : bGd.length = bGr.length) (xr : Gr.Dart) (h : xr ∈ bGr) :
    sewToDisk hsz xr h ∈ bGd :=
  List.getElem_mem _

private theorem sewToRest_mem (hsz : bGd.length = bGr.length) (xd : Gd.Dart) (h : xd ∈ bGd) :
    sewToRest hsz xd h ∈ bGr :=
  List.getElem_mem _

private theorem sewToDisk_congr (hsz : bGd.length = bGr.length) {x y : Gr.Dart} (e : x = y)
    (hx : x ∈ bGr) (hy : y ∈ bGr) : sewToDisk hsz x hx = sewToDisk hsz y hy := by
  subst e
  rfl

private theorem sewToRest_congr (hsz : bGd.length = bGr.length) {x y : Gd.Dart} (e : x = y)
    (hx : x ∈ bGd) (hy : y ∈ bGd) : sewToRest hsz x hx = sewToRest hsz y hy := by
  subst e
  rfl

private theorem sewToDisk_getElem (hr : UCycle (fun x y => Gr.node x = y) bGr)
    (hsz : bGd.length = bGr.length) {j : ℕ} {hj : j < bGr.length} {h : bGr[j] ∈ bGr} :
    sewToDisk hsz bGr[j] h = bGd[bGd.length - 1 - j]'(by omega) := by
  unfold sewToDisk
  exact getElem_idx_eq _ (by rw [hr.2.idxOf_getElem]) _

private theorem sewToRest_getElem (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hsz : bGd.length = bGr.length) {i : ℕ} {hi : i < bGd.length} {h : bGd[i] ∈ bGd} :
    sewToRest hsz bGd[i] h = bGr[bGr.length - 1 - i]'(by omega) := by
  unfold sewToRest
  exact getElem_idx_eq _ (by rw [hd.2.nodup.idxOf_getElem]) _

private theorem sewToDisk_sewToRest (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hr : UCycle (fun x y => Gr.node x = y) bGr) (hsz : bGd.length = bGr.length)
    {xd : Gd.Dart} {h : xd ∈ bGd} {h' : sewToRest hsz xd h ∈ bGr} :
    sewToDisk hsz (sewToRest hsz xd h) h' = xd := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  rw [sewToDisk_congr hsz (sewToRest_getElem hd hsz) h' (List.getElem_mem _),
    sewToDisk_getElem hr hsz]
  exact getElem_idx_eq _ (by omega) _

private theorem sewToRest_sewToDisk (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hr : UCycle (fun x y => Gr.node x = y) bGr) (hsz : bGd.length = bGr.length)
    {xr : Gr.Dart} {h : xr ∈ bGr} {h' : sewToDisk hsz xr h ∈ bGd} :
    sewToRest hsz (sewToDisk hsz xr h) h' = xr := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  rw [sewToRest_congr hsz (sewToDisk_getElem hr hsz) h' (List.getElem_mem _),
    sewToRest_getElem hd hsz]
  exact getElem_idx_eq _ (by omega) _

/-- Gonthier's `edge_hrd`, in the form `edge (hrd (node zr)) = hrd zr` for `zr ∈ bGr`. -/
private theorem edge_sewToDisk_node (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hr : UCycle (fun x y => Gr.node x = y) bGr) (hsz : bGd.length = bGr.length)
    {zr : Gr.Dart} {h1 : Gr.node zr ∈ bGr} (h2 : zr ∈ bGr) :
    Gd.edge (sewToDisk hsz (Gr.node zr) h1) = sewToDisk hsz zr h2 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
  have hn : Gr.node bGr[j] = bGr[(j + 1) % bGr.length]'(Nat.mod_lt _ (by omega)) :=
    cyclePath_apply_getElem hr.1 j hj
  rw [sewToDisk_congr hsz hn h1 (List.getElem_mem _), sewToDisk_getElem hr hsz,
    sewToDisk_getElem hr hsz, cyclePath_apply_getElem hd.1]
  have key : (bGd.length - 1 - (j + 1) % bGr.length + 1) % bGd.length =
      bGd.length - 1 - j := by
    rw [hsz]
    rcases Nat.lt_or_ge (j + 1) bGr.length with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
      omega
    · have e : j + 1 = bGr.length := by omega
      rw [e, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]
      omega
  exact getElem_idx_eq _ key _

private theorem sewr_of_mem (hsz : bGd.length = bGr.length) {xr : Gr.Dart} (h : xr ∈ bGr) :
    sewr hsz xr = Sum.inl (sewToDisk hsz xr h) := by
  simp only [sewr, h, dite_true]

private theorem sewr_of_not_mem (hsz : bGd.length = bGr.length) {xr : Gr.Dart}
    (h : xr ∉ bGr) : sewr hsz xr = Sum.inr ⟨xr, h⟩ := by
  simp only [sewr, h, dite_false]

private theorem sewFace_sewr (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hr : UCycle (fun x y => Gr.node x = y) bGr) (hsz : bGd.length = bGr.length)
    (y : Gr.Dart) : sewFace hsz (sewr hsz y) = sewFaceR hsz y := by
  by_cases h : y ∈ bGr
  · rw [sewr_of_mem hsz h]
    simp only [sewFace, sewToDisk_mem hsz y h, dite_true]
    rw [sewToRest_sewToDisk hd hr hsz]
  · rw [sewr_of_not_mem hsz h]
    rfl

/-- The sewn functions satisfy `sewNode (sewFace (sewEdge w)) = w` (Gonthier's
`sew_map_subproof`). -/
theorem sewNode_sewFace_sewEdge (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hr : UCycle (fun x y => Gr.node x = y) bGr) (hsz : bGd.length = bGr.length)
    (w : SewDart Gd bGr) : sewNode hsz (sewFace hsz (sewEdge hsz w)) = w := by
  rcases w with xd | ⟨xr, hxr⟩
  · by_cases hx : xd ∈ bGd
    · simp only [sewEdge, hx, dite_true, sewFace_sewr hd hr hsz]
      have hxr : sewToRest hsz xd hx ∈ bGr := sewToRest_mem hsz xd hx
      have hz : Gr.face (Gr.edge (sewToRest hsz xd hx)) ∈ bGr :=
        mem_of_node_mem hr (by rwa [Gr.node_face_edge])
      simp only [sewFaceR, sewr_of_mem hsz hz, sewNode, Sum.inl.injEq]
      rw [← edge_sewToDisk_node hd hr hsz hz (h1 := by rwa [Gr.node_face_edge]),
        sewToDisk_congr hsz (Gr.node_face_edge _) _ hxr, sewToDisk_sewToRest hd hr hsz,
        Gd.node_face_edge]
    · have hex : Gd.edge xd ∉ bGd := fun h => hx (mem_of_edge_mem hd h)
      simp only [sewEdge, hx, dite_false, sewFace, hex, sewNode, Gd.node_face_edge]
  · have hz : Gr.face (Gr.edge xr) ∉ bGr := fun h => hxr (by
      have := hr.1.apply_mem h
      rwa [Gr.node_face_edge] at this)
    simp only [sewEdge, sewFace_sewr hd hr hsz, sewFaceR, sewr_of_not_mem hsz hz, sewNode,
      Gr.node_face_edge, sewr_of_not_mem hsz hxr]

/-- The hypermap obtained by sewing `Gd` and `Gr` along `bGd` and `bGr` (Gonthier's `sew_map`),
for a face-simple edge cycle `bGd` of `Gd` and a duplicate-free node cycle `bGr` of `Gr` of the
same length: its darts are `SewDart Gd bGr` and its edge, node and face functions are `sewEdge`,
`sewNode` and `sewFace`. -/
abbrev sewMap (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hr : UCycle (fun x y => Gr.node x = y) bGr) (hsz : bGd.length = bGr.length) : Hypermap where
  Dart := SewDart Gd bGr
  edge := sewEdge hsz
  node := sewNode hsz
  face := sewFace hsz
  node_face_edge := sewNode_sewFace_sewEdge hd hr hsz

/-- `sewd` is injective (Gonthier's `inj_sewd`). -/
theorem inj_sewd : Function.Injective (sewd (Gd := Gd) bGr) :=
  Sum.inl_injective

/-- `sewr` is injective (Gonthier's `inj_sewr`). -/
theorem inj_sewr (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hr : UCycle (fun x y => Gr.node x = y) bGr) (hsz : bGd.length = bGr.length) :
    Function.Injective (sewr hsz) := by
  intro x y hxy
  by_cases hx : x ∈ bGr <;> by_cases hy : y ∈ bGr
  · rw [sewr_of_mem hsz hx, sewr_of_mem hsz hy, Sum.inl.injEq] at hxy
    calc x = sewToRest hsz (sewToDisk hsz x hx) (sewToDisk_mem hsz x hx) :=
          (sewToRest_sewToDisk hd hr hsz).symm
      _ = sewToRest hsz (sewToDisk hsz y hy) (sewToDisk_mem hsz y hy) :=
          sewToRest_congr hsz hxy _ _
      _ = y := sewToRest_sewToDisk hd hr hsz
  · rw [sewr_of_mem hsz hx, sewr_of_not_mem hsz hy] at hxy
    simp at hxy
  · rw [sewr_of_not_mem hsz hx, sewr_of_mem hsz hy] at hxy
    simp at hxy
  · rw [sewr_of_not_mem hsz hx, sewr_of_not_mem hsz hy] at hxy
    simpa using hxy

/-- The image of `bGr` under `sewr` is the reverse of the image of `bGd` under `sewd`
(Gonthier's `sewr_rev_sewd`). -/
theorem sewr_rev_sewd (hr : UCycle (fun x y => Gr.node x = y) bGr)
    (hsz : bGd.length = bGr.length) : bGr.map (sewr hsz) = (bGd.map (sewd bGr)).reverse := by
  refine List.ext_getElem (by simp [hsz]) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_reverse, List.length_map]
  rw [sewr_of_mem hsz (List.getElem_mem (by simpa using h1)), sewToDisk_getElem hr hsz]
  rfl

/-- The sewn map is a patch of `Gd` and `Gr` along `bGd` and `bGr` (Gonthier's
`sew_map_patch`). -/
theorem sew_map_patch (hd : Gd.SCycle (fun x y => Gd.edge x = y) bGd)
    (hr : UCycle (fun x y => Gr.node x = y) bGr) (hsz : bGd.length = bGr.length) :
    Patch (G := sewMap hd hr hsz) (sewd bGr) (sewr hsz) bGd bGr where
  injective_d := inj_sewd
  injective_r := inj_sewr hd hr hsz
  cycle_d := hd
  cycle_r := hr
  map_ring_r := sewr_rev_sewd hr hsz
  range_r := by
    rintro (xd | ⟨xr, hxr⟩)
    · have hrange : (Sum.inl xd : SewDart Gd bGr) ∈ Set.range (sewd (Gd := Gd) bGr) :=
        ⟨xd, rfl⟩
      simp only [hrange, not_true_eq_false, false_or, List.mem_map]
      constructor
      · rintro ⟨y, hy⟩
        by_cases h : y ∈ bGr
        · rw [sewr_of_mem hsz h] at hy
          exact ⟨_, sewToDisk_mem hsz y h, hy⟩
        · rw [sewr_of_not_mem hsz h] at hy
          simp at hy
      · rintro ⟨x, hx, hxe⟩
        refine ⟨sewToRest hsz x hx, ?_⟩
        rw [sewr_of_mem hsz (sewToRest_mem hsz x hx), sewToDisk_sewToRest hd hr hsz]
        exact hxe
    · refine iff_of_true ⟨xr, sewr_of_not_mem hsz hxr⟩ (Or.inl ?_)
      rintro ⟨y, hy⟩
      simp [sewd] at hy
  edge_d x hx := by
    change Sum.inl (Gd.edge x) = sewEdge hsz (Sum.inl x)
    simp only [sewEdge, hx, dite_false]
  node_d _ := rfl
  edge_r x := by
    change sewr hsz (Gr.edge x) = sewEdge hsz (sewr hsz x)
    by_cases h : x ∈ bGr
    · rw [sewr_of_mem hsz h]
      simp only [sewEdge, sewToDisk_mem hsz x h, dite_true]
      rw [sewToRest_sewToDisk hd hr hsz]
    · rw [sewr_of_not_mem hsz h]
      rfl
  node_r x hx := by
    change sewr hsz (Gr.node x) = sewNode hsz (sewr hsz x)
    rw [sewr_of_not_mem hsz hx]
    rfl

end Sew

end Hypermap

end MetaMathlibExt.FourColor
