/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/coloring.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.MinimalCounterexample

/-!
# Basic properties of colourings

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`coloring.v`): the properties of the colourings and configurations defined in
`MathlibExt.Combinatorics.FourColor.MinimalCounterexample`.

## Main statements

* `Hypermap.Coloring.comp`: recolouring a colouring by an injective map gives a colouring.
* `Hypermap.bridgeless_of_fourColorable`: four-colourable hypermaps are bridgeless.
* `Hypermap.coloring_dual_iff`, `Hypermap.fourColorable_dual_iff`: map colourings of the dual
  are graph colourings.
* `Hypermap.sparse_cons`, `Hypermap.sparse_append_comm`: sparse lists.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

/-- An invariant of a permutation is constant on its cycles. -/
theorem _root_.Equiv.Perm.SameCycle.eq_of_invariant {α β : Type*}
    {σ : Equiv.Perm α} (φ : α → β) (hφ : ∀ a, φ (σ a) = φ a) {a b : α}
    (h : σ.SameCycle a b) : φ a = φ b := by
  have hinv : ∀ a, φ (σ⁻¹ a) = φ a := fun a => by
    have := hφ (σ.symm a)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => rfl
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hφ]
    exact ih
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv]
    exact ih

theorem sameCycle_of_pow_eq {α : Type*} {σ : Equiv.Perm α} {a b : α} (n : ℕ)
    (h : (σ ^ n) a = b) : σ.SameCycle a b :=
  ⟨n, by simpa using h⟩

variable {G : Hypermap}

theorem Coloring.comp {k : G.Dart → Color} (hk : Coloring k) {h : Color → Color}
    (hh : Function.Injective h) : Coloring (h ∘ k) :=
  ⟨fun x e => hk.1 x (hh e), fun x => congrArg h (hk.2 x)⟩

theorem Coloring.face_iterate {k : G.Dart → Color} (hk : Coloring k) (x : G.Dart) (n : ℕ) :
    k (G.face^[n] x) = k x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hk.2, ih]

theorem Coloring.eq_of_cface {k : G.Dart → Color} (hk : Coloring k) {x y : G.Dart}
    (h : G.cface x y) : k x = k y :=
  Equiv.Perm.SameCycle.eq_of_invariant (σ := G.facePerm) k (fun a => hk.2 a) h

/-- A four-colourable hypermap is bridgeless (Gonthier's `colorable_bridgeless`). -/
theorem bridgeless_of_fourColorable (h : G.FourColorable) : G.Bridgeless := by
  obtain ⟨k, hk⟩ := (fourColorable_iff_exists_coloring G).1 h
  exact fun x hx => hk.1 x (hk.eq_of_cface hx).symm

variable (G) in
/-- Map colourings of the dual are the graph colourings (Gonthier's `coloring_dual`). -/
theorem coloring_dual_iff (k : G.Dart → Color) :
    Coloring (G := G.dual) k ↔ GraphColoring k := by
  constructor
  · rintro ⟨hE, hF⟩
    refine ⟨fun x e => hE (G.edge x) ?_, fun y => ?_⟩
    · rw [dual_edge, node_face_edge, e]
    · have := hF (G.node y)
      rw [dual_face, face_edge_node] at this
      exact this.symm
  · rintro ⟨hE, hN⟩
    refine ⟨fun x e => ?_, fun x => ?_⟩
    · have := hE (G.node (G.face x))
      rw [edge_node_face] at this
      exact this (by rw [dual_edge] at e; exact e.symm)
    · rw [dual_face, ← hN (G.face (G.edge x)), node_face_edge]

variable (G) in
/-- The dual is four-colourable exactly when `G` has a graph colouring (Gonthier's
`four_colorable_dual`). -/
theorem fourColorable_dual_iff : G.dual.FourColorable ↔ G.GraphFourColorable := by
  rw [fourColorable_iff_exists_coloring]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, (coloring_dual_iff G k).1 hk⟩,
    fun ⟨k, hk⟩ => ⟨k, (coloring_dual_iff G k).2 hk⟩⟩

/-! ### Mirror images -/

/-- A map colouring of the mirror image is a map colouring (Gonthier's `coloring_mirror`). -/
theorem coloring_of_coloring_mirror {k : G.Dart → Color} (hk : Coloring (G := G.mirror) k) :
    Coloring k := by
  have hF : ∀ x, k (G.face x) = k x := fun x => by
    have := hk.2 (G.face x)
    change k (G.facePerm.symm (G.facePerm x)) = _ at this
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  refine ⟨fun x e => hk.1 (G.face (G.edge x)) ?_, hF⟩
  change k (G.face (G.node (G.face (G.edge x)))) = k (G.face (G.edge x))
  rw [node_face_edge, hF, hF, e]

theorem fourColorable_of_fourColorable_mirror (h : G.mirror.FourColorable) :
    G.FourColorable := by
  obtain ⟨k, hk⟩ := (fourColorable_iff_exists_coloring _).1 h
  exact (fourColorable_iff_exists_coloring G).2 ⟨k, coloring_of_coloring_mirror hk⟩

/-- The mirror image of a minimal counterexample is a minimal counterexample (Gonthier's
`minimal_counter_example_mirror`). -/
theorem MinimalCounterExample.mirror (h : G.MinimalCounterExample) :
    G.mirror.MinimalCounterExample where
  planar := G.planar_mirror.2 h.planar
  bridgeless := G.bridgeless_mirror.2 h.bridgeless
  plain := G.plain_mirror.2 h.plain
  precubic := G.precubic_mirror.2 h.precubic
  noncolorable := fun hc => h.noncolorable (fourColorable_of_fourColorable_mirror hc)
  minimal := fun G' hG' hlt => h.minimal G' hG' hlt

/-! ### Sparse lists -/

theorem sparse_nil : Sparse (G := G) [] := List.Pairwise.nil

theorem sparse_cons (x : G.Dart) (p : List G.Dart) :
    Sparse (x :: p) ↔ (∀ y ∈ p, ¬ G.cnode x y) ∧ Sparse p :=
  List.pairwise_cons

theorem sparse_append_comm (p₁ p₂ : List G.Dart) : Sparse (p₁ ++ p₂) ↔ Sparse (p₂ ++ p₁) := by
  have hs : ∀ {x y : G.Dart}, ¬ G.cnode x y → ¬ G.cnode y x := fun h h' =>
    h (Equiv.Perm.SameCycle.symm h')
  exact ⟨fun h => (List.pairwise_append_comm hs).1 h, fun h => (List.pairwise_append_comm hs).1 h⟩

theorem sparse_rotate (p : List G.Dart) (n : ℕ) : Sparse (p.rotate n) ↔ Sparse p := by
  have hs : ∀ {x y : G.Dart}, ¬ G.cnode x y → ¬ G.cnode y x := fun h h' =>
    h (Equiv.Perm.SameCycle.symm h')
  exact (List.rotate_perm p n).pairwise_iff hs

/-! ### Edge-central darts -/

/-- For plain maps, `edgeCentral h` is closed under `edge` (Gonthier's `edge_central_edge`). -/
theorem edgeCentral_edge {G' : Hypermap} (h : G.Dart → G'.Dart) (hG : G.Plain)
    (hG' : G'.Plain) (x : G.Dart) : G.edge x ∈ edgeCentral h ↔ x ∈ edgeCentral h := by
  simp only [edgeCentral, Set.mem_ofPred_eq, (hG x).1]
  constructor
  · intro e
    rw [e, (hG' _).1]
  · intro e
    rw [e, (hG' _).1]

end Hypermap

end MetaMathlibExt.FourColor
