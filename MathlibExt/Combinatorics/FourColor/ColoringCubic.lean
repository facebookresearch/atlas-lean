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

public import MathlibExt.Combinatorics.FourColor.Patch
public import MathlibExt.Combinatorics.FourColor.Walkup

/-!
# Minimal counterexamples are cubic

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`coloring.v`, lemma `minimal_counter_example_is_cubic`).

In a minimal counterexample `G` every node has exactly three darts. A node of one dart would be a
bridge. A node `{x, node x}` of two darts can be erased by two Walkup transforms: the resulting
hypermap is again planar, bridgeless, plain and precubic, with two darts fewer, so it has a
four-colouring, which extends to `G`.

## Main statements

* `Hypermap.MinimalCounterExample.cubic`: a minimal counterexample is cubic.
* `Hypermap.MinimalCounterExample.toPlanarPlainCubicConnected`: with connectivity
  (`MinimalCounterExample.connected`), a minimal counterexample is planar, plain, cubic and
  connected.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

variable {G : Hypermap}

theorem node_ne_of_bridgeless (hb : G.Bridgeless) (x : G.Dart) : G.node x ≠ x := by
  intro h
  have e : G.face (G.edge x) = x := by
    have := G.face_edge_node x
    rwa [h] at this
  have hc : G.cface (G.edge x) x := by
    have := G.cface_face (G.edge x)
    rwa [e] at this
  exact hb x (cface_symm hc)

theorem mem_periodicPts_node (x : G.Dart) : x ∈ Function.periodicPts G.node :=
  ⟨orderOf G.nodePerm, orderOf_pos _, by
    change G.node^[_] x = x
    rw [← nodePerm_pow_apply, pow_orderOf_eq_one]; rfl⟩

section TwoNode

/-! ### Erasing a node of two darts -/

variable (G) (x : G.Dart) (h1 : G.node x ≠ x)

theorem walkup₂_val_ne (w : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart) :
    w.1.1 ≠ x ∧ w.1.1 ≠ G.node x :=
  ⟨w.1.2, fun e => w.2 (Subtype.ext e)⟩

theorem walkup₂_val_injective :
    Function.Injective fun w : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart => w.1.1 :=
  fun _ _ e =>
  Subtype.ext (Subtype.ext e)

theorem walkup₂_node_val (h2 : G.node (G.node x) = x)
    (w : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart) :
    (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).node w).1.1 = G.node w.1.1 := by
  obtain ⟨hx, hnx⟩ := walkup₂_val_ne G x h1 w
  have a : G.node w.1.1 ≠ x := fun e => hnx (by apply G.node_injective; rw [e, h2])
  have b : G.node w.1.1 ≠ G.node x := fun e => hx (G.node_injective e)
  have c2 : ((G.WalkupE x).node w.1 : G.Dart) = G.node w.1.1 := by
    rw [WalkupE_node_val]; simp only [a, ↓reduceIte]
  have c1 : (G.WalkupE x).node w.1 ≠ ⟨G.node x, h1⟩ := fun e => b (by rw [← c2, e])
  change (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).node w : G.WalkupE x |>.Dart).1 = _
  rw [WalkupE_node_val]
  simp only [show ¬ (skipPerm G.nodePerm x) w.1 = ⟨G.node x, h1⟩ from c1, ↓reduceIte]
  exact c2

theorem walkup₂_face_val (w : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart) :
    (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).face w).1.1 =
      if (if G.face w.1.1 = x then G.face x else G.face w.1.1) = G.node x then
        (if G.face (G.node x) = x then G.face x else G.face (G.node x))
      else (if G.face w.1.1 = x then G.face x else G.face w.1.1) := by
  have c2 : ∀ v : (G.WalkupE x).Dart, ((G.WalkupE x).face v : G.Dart) =
      if G.face v.1 = x then G.face x else G.face v.1 := fun v => WalkupE_face_val G x v
  change (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).face w : G.WalkupE x |>.Dart).1 = _
  rw [WalkupE_face_val]
  by_cases c : (G.WalkupE x).face w.1 = ⟨G.node x, h1⟩
  · have c' := congrArg Subtype.val c
    rw [c2] at c'
    simp only [show (skipPerm G.facePerm x) w.1 = ⟨G.node x, h1⟩ from c, ↓reduceIte, c']
    exact c2 _
  · have c' : ((G.WalkupE x).face w.1 : G.Dart) ≠ G.node x := fun e => c (Subtype.ext e)
    rw [c2] at c'
    simp only [show ¬ (skipPerm G.facePerm x) w.1 = ⟨G.node x, h1⟩ from c, ↓reduceIte, c']
    exact c2 _

variable {G x h1}

theorem face_eq_iff_eq_edge_node (hp : G.Plain) (y : G.Dart) :
    G.face y = x ↔ y = G.edge (G.node x) := by
  constructor
  · intro e
    have := hp.node_face y
    rw [e] at this
    rw [this, hp.edge_edge]
  · rintro rfl
    apply G.node_injective
    rw [hp.node_face, hp.edge_edge]

theorem face_eq_node_iff (hp : G.Plain) (h2 : G.node (G.node x) = x) (y : G.Dart) :
    G.face y = G.node x ↔ y = G.edge x := by
  constructor
  · intro e
    have := hp.node_face y
    rw [e, h2] at this
    rw [this, hp.edge_edge]
  · rintro rfl
    apply G.node_injective
    rw [hp.node_face, hp.edge_edge, h2]

/-- The value-level face map of the Walkup transform erasing a node `{x, node x}` of a plain
map. -/
theorem walkup₂_face_val' (hp : G.Plain) (h2 : G.node (G.node x) = x)
    (w : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart) :
    (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).face w).1.1 =
      if w.1.1 = G.edge (G.node x) then G.face x
      else if w.1.1 = G.edge x then G.face (G.node x) else G.face w.1.1 := by
  obtain ⟨hx, hnx⟩ := walkup₂_val_ne G x h1 w
  have F1 := face_eq_iff_eq_edge_node (x := x) hp
  have F2 := face_eq_node_iff hp h2
  have F3 : G.face x ≠ G.node x := fun e => (hp x).2 ((F2 x).1 e).symm
  have F4 : G.face (G.node x) ≠ x := fun e => (hp (G.node x)).2 ((F1 _).1 e).symm
  have exnx : G.edge x ≠ G.edge (G.node x) := fun h => h1 (G.edge_injective h).symm
  rw [walkup₂_face_val]
  by_cases a : w.1.1 = G.edge (G.node x)
  · simp only [a, (F1 _).2 rfl, ↓reduceIte, F3]
  · have a' : G.face w.1.1 ≠ x := fun e => a ((F1 _).1 e)
    by_cases b : w.1.1 = G.edge x
    · simp only [b, ↓reduceIte, (F2 _).2 rfl, F4, h1, exnx]
    · have b' : G.face w.1.1 ≠ G.node x := fun e => b ((F2 _).1 e)
      simp only [a, a', b, b', ↓reduceIte]

/-- The dart of the Walkup transform with value `z`. -/
def walkup₂Mk (z : G.Dart) (hz : z ≠ x ∧ z ≠ G.node x) :
    ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart :=
  ⟨⟨z, hz.1⟩, fun e => hz.2 (congrArg Subtype.val e)⟩

theorem walkup₂_edge_val (hp : G.Plain) (h2 : G.node (G.node x) = x)
    (w : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart) :
    (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).edge w).1.1 =
      if w.1.1 = G.edge x then G.edge (G.node x)
      else if w.1.1 = G.edge (G.node x) then G.edge x else G.edge w.1.1 := by
  obtain ⟨hx, hnx⟩ := walkup₂_val_ne G x h1 w
  have ee : ∀ {a b : G.Dart}, G.edge a = b ↔ a = G.edge b := fun {a b} =>
    ⟨fun h => by rw [← h, hp.edge_edge], fun h => by rw [h, hp.edge_edge]⟩
  have exnx : G.edge x ≠ G.edge (G.node x) := fun h => h1 (G.edge_injective h).symm
  have main : ∀ (z : G.Dart) (hz : z ≠ x ∧ z ≠ G.node x),
      G.node (if z = G.edge (G.node x) then G.face x
        else if z = G.edge x then G.face (G.node x) else G.face z) = w.1.1 →
      (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).edge w).1.1 = z := by
    intro z hz hk
    have hw : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).node
        (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).face (walkup₂Mk z hz)) = w := by
      apply walkup₂_val_injective G x h1
      dsimp only
      rw [walkup₂_node_val G x h1 h2, walkup₂_face_val' hp h2]
      exact hk
    rw [← hw, edge_node_face]
    rfl
  by_cases a : w.1.1 = G.edge x
  · simp only [a, ↓reduceIte]
    refine main _ ⟨fun h => hnx ?_, (hp _).2⟩ ?_
    · rw [a, ← ee.1 h]
    · simp only [↓reduceIte]
      rw [hp.node_face, a]
  · by_cases b : w.1.1 = G.edge (G.node x)
    · simp only [b, Ne.symm exnx, ↓reduceIte]
      refine main _ ⟨(hp x).2, fun h => hx ?_⟩ ?_
      · rw [b, ← h, hp.edge_edge]
      · simp only [exnx, ↓reduceIte]
        rw [hp.node_face, b]
    · simp only [a, b, ↓reduceIte]
      refine main _ ⟨fun h => a (ee.1 h), fun h => b (ee.1 h)⟩ ?_
      have c1 : G.edge w.1.1 ≠ G.edge (G.node x) := fun h => hnx (G.edge_injective h)
      have c2 : G.edge w.1.1 ≠ G.edge x := fun h => hx (G.edge_injective h)
      simp only [c1, c2, ↓reduceIte]
      rw [hp.node_face, hp.edge_edge]

theorem walkup₂_plain (hp : G.Plain) (h2 : G.node (G.node x) = x) :
    ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Plain := by
  intro w
  obtain ⟨hx, hnx⟩ := walkup₂_val_ne G x h1 w
  have exnx : G.edge x ≠ G.edge (G.node x) := fun h => h1 (G.edge_injective h).symm
  have c1 : G.edge w.1.1 ≠ G.edge (G.node x) := fun h => hnx (G.edge_injective h)
  have c2 : G.edge w.1.1 ≠ G.edge x := fun h => hx (G.edge_injective h)
  constructor
  · apply walkup₂_val_injective G x h1
    dsimp only
    rw [walkup₂_edge_val hp h2, walkup₂_edge_val hp h2]
    by_cases a : w.1.1 = G.edge x
    · simp only [a, Ne.symm exnx, ↓reduceIte]
    · by_cases b : w.1.1 = G.edge (G.node x)
      · simp only [b, Ne.symm exnx, ↓reduceIte]
      · simp only [a, b, c1, c2, ↓reduceIte, hp.edge_edge]
  · intro h
    have e := walkup₂_edge_val hp h2 w
    rw [h] at e
    by_cases a : w.1.1 = G.edge x
    · simp only [a, ↓reduceIte] at e
      exact exnx e
    · by_cases b : w.1.1 = G.edge (G.node x)
      · simp only [b, Ne.symm exnx, ↓reduceIte] at e
      · simp only [a, b, ↓reduceIte] at e
        exact (hp _).2 e.symm

theorem walkup₂_cface_iff (u v : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart) :
    ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).cface u v ↔ G.cface u.1.1 v.1.1 := by
  rw [WalkupE_cface, WalkupE_cface]

theorem walkup₂_bridgeless (hp : G.Plain) (h2 : G.node (G.node x) = x) (hb : G.Bridgeless) :
    ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Bridgeless := by
  intro w h
  rw [walkup₂_cface_iff, walkup₂_edge_val hp h2] at h
  have exnx : G.edge x ≠ G.edge (G.node x) := fun h => h1 (G.edge_injective h).symm
  have fenx : G.cface (G.edge (G.node x)) x := by
    have := G.cface_face (G.edge (G.node x))
    rwa [(face_eq_iff_eq_edge_node (x := x) hp _).2 rfl] at this
  have fex : G.cface (G.edge x) (G.node x) := by
    have := G.cface_face (G.edge x)
    rwa [(face_eq_node_iff hp h2 _).2 rfl] at this
  by_cases a : w.1.1 = G.edge x
  · simp only [a, ↓reduceIte] at h
    exact hb x (cface_symm (cface_trans h fenx))
  · by_cases b : w.1.1 = G.edge (G.node x)
    · simp only [b, Ne.symm exnx, ↓reduceIte] at h
      exact hb (G.node x) (cface_trans (cface_symm fex) (cface_symm h))
    · simp only [a, b, ↓reduceIte] at h
      exact hb _ h

theorem walkup₂_node_iterate_val (h2 : G.node (G.node x) = x)
    (w : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart) (n : ℕ) :
    ((((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).node^[n] w).1.1) = G.node^[n] w.1.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', walkup₂_node_val G x h1 h2,
      ih]

theorem walkup₂_precubic (h2 : G.node (G.node x) = x) (hc : G.Precubic) :
    ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Precubic := by
  intro w
  have hp0 := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_node (G := G) w.1.1)
  have hper : Function.IsPeriodicPt ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).node
      (Function.minimalPeriod G.node w.1.1) w := by
    apply walkup₂_val_injective G x h1
    dsimp only
    rw [walkup₂_node_iterate_val h2, Function.iterate_minimalPeriod]
  exact (hper.minimalPeriod_le hp0).trans (hc _)

theorem card_walkup₂ :
    Fintype.card ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart + 2 = Fintype.card G.Dart := by
  rw [G.card_S_Walkup x, (G.WalkupE x).card_S_Walkup ⟨G.node x, h1⟩]

/-- In a plain map, if `node x ≠ x` and `node (node x) = x`, a colouring of the double Walkup
transform erasing the node `{x, node x}` extends to `G`. -/
theorem fourColorable_of_walkup₂ (hp : G.Plain) (h2 : G.node (G.node x) = x)
    (h : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).FourColorable) : G.FourColorable := by
  obtain ⟨k₂, hk⟩ := (fourColorable_iff_exists_coloring _).1 h
  rw [fourColorable_iff_exists_coloring]
  classical
  let lift : G.Dart → Color := fun z =>
    if hz : z ≠ x ∧ z ≠ G.node x then k₂ (walkup₂Mk (h1 := h1) z hz) else Color.c0
  have lift_val : ∀ w : ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).Dart, lift w.1.1 = k₂ w :=
    fun w => by
      simp only [lift, ne_eq, (walkup₂_val_ne G x h1 w).1, (walkup₂_val_ne G x h1 w).2,
        not_false_eq_true, and_self, ↓reduceDIte]
      rfl
  have lift_fH : ∀ y (hy : y ≠ x ∧ y ≠ G.node x),
      lift (if y = G.edge (G.node x) then G.face x
        else if y = G.edge x then G.face (G.node x) else G.face y) = lift y :=
    fun y hy => by
      have := walkup₂_face_val' hp h2 (walkup₂Mk (h1 := h1) y hy)
      have e := lift_val (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).face (walkup₂Mk y hy))
      rw [this, hk.2, ← lift_val] at e
      exact e
  have lift_eH : ∀ y (hy : y ≠ x ∧ y ≠ G.node x),
      lift (if y = G.edge x then G.edge (G.node x)
        else if y = G.edge (G.node x) then G.edge x else G.edge y) ≠ lift y :=
    fun y hy => by
      have := walkup₂_edge_val hp h2 (walkup₂Mk (h1 := h1) y hy)
      have e := lift_val (((G.WalkupE x).WalkupE ⟨G.node x, h1⟩).edge (walkup₂Mk y hy))
      rw [this] at e
      have e' := lift_val (walkup₂Mk y hy)
      change lift (if y = G.edge x then G.edge (G.node x)
        else if y = G.edge (G.node x) then G.edge x else G.edge y) = _ at e
      change lift y = _ at e'
      rw [e, e']
      exact hk.1 _
  let k : G.Dart → Color := fun y =>
    if y = x then (if (G.edge x) = (G.node x) then Color.c0 else lift (G.face x))
    else if y = (G.node x) then
      (if (G.edge x) = (G.node x) then Color.c1 else lift (G.face (G.node x)))
    else lift y
  have ee : ∀ {a b : G.Dart}, G.edge a = b ↔ a = G.edge b := fun {a b} =>
    ⟨fun h => by rw [← h, hp.edge_edge], fun h => by rw [h, hp.edge_edge]⟩
  have F1 := face_eq_iff_eq_edge_node (x := x) hp
  have F2 := face_eq_node_iff hp h2
  have exnx' : (G.edge x) ≠ (G.edge (G.node x)) := fun h => h1 (G.edge_injective h).symm
  have nxx : (G.node x) ≠ x := h1
  refine ⟨k, fun y => ?_, fun y => ?_⟩
  · -- edges
    by_cases L : (G.edge x) = (G.node x)
    · have enxx : (G.edge (G.node x)) = x := by rw [← L]; exact hp.edge_edge x
      by_cases yx : y = x
      · subst yx; simp [k, L, nxx]
      by_cases ynx : y = (G.node x)
      · subst ynx; simp [k, enxx, L, nxx]
      have e1 : G.edge y ≠ x := fun h => ynx (by rw [← L, ← ee.1 h])
      have e2 : G.edge y ≠ (G.node x) := fun h => yx (by rw [← enxx, ← ee.1 h])
      have := lift_eH y ⟨yx, ynx⟩
      simp only [show y ≠ (G.edge x) from fun h => ynx (h.trans L),
        show y ≠ (G.edge (G.node x)) from fun h => yx (h.trans enxx),
        ↓reduceIte] at this
      simpa [k, yx, ynx, e1, e2] using this
    · have enxx : (G.edge (G.node x)) ≠ x := fun h => L (by
        have := congrArg G.edge h; rwa [hp.edge_edge, eq_comm] at this)
      have enxnx : (G.edge (G.node x)) ≠ (G.node x) := (hp (G.node x)).2
      have exx : (G.edge x) ≠ x := (hp x).2
      have hfx : lift (G.face x) = lift (G.edge (G.node x)) := by
        have := lift_fH (G.edge (G.node x)) ⟨enxx, enxnx⟩; simpa using this
      have hfnx : lift (G.face (G.node x)) = lift (G.edge x) := by
        have := lift_fH (G.edge x) ⟨exx, L⟩; simpa [exnx'] using this
      have hex : lift (G.edge (G.node x)) ≠ lift (G.edge x) := by
        have := lift_eH (G.edge x) ⟨exx, L⟩; simpa using this
      have henx : lift (G.edge x) ≠ lift (G.edge (G.node x)) := by
        have := lift_eH (G.edge (G.node x)) ⟨enxx, enxnx⟩; simpa [Ne.symm exnx'] using this
      by_cases yx : y = x
      · subst yx; simp only [k, exx, L, ↓reduceIte, hfx]
        simpa [L] using fun h => hex h.symm
      by_cases ynx : y = (G.node x)
      · subst ynx; simp only [k, enxx, enxnx, L, ↓reduceIte, hfnx, nxx]
        simpa [L] using fun h => henx h.symm
      by_cases yex : y = (G.edge x)
      · subst yex; simp only [k, hp.edge_edge, ↓reduceIte, hfx, exx, L]
        simpa [L] using hex
      by_cases yenx : y = (G.edge (G.node x))
      · subst yenx; simp only [k, hp.edge_edge, ↓reduceIte, hfnx, enxx, enxnx, nxx]
        simpa [L] using henx
      have e1 : G.edge y ≠ x := fun h => yex (ee.1 h)
      have e2 : G.edge y ≠ (G.node x) := fun h => yenx (ee.1 h)
      have := lift_eH y ⟨yx, ynx⟩
      simp only [yex, yenx, ↓reduceIte] at this
      simpa [k, yx, ynx, e1, e2] using this
  · -- faces
    by_cases L : (G.edge x) = (G.node x)
    · have enxx : (G.edge (G.node x)) = x := by rw [← L]; exact hp.edge_edge x
      have fx : G.face x = x := (F1 x).2 enxx.symm
      have fnx : G.face (G.node x) = (G.node x) := (F2 (G.node x)).2 L.symm
      by_cases yx : y = x
      · subst yx; simp [fx]
      by_cases ynx : y = (G.node x)
      · subst ynx; simp [fnx]
      have e1 : G.face y ≠ x := fun h => yx (((F1 y).1 h).trans enxx)
      have e2 : G.face y ≠ (G.node x) := fun h => ynx (((F2 y).1 h).trans L)
      have := lift_fH y ⟨yx, ynx⟩
      simp only [show y ≠ (G.edge x) from fun h => ynx (h.trans L),
        show y ≠ (G.edge (G.node x)) from fun h => yx (h.trans enxx), ↓reduceIte] at this
      simpa [k, yx, ynx, e1, e2] using this
    · have enxx : (G.edge (G.node x)) ≠ x := fun h => L (by
        have := congrArg G.edge h; rwa [hp.edge_edge, eq_comm] at this)
      have enxnx : (G.edge (G.node x)) ≠ (G.node x) := (hp (G.node x)).2
      have exx : (G.edge x) ≠ x := (hp x).2
      have fx1 : G.face x ≠ x := fun h => enxx ((F1 x).1 h).symm
      have fx2 : G.face x ≠ (G.node x) := fun h => exx ((F2 x).1 h).symm
      have fnx1 : G.face (G.node x) ≠ x := fun h => enxnx ((F1 (G.node x)).1 h).symm
      have fnx2 : G.face (G.node x) ≠ (G.node x) := fun h => L ((F2 (G.node x)).1 h).symm
      have hfx : lift (G.face x) = lift (G.edge (G.node x)) := by
        have := lift_fH (G.edge (G.node x)) ⟨enxx, enxnx⟩; simpa using this
      have hfnx : lift (G.face (G.node x)) = lift (G.edge x) := by
        have := lift_fH (G.edge x) ⟨exx, L⟩; simpa [exnx'] using this
      by_cases yx : y = x
      · subst yx; simp [k, fx1, fx2, L]
      by_cases ynx : y = (G.node x)
      · subst ynx; simp [k, fnx1, fnx2, L, nxx]
      by_cases yex : y = (G.edge x)
      · subst yex
        simp only [k, (F2 _).2 rfl, ↓reduceIte, nxx, L, exx]
        exact hfnx
      by_cases yenx : y = (G.edge (G.node x))
      · subst yenx
        simp only [k, (F1 _).2 rfl, ↓reduceIte, L, enxx, enxnx]
        exact hfx
      have e1 : G.face y ≠ x := fun h => yenx ((F1 y).1 h)
      have e2 : G.face y ≠ (G.node x) := fun h => yex ((F2 y).1 h)
      have := lift_fH y ⟨yx, ynx⟩
      simp only [yex, yenx, ↓reduceIte] at this
      simpa [k, yx, ynx, e1, e2] using this

end TwoNode

/-- A minimal counterexample is cubic (Gonthier's `minimal_counter_example_is_cubic`). -/
theorem MinimalCounterExample.cubic (hG : G.MinimalCounterExample) : G.Cubic := by
  intro x
  have h1 : G.node x ≠ x := node_ne_of_bridgeless hG.bridgeless x
  refine ⟨?_, h1⟩
  have hp0 := Function.minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts_node (G := G) x)
  have hle : Function.minimalPeriod G.node x ≤ 3 := hG.precubic x
  have hper := Function.iterate_minimalPeriod (f := G.node) (x := x)
  have hcases : Function.minimalPeriod G.node x = 1 ∨ Function.minimalPeriod G.node x = 2 ∨
      Function.minimalPeriod G.node x = 3 := by omega
  rcases hcases with hm | hm | hm <;> rw [hm] at hper
  · exact absurd hper h1
  · exfalso
    apply hG.noncolorable
    have h2 : G.node (G.node x) = x := hper
    refine fourColorable_of_walkup₂ (h1 := h1) hG.plain h2
      (hG.minimal ((G.WalkupE x).WalkupE ⟨G.node x, h1⟩) ?_ ?_)
    · exact
        { planar := planar_WalkupE _ _ (planar_WalkupE _ _ hG.planar)
          bridgeless := walkup₂_bridgeless hG.plain h2 hG.bridgeless
          plain := walkup₂_plain hG.plain h2
          precubic := walkup₂_precubic h2 hG.precubic }
    · have := card_walkup₂ (G := G) (x := x) (h1 := h1)
      omega
  · exact hper

/-- A minimal counterexample is planar, plain, cubic and connected (Gonthier's coercion
`minimal_counter_example_is_planar_plain_cubic_connected`). -/
theorem MinimalCounterExample.toPlanarPlainCubicConnected (hG : G.MinimalCounterExample) :
    G.PlanarPlainCubicConnected where
  plain := hG.plain
  cubic := hG.cubic
  connected := hG.connected
  planar := hG.planar

end Hypermap

end MetaMathlibExt.FourColor
