/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.Basic
import all CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.Basic

/-!
# Simulation of pointer plans on a path

A cursor determines both a full binary tree and the focused key. Each binary walk can be
translated to labeled graph moves, and each graph walk can be lifted back to a binary cursor
walk. The access and service proofs preserve visits and the one-unit restart charge.
-/


public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SearchTreesOnTrees

open BinarySearchTree

namespace OpsProof

variable {n : ℕ}

open BinaryEdge

private theorem in_frames (ctx : List (AccessModel.Frame n)) {t : BinaryTree (Fin n)}
    {p v : Fin n} (hp : p ∈ t) (ho : Ordered (ctx.foldl AccessModel.Frame.plug t)) :
    Ordered t ∧ (BinaryChild (ctx.foldl AccessModel.Frame.plug t) p v ↔ BinaryChild t p v) := by
  induction ctx generalizing t with
  | nil => exact ⟨ho, Iff.rfl⟩
  | cons f fs ih =>
    cases f with
    | left k r =>
      obtain ⟨ord, edges⟩ := ih (t := .node k t r) (Or.inl hp) ho
      exact ⟨ord.1, edges.trans (edgeL ord hp)⟩
    | right k l =>
      obtain ⟨ord, edges⟩ := ih (t := .node k l t) (Or.inr (Or.inr hp)) ho
      exact ⟨ord.2.1, edges.trans (edgeR ord hp)⟩

private theorem focus (c : AccessModel.Cursor n) (v : Fin n) (ho : Ordered c.tree) :
    Ordered (.node c.key c.left c.right) ∧
      (BinaryChild c.tree c.key v ↔ BinaryRoot c.left v ∨ BinaryRoot c.right v) := by
  obtain ⟨ord, e⟩ := in_frames c.parents (t := .node c.key c.left c.right) (v := v)
    (Or.inr (Or.inl rfl)) ho
  refine ⟨ord, e.trans ⟨?_, fun h => Or.inl ⟨rfl, h⟩⟩⟩
  rintro (h | h | h)
  · exact h.2
  · exact (lt_irrefl _ (all_iff_forall_mem.mp ord.2.2.1 _ (edge_mem h).1)).elim
  · exact (lt_irrefl _ (all_iff_forall_mem.mp ord.2.2.2 _ (edge_mem h).1)).elim

private theorem tree_ext {S T : AccessModel.Tree n} (h : S.tree = T.tree) : S = T := by
  cases S; cases T; cases h; rfl

private theorem child_moves {c : AccessModel.Cursor n} {v : Fin n} (ho : Ordered c.tree)
    (h : BinaryChild c.tree c.key v) : ∃ d : AccessModel.Cursor n,
      AccessModel.Step (ToBSTPrimitive (.child c.key v)) c d ∧ d.key = v ∧ d.tree = c.tree := by
  rcases c with ⟨k, l, r, fs⟩
  obtain ⟨ord, edges⟩ := focus (⟨k, l, r, fs⟩ : AccessModel.Cursor n) v ho
  rcases edges.mp h with ⟨a, b, hl⟩ | ⟨a, b, hr⟩
  · change l = _ at hl
    subst l
    have lt : v < k := all_iff_forall_mem.mp ord.2.2.1 _ (Or.inr (Or.inl rfl))
    refine ⟨⟨v, a, b, .left k r :: fs⟩, ?_, rfl, rfl⟩
    simpa [ToBSTPrimitive, lt] using (AccessModel.Step.left (p := k) (k := v) (a := a)
      (b := b) (c := r) (ctx := fs))
  · change r = _ at hr
    subst r
    have lt : k < v := all_iff_forall_mem.mp ord.2.2.2 _ (Or.inr (Or.inl rfl))
    refine ⟨⟨v, a, b, .right k l :: fs⟩, ?_, rfl, rfl⟩
    simpa [ToBSTPrimitive, lt.not_gt] using (AccessModel.Step.right (p := k) (k := v) (a := l)
      (b := a) (c := b) (ctx := fs))

private theorem downward {c d : AccessModel.Cursor n} {op : AccessModel.Primitive}
    (st : AccessModel.Step op c d) (side : op = .left ∨ op = .right) (ho : Ordered c.tree) :
    d.tree = c.tree ∧ BinaryChild c.tree c.key d.key ∧
      ToBSTPrimitive (.child c.key d.key) = op := by
  cases st <;> try solve | simp at side
  case left p k a b r fs =>
    obtain ⟨ord, edges⟩ := focus (⟨p, .node k a b, r, fs⟩ : AccessModel.Cursor n) k ho
    have lt : k < p := all_iff_forall_mem.mp ord.2.2.1 _ (Or.inr (Or.inl rfl))
    exact ⟨rfl, edges.mpr (Or.inl ⟨_, _, rfl⟩), ite_eq_left lt⟩
  case right p k l a b fs =>
    obtain ⟨ord, edges⟩ := focus (⟨p, l, .node k a b, fs⟩ : AccessModel.Cursor n) k ho
    have lt : p < k := all_iff_forall_mem.mp ord.2.2.2 _ (Or.inr (Or.inl rfl))
    exact ⟨rfl, edges.mpr (Or.inr ⟨_, _, rfl⟩), ite_eq_right lt.not_gt⟩

private theorem upward {c d : AccessModel.Cursor n} (st : AccessModel.Step .parent c d)
    (ho : Ordered c.tree) : d.tree = c.tree ∧ BinaryChild c.tree d.key c.key := by
  cases st with
  | parentOfLeft => exact ⟨rfl, (downward .left (Or.inl rfl) ho).2.1⟩
  | parentOfRight => exact ⟨rfl, (downward .right (Or.inr rfl) ho).2.1⟩

variable (E : ∀ n, AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n))
    (hroot : ∀ {n} (S : AccessModel.Tree n), BinaryRoot S.tree (E n S).val.root)
    (hchild : ∀ {n} (S : AccessModel.Tree n) (p v),
      Child (E n S).val p v ↔ BinaryChild S.tree p v)
    (hrot : ∀ {n} {c d : AccessModel.Cursor n} {S T : AccessModel.Tree n},
      AccessModel.Step .rotate c d → c.tree = S.tree → d.tree = T.tree →
      Rotates (SimpleGraph.pathGraph n) (E n S) (E n T) c.key)
    (huniq : ∀ {n} {S T U : Tree (SimpleGraph.pathGraph n)} {v : Fin n},
      Rotates (SimpleGraph.pathGraph n) S T v → Rotates (SimpleGraph.pathGraph n) S U v → T = U)

include hroot in
private theorem root_key {S : AccessModel.Tree n} {c : AccessModel.Cursor n}
    (hs : c.tree = S.tree) (hp : c.parents = []) : c.key = (E n S).val.root := by
  obtain ⟨a, b, hk⟩ := hroot S
  have eq : BinaryTree.node c.key c.left c.right = .node (E n S).val.root a b := by
    simpa [AccessModel.Cursor.tree, hp] using hs.trans hk
  exact (BinaryTree.node.inj eq).1

include hchild hrot in
private theorem step_to {c d : AccessModel.Cursor n} {op : AccessModel.Primitive}
    (st : AccessModel.Step op c d) (S : AccessModel.Tree n) (hs : c.tree = S.tree) :
    ∃ (T : AccessModel.Tree n) (a : Primitive n), d.tree = T.tree ∧ ToBSTPrimitive a = op ∧
      Step a (E n S, c.key) (E n T, d.key) := by
  have ord : Ordered c.tree := hs ▸ S.ordered
  cases op with
  | left | right =>
    obtain ⟨eq, edge, hop⟩ := downward st (by simp) ord
    exact ⟨S, .child c.key d.key, eq.trans hs, hop, rfl, rfl, rfl,
      (hchild S _ _).mpr (hs ▸ edge)⟩
  | parent =>
    obtain ⟨eq, edge⟩ := upward st ord
    have g := (hchild S _ _).mpr (hs ▸ edge)
    exact ⟨S, .parent, eq.trans hs, rfl, rfl, g.1, g.2.symm⟩
  | rotate =>
    obtain ⟨T, hd⟩ := (AccessModel.Walk.cons st (.nil d)).preservesTree S hs
    exact ⟨T, .rotate, hd, rfl, hrot st hs hd, by cases st <;> rfl⟩

private theorem moves_of_frame (c : AccessModel.Cursor n) (hp : c.parents ≠ []) :
    (∃ d, AccessModel.Step .parent c d) ∧ (∃ d, AccessModel.Step .rotate c d) := by
  rcases c with ⟨k, a, b, fs⟩
  cases fs with
  | nil => exact (hp rfl).elim
  | cons f fs =>
    cases f with
    | left => exact ⟨⟨_, .parentOfLeft⟩, ⟨_, .rotateLeftChild⟩⟩
    | right => exact ⟨⟨_, .parentOfRight⟩, ⟨_, .rotateRightChild⟩⟩

include hroot hchild hrot huniq in
private theorem step_from {c : AccessModel.Cursor n} {S : AccessModel.Tree n}
    {T : Tree (SimpleGraph.pathGraph n)} {v : Fin n} {op : Primitive n}
    (st : Step op (E n S, c.key) (T, v)) (hs : c.tree = S.tree) :
    ∃ d : AccessModel.Cursor n, AccessModel.Step (ToBSTPrimitive op) c d ∧ d.key = v ∧
      d.tree = ((E n).symm T).tree := by
  have ord : Ordered c.tree := hs ▸ S.ordered
  cases op with
  | child p w =>
    obtain ⟨rfl, rfl, rfl, edge⟩ := st
    have he := (hchild S _ _).mp edge
    obtain ⟨d, hop, hk, hd⟩ := child_moves ord (hs.symm ▸ he)
    exact ⟨d, hop, hk, by simpa using hd.trans hs⟩
  | parent =>
    obtain ⟨rfl, hn, rfl⟩ := st
    obtain ⟨d, hop⟩ := (moves_of_frame c (fun hp => hn (root_key E hroot hs hp))).1
    obtain ⟨hd, edge⟩ := upward hop ord
    have he := (hchild S _ _).mpr (hs ▸ edge)
    exact ⟨d, hop, he.2.symm, by simpa using hd.trans hs⟩
  | rotate =>
    obtain ⟨rot, rfl⟩ := st
    obtain ⟨d, hop⟩ := (moves_of_frame c (fun hp => rot.1 (root_key E hroot hs hp))).2
    obtain ⟨U, hu⟩ := (AccessModel.Walk.cons hop (.nil d)).preservesTree S hs
    have hT : E n U = T := huniq (hrot hop hs hu) rot
    exact ⟨d, hop, by cases hop <;> rfl, by rw [← hT, Equiv.symm_apply_apply]; exact hu⟩

include hchild hrot in
private theorem walk_to {ops : List AccessModel.Primitive} {c d : AccessModel.Cursor n}
    {vs : List (Fin n)} (w : AccessModel.Walk ops c d vs) (S T : AccessModel.Tree n)
    (hs : c.tree = S.tree) (ht : d.tree = T.tree) :
    ∃ as : List (Primitive n), as.map ToBSTPrimitive = ops ∧
      Walk as (E n S, c.key) (E n T, d.key) vs := by
  induction w generalizing S with
  | nil =>
    have e : S = T := tree_ext (hs.symm.trans ht)
    subst T
    exact ⟨[], rfl, .nil _⟩
  | cons st _ ih =>
    obtain ⟨U, a, hu, ha, ga⟩ := step_to E hchild hrot st S hs
    obtain ⟨as, has, gw⟩ := ih U hu ht
    exact ⟨a :: as, by simp only [List.map_cons, ha, has], .cons ga gw⟩

include hroot hchild hrot huniq in
private theorem walk_from {as : List (Primitive n)} {x y : Tree (SimpleGraph.pathGraph n) × Fin n}
    {vs : List (Fin n)} (w : Walk as x y vs) (c : AccessModel.Cursor n)
    (hs : c.tree = ((E n).symm x.1).tree) (hk : c.key = x.2) :
    ∃ d : AccessModel.Cursor n, AccessModel.Walk (as.map ToBSTPrimitive) c d vs ∧
      d.tree = ((E n).symm y.1).tree := by
  induction w generalizing c with
  | nil => exact ⟨c, hk ▸ AccessModel.Walk.nil c, hs⟩
  | @cons a as x u y vs st _ ih =>
    have gs : Step a (E n ((E n).symm x.1), c.key) (u.1, u.2) := by simpa [hk] using st
    obtain ⟨d, sd, kd, td⟩ := step_from E hroot hchild hrot huniq gs hs
    obtain ⟨e, dw, te⟩ := ih d td kd
    exact ⟨e, by simpa only [hk, List.map_cons] using AccessModel.Walk.cons sd dw, te⟩

include hroot hchild hrot in
private theorem access_to {S T : AccessModel.Tree n} {v : Fin n} {ops}
    (ha : AccessModel.Access S v ops T) :
    ∃ as : List (Primitive n), as.map ToBSTPrimitive = ops ∧ Access (E n S) v as (E n T) := by
  obtain ⟨c, d, vs, hp, hs, w, hit, ht⟩ := ha
  obtain ⟨as, e, gw⟩ := walk_to E hchild hrot w S T hs ht
  exact ⟨as, e, d.key, vs, root_key E hroot hs hp ▸ gw, hit⟩

include hroot hchild hrot huniq in
private theorem access_from {S T : AccessModel.Tree n} {v : Fin n} {as}
    (ha : Access (E n S) v as (E n T)) : AccessModel.Access S v (as.map ToBSTPrimitive) T := by
  obtain ⟨k, vs, w, hit⟩ := ha
  obtain ⟨l, r, ht⟩ := hroot S
  let c : AccessModel.Cursor n := ⟨(E n S).val.root, l, r, []⟩
  have hs : c.tree = S.tree := ht.symm
  obtain ⟨d, bw, hd⟩ := walk_from E hroot hchild hrot huniq w c (by simpa using hs) rfl
  exact ⟨c, d, vs, rfl, hs, bw, hit, by simpa using hd⟩

end OpsProof

/-- **On a path, the two pointer models serve exactly the same translated plans.**
Given a root- and child-preserving tree equivalence, agreement of binary rotations, and
uniqueness of rotation outcomes, translating child moves to left or right preserves and
reflects service with the same requests, final tree and cost. Each access starts at the
current root and need only visit, not finish at, the requested key.

Source: Bose et al., [§2, Definition 3 and Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for the path specialization. Definition 3 charges for moves and rotations; both Lean models
also charge one unit per request, including a root request with no operations. -/
theorem serves_iff_path_plan (E : ∀ n, AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n))
    (hroot : ∀ {n} (S : AccessModel.Tree n), BinaryRoot S.tree (E n S).val.root)
    (hchild : ∀ {n} (S : AccessModel.Tree n) (p v),
      Child (E n S).val p v ↔ BinaryChild S.tree p v)
    (hrot : ∀ {n} {c d : AccessModel.Cursor n} {S T : AccessModel.Tree n},
      AccessModel.Step .rotate c d → c.tree = S.tree → d.tree = T.tree →
      Rotates (SimpleGraph.pathGraph n) (E n S) (E n T) c.key)
    (huniq : ∀ {n} {S T U : Tree (SimpleGraph.pathGraph n)} {v : Fin n},
      Rotates (SimpleGraph.pathGraph n) S T v → Rotates (SimpleGraph.pathGraph n) S U v → T = U)
    {n : ℕ} (S T : AccessModel.Tree n) (requests : List (Fin n))
    (plan : List (List AccessModel.Primitive)) (cost : ℕ) :
    AccessModel.Serves S requests plan T cost ↔
      ∃ treePlan : List (List (Primitive n)), treePlan.map (List.map ToBSTPrimitive) = plan ∧
        Serves (E n S) requests treePlan (E n T) cost := by
  constructor
  · induction requests generalizing S plan cost with
    | nil =>
      cases plan with
      | nil => rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl, rfl⟩
      | cons => exact False.elim
    | cons v vs ih =>
      cases plan with
      | nil => exact False.elim
      | cons ops plan =>
        rintro ⟨U, k, acc, tail, rfl⟩
        obtain ⟨as, rfl, ga⟩ := OpsProof.access_to E hroot hchild hrot acc
        obtain ⟨ts, rfl, gt⟩ := ih U _ k tail
        exact ⟨as :: ts, rfl, E n U, k, ga, gt, by simp⟩
  · rintro ⟨ts, rfl, served⟩
    induction requests generalizing S ts cost with
    | nil =>
      cases ts with
      | nil => exact ⟨(E n).injective served.1, served.2⟩
      | cons => exact False.elim served
    | cons v vs ih =>
      cases ts with
      | nil => exact False.elim served
      | cons as ts =>
        obtain ⟨U, k, acc, tail, rfl⟩ := served
        let B := (E n).symm U
        have eb : E n B = U := (E n).apply_symm_apply _
        refine ⟨B, k, OpsProof.access_from E hroot hchild hrot huniq (eb.symm ▸ acc),
          ih B k ts (eb.symm ▸ tail), by simp⟩

end Cslib.Algorithms.Lean.SearchTreesOnTrees
