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
# Binary rotations in the path model

For a fixed root- and child-preserving path equivalence, strict ordering identifies the
transferred middle subtree. Rebuilding the binary cursor context then gives the same rotated
tree as the general model.
-/


@[expose] public section

namespace Cslib.Algorithms.Lean.SearchTreesOnTrees
open BinarySearchTree
open AccessModel (Frame Cursor)

namespace BinRotationProof

variable {n : ℕ}
private abbrev B (n : ℕ) := BinaryTree (Fin n)

open BinaryEdge

private theorem localize {t : B n} (o : Ordered t) {k : Fin n} (hk : k ∈ t) :
    ∃ a b : B n, Ordered (.node k a b) ∧
      (∀ x, x ∈ BinaryTree.node k a b → x ∈ t) ∧
      ∀ x, x ∈ BinaryTree.node k a b → ∀ w, BinaryChild t x w ↔ BinaryChild (.node k a b) x w := by
  induction t with
  | nil => contradiction
  | node z l r il ir =>
    rcases mem_node.mp hk with h | rfl | h
    · obtain ⟨a,b,ho,sub,he⟩ := il o.1 h
      exact ⟨a, b, ho, fun x hx => Or.inl (sub x hx),
        fun x hx w => (edgeL o (sub x hx)).trans (he x hx w)⟩
    · exact ⟨l,r,o,fun _ => id,fun _ _ _ => Iff.rfl⟩
    · obtain ⟨a,b,ho,sub,he⟩ := ir o.2.1 h
      exact ⟨a, b, ho, fun x hx => Or.inr (.inr (sub x hx)),
        fun x hx w => (edgeR o (sub x hx)).trans (he x hx w)⟩

private theorem rootChildren {k w : Fin n} {a b : B n} (ho : Ordered (.node k a b)) :
    BinaryChild (.node k a b) k w → BinaryRoot a w ∨ BinaryRoot b w := by
  rintro (⟨_, h⟩ | h | h)
  · exact h
  · exact (lt_irrefl k (left_lt ho (edge_mem h).1)).elim
  · exact (lt_irrefl k (right_lt ho (edge_mem h).1)).elim

private theorem fork {t : B n} (o : Ordered t) {k p w : Fin n} (hp : BinaryChild t k p)
    (hw : BinaryChild t k w) (ne : w ≠ p) : (p < k ∧ k < w) ∨ (w < k ∧ k < p) := by
  obtain ⟨a,b,ho,_,he⟩ := localize o (edge_mem hp).1
  have H := he k (by simp)
  rcases rootChildren ho ((H p).mp hp) with pl | pr <;>
    rcases rootChildren ho ((H w).mp hw) with wl | wr
  · exact (ne (root_unique wl pl)).elim
  · exact Or.inl ⟨left_lt ho (root_mem pl), right_lt ho (root_mem wr)⟩
  · exact Or.inr ⟨left_lt ho (root_mem wl), right_lt ho (root_mem pr)⟩
  · exact (ne (root_unique wr pr)).elim

private theorem chain {t : B n} (o : Ordered t) {k p w : Fin n} (hp : BinaryChild t k p)
    (hw : BinaryChild t p w) : (p < k ∧ w < k) ∨ (k < p ∧ k < w) := by
  obtain ⟨a,b,ho,_,he⟩ := localize o (edge_mem hp).1
  rcases rootChildren ho ((he k (by simp) p).mp hp) with pl | pr
  · have pm := root_mem pl
    have h := (edgeL ho pm).mp ((he p (Or.inl pm) w).mp hw)
    exact Or.inl ⟨left_lt ho pm, left_lt ho (edge_mem h).2⟩
  · have pm := root_mem pr
    have h := (edgeR ho pm).mp ((he p (Or.inr (.inr pm)) w).mp hw)
    exact Or.inr ⟨right_lt ho pm, right_lt ho (edge_mem h).2⟩

/-- Record `none` for the root so the same comparison works inside and outside a zipper. -/
private noncomputable def boss (s : RootedTree n) (v : Fin n) : Option (Fin n) :=
  if v = s.root then none else some (s.parent v)

private theorem boss_eq {s : RootedTree n} {v p : Fin n} : boss s v = some p ↔ Child s p v := by
  by_cases e : v = s.root <;> simp [boss, Child, e]

private def Fits (f : Fin n → Option (Fin n)) : B n → Option (Fin n) → Prop
  | .nil, _ => True
  | .node x a b, up => f x = up ∧ Fits f a (some x) ∧ Fits f b (some x)

private theorem fits_of_edges {t : B n} {f : Fin n → Option (Fin n)} {up : Option (Fin n)}
    (hr : ∀ x, BinaryRoot t x → f x = up) (hc : ∀ p v, BinaryChild t p v → f v = some p) :
    Fits f t up := by
  induction t generalizing up with
  | nil => trivial
  | node x a b ia ib =>
    exact ⟨hr _ ⟨_,_,rfl⟩, ia (fun _ h => hc _ _ (Or.inl ⟨rfl, Or.inl h⟩))
      (fun _ _ h => hc _ _ (Or.inr (.inl h))), ib (fun _ h => hc _ _ (Or.inl ⟨rfl, Or.inr h⟩))
      (fun _ _ h => hc _ _ (Or.inr (.inr h)))⟩

private theorem fits_unique {t : B n} {f g : Fin n → Option (Fin n)} {up : Option (Fin n)}
    (hf : Fits f t up) (hg : Fits g t up) {x : Fin n} (hx : x ∈ t) : f x = g x := by
  induction t generalizing up with
  | nil => contradiction
  | node k a b ia ib =>
    rcases mem_node.mp hx with h | rfl | h
    · exact ia hf.2.1 hg.2.1 h
    · exact hf.1.trans hg.1.symm
    · exact ib hf.2.2 hg.2.2 h

private theorem fits_state (E : ∀ n, AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n))
    (hr : ∀ {n} (S : AccessModel.Tree n), BinaryRoot S.tree ((E n S).val.root))
    (hc : ∀ {n} (S : AccessModel.Tree n) p v,
      Child (E n S).val p v ↔ BinaryChild S.tree p v)
    (S : AccessModel.Tree n) : Fits (boss (E n S).val) S.tree none := by
  apply fits_of_edges
  · intro x h
    simp [boss,root_unique h (hr S)]
  · exact fun p v h => boss_eq.mpr ((hc S p v).mpr h)

private theorem focusFits (ctx : List (Frame n)) {t : B n} {up : Option (Fin n)}
    {f : Fin n → Option (Fin n)} (h : Fits f (ctx.foldl Frame.plug t) up) :
    ∃ q, Fits f t q := by
  induction ctx generalizing t with
  | nil => exact ⟨_, h⟩
  | cons fr ctx ih =>
    obtain ⟨q,hq⟩ := ih (t := fr.plug t) h
    cases fr with
    | left x r => exact ⟨_, hq.2.1⟩
    | right x l => exact ⟨_, hq.2.2⟩

private theorem focusOrdered (ctx : List (Frame n)) {t : B n}
    (h : Ordered (ctx.foldl Frame.plug t)) : Ordered t := by
  induction ctx generalizing t with
  | nil => exact h
  | cons fr ctx ih =>
    have hq := ih (t := fr.plug t) h
    cases fr with
    | left x r => exact hq.1
    | right x l => exact hq.2.1

/-- The observable changes of parent, with the transfer decision characterized by order. -/
private structure Delta (f g : Fin n → Option (Fin n)) (k p : Fin n) : Prop where
  promoted : g k = f p
  demoted : g p = some k
  stable : ∀ w, w ≠ k → w ≠ p → f w ≠ some k → g w = f w
  inner : ∀ w, w ≠ p → f w = some k → (p < k ∧ w < k ∨ k < p ∧ k < w) → g w = some p
  outer : ∀ w, w ≠ p → f w = some k → (p < k ∧ k < w ∨ k < p ∧ w < k) → g w = some k

private theorem deltaOfRotation (E : ∀ n, AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n))
    (hc : ∀ {n} (S : AccessModel.Tree n) p v,
      Child (E n S).val p v ↔ BinaryChild S.tree p v)
    {S U : Tree (SimpleGraph.pathGraph n)} {k p : Fin n} (ne : k ≠ p)
    (hf : boss S.val k = some p) (h : Rotates _ S U k) : Delta (boss S.val) (boss U.val) k p := by
  classical
  obtain ⟨hkr, hkp⟩ := boss_eq.mp hf
  obtain ⟨_, hr, hpar⟩ := h
  rw [hkp] at hr hpar
  have root_iff {w} (wk : w ≠ k) (wp : w ≠ p) : w = U.val.root ↔ w = S.val.root := by
    rw [hr]; split_ifs <;> grind
  have gp : boss U.val p = some k := by
    apply boss_eq.mpr
    exact ⟨by rw [hr]; split_ifs <;> grind, by simpa [Ne.symm ne] using hpar p⟩
  let A := (E n).symm U
  have he {x y} (h : boss U.val y = some x) : BinaryChild A.tree x y := by
    apply (hc A x y).mp
    simpa [A] using boss_eq.mp h
  have choose {w} (wp : w ≠ p) (fw : boss S.val w = some k) :
      boss U.val w = some p ∨ boss U.val w = some k := by
    have wk : w ≠ k := by rintro rfl; simp_all
    obtain ⟨hwr, hw⟩ := boss_eq.mp fw
    have hwu : w ≠ U.val.root := fun e => hwr ((root_iff wk wp).mp e)
    simp only [boss, ite_eq_right hwu, hpar, ite_eq_right wk, ite_eq_right wp, hw]
    split <;> simp
  refine ⟨?_, gp, ?_, ?_, ?_⟩
  · by_cases pr : p = S.val.root
    · simp [boss, hr, pr]
    · simp [boss, hr, pr, hkr, hpar]
  · intro w wk wp hfk
    by_cases wr : w = S.val.root
    · simp only [boss, ite_eq_left wr, ite_eq_left ((root_iff wk wp).mpr wr)]
    · have hn : ¬ Child S.val k w := fun h => hfk (boss_eq.mpr h)
      have wu : w ≠ U.val.root := fun e => wr ((root_iff wk wp).mp e)
      simp [boss, wr, wu, hpar, wk, wp, hn]
  · intro w wp fw hside
    obtain h | h := choose wp fw
    · exact h
    · have hf := fork A.ordered (he gp) (he h) wp
      rcases hf with h' | h' <;> rcases hside with h'' | h'' <;> omega
  · intro w wp fw hside
    obtain h | h := choose wp fw
    · have hf := chain A.ordered (he gp) (he h)
      rcases hf with h' | h' <;> rcases hside with h'' | h'' <;> omega
    · exact h

private theorem mapSubtree {f g : Fin n → Option (Fin n)} {k p : Fin n} (d : Delta f g k p)
    {t : B n} (away : ∀ x, x ∈ t → x ≠ k ∧ x ≠ p) {up up' : Option (Fin n)}
    (hroot : ∀ x, BinaryRoot t x → f x = up → g x = up') (fit : Fits f t up) :
    Fits g t up' := by
  induction t generalizing up up' with
  | nil => trivial
  | node x l r il ir =>
    have hx := away x (by simp)
    have pass {w} (h : w ∈ BinaryTree.node x l r) (fw : f w = some x) : g w = some x :=
      (d.stable _ (away w h).1 (away w h).2 (by simpa [fw] using hx.1)).trans fw
    exact ⟨hroot x ⟨_, _, rfl⟩ fit.1,
      il (fun w hw => away w (Or.inl hw)) (fun _ hr => pass (.inl (root_mem hr))) fit.2.1,
      ir (fun w hw => away w (Or.inr (.inr hw)))
        (fun _ hr => pass (.inr (.inr (root_mem hr)))) fit.2.2⟩

/-- Lift a local replacement through the shared zipper. A sibling and its parent lie
on the other side of an ancestor separator from both keys of the rotation. -/
private theorem liftCtx {f g : Fin n → Option (Fin n)} {k p : Fin n} (d : Delta f g k p)
    (ctx : List (Frame n)) {old new : B n} (hk : k ∈ old) (hp : p ∈ old)
    (ho : Ordered (ctx.foldl Frame.plug old))
    (localFit : ∀ up, up ≠ some k → Fits f old up → Fits g new up)
    (up : Option (Fin n)) (hu : up ≠ some k) (hf : Fits f (ctx.foldl Frame.plug old) up) :
    Fits g (ctx.foldl Frame.plug new) up := by
  induction ctx generalizing old new with
  | nil => exact localFit up hu hf
  | cons fr ctx ih =>
    have ord := focusOrdered ctx (t := fr.plug old) ho
    cases fr with
    | left x r =>
      apply ih (old := .node x old r) (Or.inl hk) (Or.inl hp) ho _ hf
      intro q hq fit
      have h1 := left_lt ord hk; have h2 := left_lt ord hp
      have away (w) (hw : w ∈ r) : w ≠ k ∧ w ≠ p := by
        have := right_lt ord hw; constructor <;> omega
      have st := d.stable x (by omega) (by omega) (fit.1 ▸ hq)
      refine ⟨st.trans fit.1, localFit _ (by simp; omega) fit.2.1, mapSubtree d away ?_ fit.2.2⟩
      intro w h fw
      obtain ⟨hk, hp⟩ := away w (root_mem h)
      exact (d.stable _ hk hp (by simp [fw]; omega)).trans fw
    | right x l =>
      apply ih (old := .node x l old) (Or.inr (.inr hk)) (Or.inr (.inr hp)) ho _ hf
      intro q hq fit
      have h1 := right_lt ord hk; have h2 := right_lt ord hp
      have away (w) (hw : w ∈ l) : w ≠ k ∧ w ≠ p := by have := left_lt ord hw; constructor <;> omega
      have st := d.stable x (by omega) (by omega) (fit.1 ▸ hq)
      refine ⟨st.trans fit.1, mapSubtree d away ?_ fit.2.1, localFit _ (by simp; omega) fit.2.2⟩
      intro w h fw
      obtain ⟨hk, hp⟩ := away w (root_mem h)
      exact (d.stable _ hk hp (by simp [fw]; omega)).trans fw

private structure Replacement (old new : B n) (k p : Fin n) : Prop where
  key_mem : k ∈ old
  parent_mem : p ∈ old
  distinct : k ≠ p
  oldEdge : ∀ f q, Fits f old q → f k = some p
  fits : ∀ f g, Delta f g k p → ∀ q, Fits f old q → Fits g new q

private theorem leftReplacement {k p : Fin n} {a b c : B n}
    (o : Ordered (.node p (.node k a b) c)) :
    Replacement (.node p (.node k a b) c) (.node k a (.node p b c)) k p := by
  have kp : k < p := left_lt o (by simp)
  refine ⟨by simp, by simp, kp.ne, fun _ _ hf => hf.2.1.1, ?_⟩
  intro f g d q hf
  have ha (w) (hw : w ∈ a) : w < k := left_lt o.1 hw
  have hb (w) (hw : w ∈ b) : k < w ∧ w < p := ⟨right_lt o.1 hw, left_lt o (Or.inr (.inr hw))⟩
  have hC (w) (hw : w ∈ c) : p < w := right_lt o hw
  refine ⟨d.promoted.trans hf.1, ?_, d.demoted, ?_, ?_⟩
  · apply mapSubtree d (t := a) (up := some k) _ _ hf.2.1.2.1
    · intro w hw; have := ha w hw; constructor <;> omega
    · intro w hr fw; have := ha w (root_mem hr); exact d.outer w (by omega) fw (Or.inr ⟨kp, this⟩)
  · apply mapSubtree d (t := b) (up := some k) _ _ hf.2.1.2.2
    · intro w hw; have := hb w hw; constructor <;> omega
    · intro w hr fw; have := hb w (root_mem hr); exact d.inner w this.2.ne fw (Or.inr ⟨kp,this.1⟩)
  · apply mapSubtree d (t := c) (up := some p) _ _ hf.2.2
    · intro w hw; have := hC w hw; constructor <;> omega
    · intro w hr fw; have := hC w (root_mem hr)
      exact (d.stable _ (by omega) (by omega) (by simpa [fw] using kp.ne')).trans fw

private theorem rightReplacement {k p : Fin n} {a b c : B n}
    (o : Ordered (.node p a (.node k b c))) :
    Replacement (.node p a (.node k b c)) (.node k (.node p a b) c) k p := by
  have pk : p < k := right_lt o (by simp)
  refine ⟨by simp, by simp, pk.ne', fun _ _ hf => hf.2.2.1, ?_⟩
  intro f g d q hf
  have ha (w) (hw : w ∈ a) : w < p := left_lt o hw
  have hb (w) (hw : w ∈ b) : p < w ∧ w < k := ⟨right_lt o (Or.inl hw), left_lt o.2.1 hw⟩
  have hC (w) (hw : w ∈ c) : k < w := right_lt o.2.1 hw
  refine ⟨d.promoted.trans hf.1, ⟨d.demoted, ?_, ?_⟩, ?_⟩
  · apply mapSubtree d (t := a) (up := some p) _ _ hf.2.1
    · intro w hw; have := ha w hw; constructor <;> omega
    · intro w hr fw; have := ha w (root_mem hr)
      exact (d.stable _ (by omega) (by omega) (by simpa [fw] using pk.ne)).trans fw
  · apply mapSubtree d (t := b) (up := some k) _ _ hf.2.2.2.1
    · intro w hw; have := hb w hw; constructor <;> omega
    · intro w hr fw; have := hb w (root_mem hr); exact d.inner w this.1.ne' fw (Or.inl ⟨pk,this.2⟩)
  · apply mapSubtree d (t := c) (up := some k) _ _ hf.2.2.2.2
    · intro w hw; have := hC w hw; constructor <;> omega
    · intro w hr fw; have := hC w (root_mem hr); exact d.outer w (by omega) fw (Or.inl ⟨pk,this⟩)

private theorem sameRotation {G : SimpleGraph (Fin n)} {S T U : Tree G} {k : Fin n}
    (h : Rotates G S U k) (eqv : ∀ x, boss U.val x = boss T.val x) : Rotates G S T k := by
  classical
  have rt : T.val.root = U.val.root := by
    have e := eqv T.val.root
    by_contra ne
    simp [boss,ne] at e
  have pt (w) : T.val.parent w = U.val.parent w := by
    by_cases wt : w = T.val.root
    · subst w; rw [T.val.root_parent, rt, U.val.root_parent]
    · have wu : w ≠ U.val.root := by simpa [← rt] using wt
      simpa [boss,wt,wu] using (eqv w).symm
  exact ⟨h.1, rt.trans h.2.1, fun w => (pt w).trans (h.2.2 w)⟩

private theorem replacementRotates (E : ∀ n, AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n))
    (hr : ∀ {n} (S : AccessModel.Tree n), BinaryRoot S.tree ((E n S).val.root))
    (hc : ∀ {n} (S : AccessModel.Tree n) p v,
      Child (E n S).val p v ↔ BinaryChild S.tree p v)
    (hex : ∀ {n} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n),
      v ≠ S.val.root → ∃ U, Rotates G S U v)
    {S T : AccessModel.Tree n} {k p : Fin n} (ctx : List (Frame n)) {old new : B n}
    (hs : ctx.foldl Frame.plug old = S.tree) (ht : ctx.foldl Frame.plug new = T.tree)
    (rep : Ordered old → Replacement old new k p) : Rotates _ (E n S) (E n T) k := by
  have ord : Ordered (ctx.foldl Frame.plug old) := hs ▸ S.ordered
  have R := rep (focusOrdered ctx ord)
  have fs := fits_state E hr hc S
  rw [← hs] at fs
  obtain ⟨q,fq⟩ := focusFits ctx fs
  have hk := R.oldEdge _ q fq
  obtain ⟨U,hU⟩ := hex (E n S) k (boss_eq.mp hk).1
  have d := deltaOfRotation E hc R.distinct hk hU
  have fg := liftCtx d ctx R.key_mem R.parent_mem ord (new := new)
    (fun up _ => R.fits _ _ d up) none (by simp) fs
  rw [ht] at fg
  exact sameRotation hU (fun x => fits_unique fg (fits_state E hr hc T) (T.full x))

end BinRotationProof

/-- **A binary cursor rotation promotes the same vertex of the path search tree.** Assume a
bijection between binary trees and path search trees that preserves root labels and child
edges, and existence of general search-tree rotations. A legal binary rotation with the
given initial and final reconstructed trees then satisfies the graph rotation predicate.

Source: Bose et al., [§2, Observation 2, PDF p. 8](https://arxiv.org/pdf/1908.00848v1#page=8),
for agreement of rotations on paths. The statement here is relative to a root- and
child-preserving identification of the two encodings. -/
theorem binary_rotation_agrees (E : ∀ n, AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n))
    (path_root : ∀ {n} (S : AccessModel.Tree n), BinaryRoot S.tree ((E n S).val.root))
    (path_child : ∀ {n} (S : AccessModel.Tree n) p v,
      Child (E n S).val p v ↔ BinaryChild S.tree p v)
    (rotation_exists : ∀ {n} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n),
      v ≠ S.val.root → ∃ U, Rotates G S U v)
    {n : ℕ} {c d : Cursor n} {S T : AccessModel.Tree n}
    (step : AccessModel.Step .rotate c d) (hs : c.tree = S.tree) (ht : d.tree = T.tree) :
    Rotates (SimpleGraph.pathGraph n) (E n S) (E n T) c.key := by
  cases step with
  | @rotateLeftChild p k a b c ctx =>
    exact BinRotationProof.replacementRotates E path_root path_child rotation_exists ctx
      (old := .node p (.node k a b) c) (new := .node k a (.node p b c)) hs ht
      BinRotationProof.leftReplacement
  | @rotateRightChild p k a b c ctx =>
    exact BinRotationProof.replacementRotates E path_root path_child rotation_exists ctx
      (old := .node p a (.node k b c)) (new := .node k (.node p a b) c) hs ht
      BinRotationProof.rightReplacement

end Cslib.Algorithms.Lean.SearchTreesOnTrees
