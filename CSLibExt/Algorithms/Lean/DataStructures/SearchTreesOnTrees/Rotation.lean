/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.Basic

/-!
# Validity of a general search-tree rotation

The promoted vertex takes its parent’s old descendant set. The demoted parent keeps the
branches outside the promoted subtree and gains the branches that touch it in the underlying
graph. The proof verifies the connected-component condition throughout the changed tree.
-/


public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SearchTreesOnTrees

namespace RotationProof

variable {n : ℕ} {S : RootedTree n} {G : SimpleGraph (Fin n)} {a b c x y : Fin n}

private theorem rotStep (h : Child S a b) : S.depth b = S.depth a + 1 :=
  h.2 ▸ S.parent_depth b h.1

private theorem rotUp (h : Descendant S a b) : S.depth a ≤ S.depth b := by
  induction h with
  | refl => rfl
  | tail _ hc ih => have := rotStep hc; omega

private theorem rotLast :
    Descendant S a b ↔ a = b ∨ (b ≠ S.root ∧ Descendant S a (S.parent b)) := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | tail h e => exact Or.inr ⟨e.1, e.2.symm ▸ h⟩
  · rintro (rfl | ⟨hn, h⟩)
    · exact .refl
    · exact h.tail (show Child S _ _ from ⟨hn, rfl⟩)

private theorem rotAnti (h : Descendant S a b) (k : Descendant S b a) : a = b := by
  rcases rotLast.mp h with eq | ⟨hb, hh⟩
  · exact eq
  · have := rotUp hh; have := rotUp k; have := S.parent_depth b hb; omega

private theorem rotRoot (S : RootedTree n) (x : Fin n) : Descendant S S.root x := by
  by_cases h : x = S.root
  · subst x; exact .refl
  · exact rotLast.mpr (.inr ⟨h, rotRoot S (S.parent x)⟩)
termination_by S.depth x
decreasing_by have := S.parent_depth x h; omega

private theorem rotChain {x : Fin n} (h : Descendant S a x) (k : Descendant S b x) :
    Descendant S a b ∨ Descendant S b a := by
  rcases rotLast.mp h with rfl | ⟨hx, hh⟩
  · exact Or.inr k
  rcases rotLast.mp k with rfl | ⟨_, hk⟩
  · exact Or.inl h
  exact rotChain (x := S.parent x) hh hk
termination_by S.depth x
decreasing_by have := S.parent_depth x hx; omega

private theorem rotFirst (h : Descendant S a x) (hne : x ≠ a) :
    ∃ b, Child S a b ∧ Descendant S b x := by
  rcases Relation.ReflTransGen.cases_head h with he | ⟨b, hb, hh⟩
  · exact False.elim (hne he.symm)
  · exact ⟨b, hb, hh⟩

private theorem rotStrict (hc : Child S a c) (h : Descendant S c x) :
    Descendant S a x ∧ x ≠ a := by
  refine ⟨(Relation.ReflTransGen.single hc).trans h, ?_⟩
  have := rotUp h; have := rotStep hc; rintro rfl; omega

private abbrev rotSet (S : RootedTree n) (a : Fin n) : Set (Fin n) := {x | Descendant S a x}

/-- Connectivity in a set, expressed by propagation of predicates across internal edges. -/
private def rotConn (G : SimpleGraph (Fin n)) (A : Set (Fin n)) : Prop :=
  ∀ (Q : Fin n → Prop), (∀ x y, x ∈ A → y ∈ A → Q x → G.Adj x y → Q y) →
    ∀ x y, x ∈ A → y ∈ A → Q x → Q y

private theorem rotProp {V : Type*} {H : SimpleGraph V} {u w : V} (h : H.Reachable u w)
    (Q : V → Prop) (step : ∀ i j, Q i → H.Adj i j → Q j) (hu : Q u) : Q w := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ e ih => exact step _ _ ih e

private theorem rotOldConn (hs : IsSearchTree G S) (r : Fin n) : rotConn G (rotSet S r) := by
  intro Q step x y hx hy hqx
  by_cases hr : r = S.root
  · subst r
    exact rotProp (hs.1.connected x y) Q (fun i j => step i j (rotRoot S i) (rotRoot S j)) hqx
  let i : {v // Child S (S.parent r) v} := ⟨r, hr, rfl⟩
  obtain ⟨e, he⟩ := hs.2 (S.parent r)
  let X : {v // Descendant S (S.parent r) v ∧ v ≠ S.parent r} := ⟨x, rotStrict i.2 hx⟩
  let Y : {v // Descendant S (S.parent r) v ∧ v ≠ S.parent r} := ⟨y, rotStrict i.2 hy⟩
  have hx' := (he i X).2 hx
  have hy' := (he i Y).2 hy
  apply rotProp ((e i).reachable_toSimpleGraph hx' hy') (fun t => Q t.val.val) _ hqx
  exact fun u w => step _ _ ((he i u.val).1 u.property) ((he i w.val).1 w.property)

private theorem rotOldSep (hs : IsSearchTree G S) (hc : Child S a c)
    (hx : Descendant S c x) (hy : Descendant S a y) (hne : y ≠ a) (hxy : G.Adj x y) :
    Descendant S c y := by
  obtain ⟨e, he⟩ := hs.2 a
  let X : {v // Descendant S a v ∧ v ≠ a} := ⟨x, rotStrict hc hx⟩
  let Y : {v // Descendant S a v ∧ v ≠ a} := ⟨y, hy, hne⟩
  have eq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (G := DeletedSubtree G S a) (v := X) (w := Y) hxy
  apply (he ⟨c, hc⟩ Y).1
  exact eq.symm.trans ((he ⟨c, hc⟩ X).2 hx : (DeletedSubtree G S a).connectedComponentMk X = _)

private theorem rotEscape {a : Fin n} (hs : IsSearchTree G S)
    (hx : Descendant S a x) (hy : ¬ Descendant S a y)
    (hxy : G.Adj x y) : Descendant S y a := by
  by_cases ha : a = S.root
  · subst a; exact False.elim (hy (rotRoot S y))
  have hc : Child S (S.parent a) a := ⟨ha, rfl⟩
  by_cases hp : Descendant S (S.parent a) y
  · by_cases he : y = S.parent a
    · exact he ▸ Relation.ReflTransGen.single hc
    · exact False.elim (hy (rotOldSep hs hc hx hp he hxy))
  exact (rotEscape (a := S.parent a) hs (rotStrict hc hx).1 hp hxy).tail hc
termination_by S.depth a
decreasing_by have := S.parent_depth a ha; omega

private theorem rotLink (hs : IsSearchTree G S) (hc : Child S a c) :
    ∃ z, Descendant S c z ∧ G.Adj a z := by
  by_contra! h
  have no := rotStrict hc (Relation.ReflTransGen.refl : Descendant S c c)
  have yes : Descendant S c a := rotOldConn hs a (Descendant S c) (by
    intro x y _ hy hx hxy
    by_cases eq : y = a
    · subst y; exact False.elim (h x hx hxy.symm)
    · exact rotOldSep hs hc hx hy eq hxy) c a no.1 .refl .refl
  exact no.2 (rotAnti yes no.1)

/-- Connected descendant sets and comparable endpoints on every graph edge suffice:
map each child to the component containing that child in the deleted subtree. -/
private theorem rotSearch (ht : G.IsTree)
    (cmp : ∀ x y, G.Adj x y → Descendant S x y ∨ Descendant S y x)
    (conn : ∀ r, rotConn G (rotSet S r)) : IsSearchTree G S := by
  classical
  refine ⟨ht, fun r => ?_⟩
  let H := DeletedSubtree G S r
  let lift (c : {z // Child S r z}) : {v // Descendant S r v ∧ v ≠ r} :=
    ⟨c.val, rotStrict c.2 .refl⟩
  let f (c : {z // Child S r z}) := H.connectedComponentMk (lift c)
  have iff' (c : {z // Child S r z}) (w : {v // Descendant S r v ∧ v ≠ r}) :
      H.connectedComponentMk w = f c ↔ Descendant S c.val w.val := by
    change H.connectedComponentMk w = H.connectedComponentMk (lift c) ↔ _
    rw [SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro h
      apply rotProp h.symm (fun t => Descendant S c.val t.val) _ .refl
      intro i j hi e
      rcases cmp i.val j.val e with ij | ji
      · exact hi.trans ij
      rcases rotChain hi ji with h | h
      · exact h
      rcases rotLast.mp h with eq | ⟨_, h'⟩
      · rw [eq]; exact .refl
      · rw [c.property.2] at h'
        exact False.elim (j.property.2 (rotAnti h' j.property.1))
    · intro hw
      let Q (z : Fin n) := ∃ hz : Descendant S r z ∧ z ≠ r, H.Reachable (lift c) ⟨z, hz⟩
      obtain ⟨hz, h⟩ := conn c.val Q (by
        rintro i j _ hj ⟨hi, hr⟩ e
        exact ⟨rotStrict c.2 hj, hr.trans (SimpleGraph.Adj.reachable (G := H) (v := ⟨j, _⟩) e)⟩)
        c.val w.val .refl hw ⟨(lift c).property, .rfl⟩
      exact h.symm
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact rotAnti ((iff' i (lift j)).1 h.symm) ((iff' j (lift i)).1 h)
  have surj : Function.Surjective f := by
    intro C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ w =>
      obtain ⟨c, hc, hw⟩ := rotFirst w.property.1 w.property.2
      exact ⟨⟨c, hc⟩, ((iff' ⟨c, hc⟩ w).2 hw).symm⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, iff'⟩

noncomputable section

private def rotMoved (G : SimpleGraph (Fin n)) (S : RootedTree n) (p v c : Fin n) :=
  Child S v c ∧ ∃ z, Descendant S c z ∧ G.Adj p z

open Classical in
private def rotParent (S : RootedTree n) (p v : Fin n) (M : Fin n → Prop) (w : Fin n) :=
  if w = v then (if p = S.root then v else S.parent p)
  else if w = p then v else if M w then p else S.parent w

private def rotDepth {r : Fin n} {P : Fin n → Fin n} {k : Fin n → ℕ}
    (lt : ∀ x, x ≠ r → k (P x) < k x) (x : Fin n) : ℕ :=
  if h : x = r then 1 else rotDepth lt (P x) + 1
termination_by k x
decreasing_by exact lt x h

private def rotTree {p v : Fin n} (hv : Child S p v) (M : Fin n → Prop)
    (hm : ∀ c, M c → Child S v c) : RootedTree n := by
  classical
  let r := if p = S.root then v else S.root
  let P := rotParent S p v M
  -- Give the promoted vertex a rank strictly between its old grandparent and its old parent.
  -- This rank proves termination; the depth itself is the distance to the new root plus one.
  let k (x : Fin n) := if x = v then 2 * S.depth p else 2 * S.depth x + 1
  have dv := rotStep hv
  have vp : v ≠ p := by rintro rfl; omega
  have lt (x) (hx : x ≠ r) : k (P x) < k x := by
    by_cases h : x = v
    · subst x
      have hp : p ≠ S.root := by intro e; simp [r, e] at hx
      have dg := S.parent_depth p hp
      have hgv : S.parent p ≠ v := by rintro he; rw [he] at dg; omega
      simp [k, P, rotParent, hp, hgv]; omega
    by_cases hp : x = p
    · subst x; simp [k, P, rotParent, h]
    by_cases hM : M x
    · have dc := rotStep (hm x hM)
      simp only [k, P, rotParent, ite_eq_right h, ite_eq_right hp, ite_eq_left hM,
        ite_eq_right vp.symm]; omega
    have hroot : x ≠ S.root := by
      dsimp [r] at hx; split at hx <;> grind only
    have dx := S.parent_depth x hroot
    simp only [k, P, rotParent, ite_eq_right h, ite_eq_right hp, ite_eq_right hM]
    split <;> grind only
  refine ⟨r, P, rotDepth lt, ?_, ?_, ?_⟩
  · by_cases hp : p = S.root
    · simp [r, P, rotParent, hp]
    · have notM : ¬M S.root := fun h => (hm _ h).1 rfl
      simp [r, P, rotParent, hp, Ne.symm hp, hv.1.symm, notM, S.root_parent]
  · rw [rotDepth]; simp
  · intro x h; rw [rotDepth]; simp [h]

/-- Only two descendant sets change: `v` takes the old subtree of `p`, and `p` keeps
its part outside `v` together with the subtrees of transferred children. -/
private def rotRow (S : RootedTree n) (p v : Fin n) (M : Fin n → Prop) (a x : Fin n) : Prop :=
  if a = v then Descendant S p x
  else if a = p then (Descendant S p x ∧ ¬Descendant S v x) ∨ ∃ c, M c ∧ Descendant S c x
  else Descendant S a x

private theorem rotRows {p v : Fin n} (hv : Child S p v) (M : Fin n → Prop)
    (hm : ∀ c, M c → Child S v c) (a w : Fin n) :
    Descendant (rotTree hv M hm) a w ↔ rotRow S p v M a w := by
  classical
  let T := rotTree hv M hm
  let B := rotRow S p v M
  change Descendant T a w ↔ B a w
  have dep := rotStep hv
  have vp : v ≠ p := by rintro rfl; omega
  have pv : Descendant S p v := .single hv
  have nv : ¬Descendant S v p := fun h => vp (rotAnti h pv)
  have nm (c) (hc : M c) : ¬Descendant S c v := by
    have d := rotStep (hm _ hc); intro h; have := rotUp h; omega
  have fp (a) : Descendant S a v ↔ a = v ∨ Descendant S a p := by
    rw [rotLast]; simp [hv.1, hv.2]
  have bv (a) : B a v ↔ a = v ∨ (a ≠ p ∧ Descendant S a p) := by
    simp only [B, rotRow]; split_ifs <;> grind only [Relation.ReflTransGen.refl]
  have bp (a) : B a p ↔ a = p ∨ B a v := by
    rw [bv]; simp only [B, rotRow]; split_ifs <;> grind only [Relation.ReflTransGen.refl]
  have zero (b) : Descendant S b S.root ↔ b = S.root := by
    rw [rotLast]; simp
  have reg (x) (xv : x ≠ v) (xp : x ≠ p) (xm : ¬M x) (xr : x ≠ S.root) :
      B a x ↔ a = x ∨ B a (S.parent x) := by
    have dd (i) : Descendant S i x ↔ i = x ∨ Descendant S i (S.parent x) := by
      rw [rotLast]; simp [xr]
    simp only [B, rotRow]; split_ifs <;> grind only
  -- Verify the same last-edge recursion as descendancy, now for the new parent map.
  have rec' (x) : B a x ↔ a = x ∨ (x ≠ T.root ∧ B a (T.parent x)) := by
    change B a x ↔ a = x ∨ (x ≠ (if p = S.root then v else S.root) ∧ B a (rotParent S p v M x))
    by_cases xv : x = v
    · subst x; rw [bv]; simp only [rotParent, ite_true, eq_self]
      by_cases hp : p = S.root
      · simp [hp, zero]
      · simp only [ite_eq_right hp, ne_eq, hv.1, not_false_eq_true, true_and]
        have dg := S.parent_depth p hp
        have notp : ¬Descendant S p (S.parent p) := by intro h; have := rotUp h; omega
        have nom (c) (h : M c) : ¬Descendant S c (S.parent p) := by
          have := rotStep (hm _ h); intro hh; have := rotUp hh; omega
        have dd (i) : Descendant S i p ↔ i = p ∨ Descendant S i (S.parent p) := by
          rw [rotLast]; simp [hp]
        simp only [B, rotRow]; split_ifs <;> grind only
    by_cases xp : x = p
    · subst x; rw [bp]; simp only [rotParent, ite_eq_right xv, ite_true, eq_self]; split <;> grind
    by_cases xm : M x
    · have hx := hm _ xm
      have d (i) : Descendant S i x ↔ i = x ∨ Descendant S i v := by
        rw [rotLast]; simp [hx.1, hx.2]
      have dpx := pv.tail hx
      simp only [rotParent, ite_eq_right xv, ite_eq_right xp, ite_eq_left xm]; rw [bp, bv]
      have nr : x ≠ (if p = S.root then v else S.root) := by split <;> grind only
      simp only [B, rotRow]; split_ifs <;> grind only [Relation.ReflTransGen.refl]
    simp only [rotParent, ite_eq_right xv, ite_eq_right xp, ite_eq_right xm]
    by_cases xr : x = S.root
    · subst x
      simp only [ite_eq_right (Ne.symm xp), ne_self_iff_false, false_and, or_false, B, rotRow]
      split_ifs <;> grind only
    · have nr : x ≠ (if p = S.root then v else S.root) := by split <;> assumption
      exact (reg x xv xp xm xr).trans (or_congr_right ⟨fun h => ⟨nr, h⟩, And.right⟩)
  suffices main : ∀ w, Descendant T a w ↔ B a w from main w
  intro w
  induction w using (measure T.depth).wf.induction with
  | h w ih =>
    rw [rotLast, rec' w]; by_cases he : w = T.root
    · simp [he]
    · have smaller : T.depth (T.parent w) < T.depth w := by have := T.parent_depth w he; omega
      rw [ih (T.parent w) smaller]

end
end RotationProof

open RotationProof in
/-- **A rotation exists at every nonroot vertex of a search tree.** Promoting the vertex
over its parent yields another valid search tree on the same graph. A child branch of the
promoted vertex transfers to the old parent exactly when it contains a neighbor of that
parent. At most one such branch can occur: two neighbors in the connected promoted subtree
would give a cycle through the old parent in the underlying tree.

Source: Bose et al., [§2, Definition 2 and Observation 1, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for the rotation and its validity. -/
theorem rotation_exists {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n)
    (hv : v ≠ S.val.root) : ∃ T, Rotates G S T v := by
  classical
  let s := S.val
  let p := s.parent v
  have h : Child s p v := ⟨hv, rfl⟩
  have vp := (rotStrict h (.refl : Descendant s v v)).2
  let M := rotMoved G s p v
  have hm (c) (hc : M c) : Child s v c := hc.1
  let T := rotTree h M hm
  have row (a x) : Descendant T a x ↔ rotRow s p v M a x := rotRows h M hm a x
  have pv : Descendant s p v := .single h
  have vrow (x) : Descendant T v x ↔ Descendant s p x := by simp [row, rotRow]
  have prow (x) : Descendant T p x ↔ (Descendant s p x ∧ ¬Descendant s v x) ∨
      ∃ c, M c ∧ Descendant s c x := by simp [row, rotRow, vp.symm]
  have unchanged (a x) (av : a ≠ v) (ap : a ≠ p) : Descendant T a x ↔ Descendant s a x := by
    simp [row, rotRow, av, ap]
  have orient (a b) (e : G.Adj a b) (ab : Descendant s a b) :
      Descendant T a b ∨ Descendant T b a := by
    by_cases av : a = v
    · subst a; exact Or.inl ((vrow b).2 (pv.trans ab))
    by_cases ap : a = p
    · subst a
      by_cases bv : b = v
      · subst b; exact Or.inr ((vrow p).2 .refl)
      apply Or.inl; apply (prow b).2
      by_cases vb : Descendant s v b
      · obtain ⟨c, hc, hb⟩ := rotFirst vb bv
        exact Or.inr ⟨c, ⟨hc, b, hb, e⟩, hb⟩
      · exact Or.inl ⟨ab, vb⟩
    exact Or.inl ((unchanged _ _ av ap).2 ab)
  have cmp (a b) (e : G.Adj a b) : Descendant T a b ∨ Descendant T b a := by
    by_cases ab : Descendant s a b
    · exact orient a b e ab
    · exact (orient b a e.symm (rotEscape S.property (.refl : Descendant s a a) ab e)).symm
  -- Each strict descendant of the new `p` lies in a whole old branch joined to `p`
  -- by a graph edge. The connectivity argument does not need to count transferred branches.
  have cover (x) (hx : Descendant T p x) (xp : x ≠ p) :
      ∃ c, Descendant s c x ∧ (∀ z, Descendant s c z → Descendant T p z) ∧
        ∃ z, Descendant s c z ∧ G.Adj p z := by
    rcases (prow _).1 hx with ⟨px, nvx⟩ | ⟨c, hc, cx⟩
    · obtain ⟨c, hc, cx⟩ := rotFirst px xp
      refine ⟨c, cx, ?_, rotLink S.property hc⟩
      intro z cz; apply (prow _).2; left
      refine ⟨(rotStrict hc cz).1, ?_⟩
      intro vz
      rcases rotChain vz cz with vc | cv
      · exact nvx (vc.trans cx)
      · rcases rotLast.mp cv with eq | ⟨_, cp⟩
        · exact nvx (eq ▸ cx)
        · change Descendant s c p at cp
          exact (rotStrict hc cp).2 rfl
    · exact ⟨c, cx, fun z cz => (prow _).2 (.inr ⟨c, hc, cz⟩), hc.2⟩
  have hub (Q : Fin n → Prop)
      (step : ∀ i j, Descendant T p i → Descendant T p j → Q i → G.Adj i j → Q j)
      (hp : Q p) (x) (hx : Descendant T p x) : Q x := by
    by_cases xp : x = p
    · simpa [xp] using hp
    obtain ⟨c, cx, inc, z, cz, e⟩ := cover x hx xp
    exact rotOldConn S.property c Q (fun i j hi hj => step i j (inc i hi) (inc j hj)) z x cz cx
      (step p z .refl (inc z cz) hp e)
  have conn (a) : rotConn G (rotSet T a) := by
    by_cases av : a = v
    · subst a
      have eq : rotSet T v = rotSet s p := Set.ext (fun x => vrow x)
      rw [eq]; exact rotOldConn S.property p
    by_cases ap : a = p
    · subst a
      intro Q step x y hx hy hQ
      apply hub Q step _ y hy
      by_contra hnp
      exact (hub (fun z => ¬Q z) (fun i j hi hj hni e hqj => hni (step j i hj hi hqj e.symm))
        hnp x hx) hQ
    have eq : rotSet T a = rotSet s a := Set.ext (fun x => unchanged a x av ap)
    rw [eq]; exact rotOldConn S.property a
  refine ⟨⟨T, rotSearch S.property.1 cmp conn⟩, hv, rfl, ?_⟩
  intro w
  change rotParent s p v M w = _
  dsimp only [rotParent, M, rotMoved, s, p]
  split_ifs <;> grind only

end Cslib.Algorithms.Lean.SearchTreesOnTrees
