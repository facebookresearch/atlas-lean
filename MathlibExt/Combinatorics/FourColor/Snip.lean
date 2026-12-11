/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/snip.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier

`boot/path.v` (math-comp/math-comp):
Copyright (c) 2006-2016 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier and the Mathematical Components team
-/

module

public import MathlibExt.Combinatorics.FourColor.Geometry
public import MathlibExt.Combinatorics.FourColor.Jordan
public import MathlibExt.Combinatorics.FourColor.Patch

/-!
# Snipping a planar hypermap along a ring

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`snip.v`).

Given a planar hypermap `G` and a ring `r` (a face-simple `rlink` cycle), the darts reachable
from `r` by a contour that starts with an inverse node step and does not cross `r` form a disk
`diskN r`, closed under `node`. Because `G` has the Jordan property, the darts of the disk off
`r` are closed under `edge`, and the darts of the disk off the face band of `r` are closed under
`face`. Cutting `G` along `r` yields the disk map `snipDisk` and the remainder map `snipRem`.

## Main definitions

* `Hypermap.dlink`, `Hypermap.dconnect`, `Hypermap.diskN`, `Hypermap.diskE`, `Hypermap.diskF`,
  `Hypermap.diskFC`.

## References

* math-comp/fourcolor, `theories/proof/snip.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

/-! ### Paths as lists -/

section ListPaths

variable {α : Type*} {R : α → α → Prop}

/-- Removing loops from a chain (math-comp's `shortenP`, `path.v`). -/
lemma chain_shorten : ∀ (l : List α) (x : α), List.IsChain R (x :: l) →
    ∃ l' : List α, (x :: l').Nodup ∧ List.IsChain R (x :: l') ∧
      (x :: l').getLast (List.cons_ne_nil _ _) = (x :: l).getLast (List.cons_ne_nil _ _) ∧
      ∀ a ∈ l', a ∈ l
  | [], x, _ => ⟨[], List.nodup_singleton x, List.IsChain.singleton x, rfl, by simp⟩
  | y :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨l', hnd, hch, hlast, hsub⟩ := chain_shorten l y h.2
    by_cases hx : x ∈ y :: l'
    · obtain ⟨u, v, huv⟩ := List.append_of_mem hx
      refine ⟨v, ?_, ?_, ?_, ?_⟩
      · rw [huv] at hnd
        exact (List.nodup_append.mp hnd).2.1
      · rw [huv] at hch
        exact (List.isChain_append.mp hch).2.1
      · rw [List.getLast_cons_cons, ← hlast]
        conv_rhs => rw [List.getLast_congr _ (by simp) huv]
        cases v with
        | nil => simp
        | cons a v => simp
      · intro a ha
        have : a ∈ y :: l' := by rw [huv]; simp [ha]
        rcases List.mem_cons.mp this with h' | h'
        · exact h' ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a h')
    · refine ⟨y :: l', List.nodup_cons.mpr ⟨hx, hnd⟩, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨h.1, hch⟩
      · rw [List.getLast_cons_cons, List.getLast_cons_cons, hlast]
      · intro a ha
        rcases List.mem_cons.mp ha with h' | h'
        · exact h' ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a h')

/-- Gluing two chains at a common point. -/
lemma chain_glue {a b : α} {l₁ l₂ : List α} (h₁ : List.IsChain R (a :: l₁))
    (hb : (a :: l₁).getLast (List.cons_ne_nil _ _) = b) (h₂ : List.IsChain R (b :: l₂)) :
    List.IsChain R (a :: (l₁ ++ l₂)) := by
  cases l₂ with
  | nil => simpa using h₁
  | cons c l₂ =>
    rw [List.isChain_cons_cons] at h₂
    rw [← List.cons_append]
    refine List.IsChain.append h₁ h₂.2 ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_def,
      Option.some_inj] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hy
    rw [← hx, ← hy, hb]
    exact h₂.1

/-- The last step of a chain ending with `a`. -/
lemma chain_getLast_rel {a : α} {l : List α} (h : List.IsChain R (l ++ [a])) (hl : l ≠ []) :
    R (l.getLast hl) a := by
  obtain ⟨-, -, h3⟩ := List.isChain_append.mp h
  exact h3 _ (by simp [List.getLast?_eq_some_getLast hl]) _ (by simp)

/-- The last exit of a chain from a set: if a chain starts in `S` and ends outside it, some
step leaves `S` for good. -/
lemma chain_last_exit (S : α → Prop) : ∀ (l : List α) (a : α), List.IsChain R (a :: l) → S a →
    ¬ S ((a :: l).getLast (List.cons_ne_nil _ _)) →
    ∃ w w' p, S w ∧ R w w' ∧ List.IsChain R (w' :: p) ∧
      (w' :: p).getLast (List.cons_ne_nil _ _) = (a :: l).getLast (List.cons_ne_nil _ _) ∧
      ∀ v ∈ w' :: p, ¬ S v
  | [], a, _, ha, hl => absurd ha hl
  | b :: l, a, h, ha, hl => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons_cons] at hl ⊢
    by_cases hS : ∃ v ∈ b :: l, S v
    · -- re-enter `S` later: use the last point of `b :: l` in `S`
      by_cases hb : S b
      · exact chain_last_exit S l b h.2 hb hl
      · obtain ⟨v, hv, hSv⟩ := hS
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hSv hb
        obtain ⟨u, t, hut⟩ := List.append_of_mem hv'
        have hch : List.IsChain R (v :: t) := by
          have := h.2
          rw [hut, ← List.cons_append] at this
          exact (List.isChain_append.mp this).2.1
        have hlast : (v :: t).getLast (List.cons_ne_nil _ _) =
            (b :: l).getLast (List.cons_ne_nil _ _) := by
          rw [List.getLast_congr _ (by simp) (show b :: l = (b :: u) ++ (v :: t) by rw [hut]; rfl)]
          rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        obtain ⟨w, w', p, h1, h2, h3, h4, h5⟩ := chain_last_exit S t v hch hSv
          (by rw [hlast]; exact hl)
        exact ⟨w, w', p, h1, h2, h3, h4.trans hlast, h5⟩
    · push Not at hS
      exact ⟨a, b, l, ha, h.1, h.2, rfl, hS⟩
termination_by l => l.length
decreasing_by
  all_goals simp_wf
  first
    | omega
    | (have := congrArg List.length hut; simp at this; omega)

/-- Every element of a chain but the last has a successor in it. -/
lemma chain_succ_mem : ∀ (l : List α) (a : α), List.IsChain R (a :: l) →
    ∀ w ∈ a :: l, w = (a :: l).getLast (List.cons_ne_nil _ _) ∨ ∃ w' ∈ a :: l, R w w'
  | [], a, _, w, hw => Or.inl (by simpa using hw)
  | b :: l, a, h, w, hw => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Or.inr ⟨b, by simp, h.1⟩
    · rcases chain_succ_mem l b h.2 w hw' with h' | ⟨w', hw'', h'⟩
      · left
        rw [List.getLast_cons_cons]
        exact h'
      · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw'', h'⟩

/-- Splitting a list `a :: l` just after an element `y`. -/
lemma split_after_mem {a y : α} {l : List α} (hy : y ∈ a :: l) :
    ∃ c l', a :: l = (a :: c) ++ l' ∧ (a :: c).getLast (List.cons_ne_nil _ _) = y := by
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact ⟨[], l, rfl, rfl⟩
  · obtain ⟨u, v, rfl⟩ := List.append_of_mem hy'
    exact ⟨u ++ [y], v, by simp, by simp⟩

/-- The last element of a glued chain. -/
lemma getLast_cons_append {a b : α} {l₁ l₂ : List α}
    (hb : (a :: l₁).getLast (List.cons_ne_nil _ _) = b) :
    (a :: (l₁ ++ l₂)).getLast (List.cons_ne_nil _ _) =
      (b :: l₂).getLast (List.cons_ne_nil _ _) := by
  cases l₂ with
  | nil => simpa using hb
  | cons c l₂ =>
    have e : a :: (l₁ ++ c :: l₂) = (a :: l₁) ++ (c :: l₂) := rfl
    rw [List.getLast_congr _ (by simp) e, List.getLast_append_of_ne_nil _ (by simp),
      List.getLast_cons_cons]

end ListPaths

namespace Hypermap

variable (G : Hypermap) (r : List G.Dart)

section FacePaths

variable {G}

/-- The darts of a face path lie in the face of its first dart. -/
lemma face_path_cface : ∀ (u : G.Dart) (q : List G.Dart),
    List.IsChain (fun a b => G.face a = b) (u :: q) → ∀ w ∈ u :: q, G.cface u w
  | u, [], _, w, hw => by
    rw [List.mem_singleton] at hw
    subst hw
    exact Equiv.Perm.SameCycle.refl _ _
  | u, b :: q, h, w, hw => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact Equiv.Perm.SameCycle.refl _ _
    · have hub : G.cface u b := by
        rw [← h.1]
        exact (Equiv.Perm.SameCycle.refl _ _).apply_right
      exact hub.trans (face_path_cface b q h.2 w hw')

/-- Two darts of one face are joined by a duplicate-free face path. -/
lemma exists_face_path {u v : G.Dart} (h : G.cface u v) :
    ∃ q, List.IsChain (fun a b => G.face a = b) (u :: q) ∧
      (u :: q).getLast (List.cons_ne_nil _ _) = v ∧ (u :: q).Nodup := by
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  subst hn
  clear h
  have hrt : Relation.ReflTransGen (fun a b => G.face a = b) u ((G.facePerm ^ n) u) := by
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      refine ih.tail ?_
      rw [pow_succ', Equiv.Perm.mul_apply]
      rfl
  obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hrt
  obtain ⟨l', hnd, hch, hlast', -⟩ := chain_shorten l u hl
  exact ⟨l', hch, hlast'.trans hlast, hnd⟩

/-- A face path closing up on itself covers the whole face of its first dart. -/
lemma face_path_cover {u : G.Dart} {q : List G.Dart}
    (hq : List.IsChain (fun a b => G.face a = b) (u :: q))
    (hc : G.face ((u :: q).getLast (List.cons_ne_nil _ _)) = u) :
    ∀ w, G.cface u w → w ∈ u :: q := by
  have hcl : ∀ w ∈ u :: q, G.face w ∈ u :: q := by
    intro w hw
    rcases chain_succ_mem q u hq w hw with h | ⟨w', hw', h⟩
    · rw [h, hc]
      exact List.mem_cons_self
    · rw [h]
      exact hw'
  intro w hw
  obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hw
  induction n with
  | zero => exact List.mem_cons_self
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hcl _ (ih ((Equiv.Perm.SameCycle.refl _ _).pow_right))

end FacePaths

/-- `dlink r x y`: a contour link out of a dart off `r`, `x ∉ r ∧ clink x y`. -/
def dlink (x y : G.Dart) : Prop := x ∉ r ∧ G.clink x y

/-- `dconnect r x y`: there is a `dlink r` path from `node⁻¹ y` to `x`. -/
def dconnect (x y : G.Dart) : Prop :=
  Relation.ReflTransGen (G.dlink r) (G.nodePerm.symm y) x

/-- The disk delimited by `r`: the darts `x` with `dconnect r x y` for some `y ∈ r`. -/
def diskN (x : G.Dart) : Prop := ∃ y ∈ r, G.dconnect r x y

/-- The edge interior of the disk: `diskN r x ∧ x ∉ r`. -/
def diskE (x : G.Dart) : Prop := G.diskN r x ∧ x ∉ r

/-- The face interior of the disk: `diskN r x ∧ ¬ fband r x`. -/
def diskF (x : G.Dart) : Prop := G.diskN r x ∧ ¬ G.fband r x

/-- The darts strictly outside the face closure of the disk: `¬ diskN r x ∧ ¬ fband r x`. -/
def diskFC (x : G.Dart) : Prop := ¬ G.diskN r x ∧ ¬ G.fband r x

/-- Gonthier's `rclink`: from a dart of `r` step to the face of its edge, from any other dart
step along its face: `face (if x ∈ r then edge x else x) = y`. -/
def rclink (x y : G.Dart) : Prop := G.face (if x ∈ r then G.edge x else x) = y

variable {G r}

/-- The disk of `r` is closed under inverse node steps: it contains `node⁻¹ x` whenever it contains
`x`. -/
lemma diskN_node_symm {x : G.Dart} (hx : G.diskN r x) : G.diskN r (G.nodePerm.symm x) := by
  by_cases hrx : x ∈ r
  · exact ⟨x, hrx, Relation.ReflTransGen.refl⟩
  · obtain ⟨y, hy, h⟩ := hx
    refine ⟨y, hy, h.tail ⟨hrx, Or.inl ?_⟩⟩
    exact (Equiv.apply_symm_apply G.nodePerm x).symm

/-- Rotating a ring to start at a given dart. -/
lemma ring_rotate (hr : G.SCycle G.rlink r) {y : G.Dart} (hy : y ∈ r) :
    ∃ r1 : List G.Dart, (∀ t, t ∈ y :: r1 ↔ t ∈ r) ∧
      List.IsChain G.rlink (y :: r1 ++ [y]) ∧ G.Simple (y :: r1) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hy
  refine ⟨l₂ ++ l₁, fun t => by simp; tauto, ?_, ?_⟩
  · have h := (cyclePath_iff_cycle_chain _ _).mp hr.1
    rw [Cycle.coe_eq_coe.mpr (List.isRotated_append (l := l₁) (l' := y :: l₂))] at h
    exact (cyclePath_iff_cycle_chain _ (y :: (l₂ ++ l₁))).mpr h
  · exact hr.2.perm (List.perm_append_comm (l₁ := l₁) (l₂ := y :: l₂))
      fun {a b} hab h' => hab h'.symm

/-- A duplicate-free face path meeting `r` at most in its last dart is an `rclink` path. -/
lemma rclink_of_face_path : ∀ (a : G.Dart) (l : List G.Dart),
    List.IsChain (fun u v => G.face u = v) (a :: l) → (a :: l).Nodup →
    (∀ w ∈ a :: l, w ∈ r → w = (a :: l).getLast (List.cons_ne_nil _ _)) →
    List.IsChain (G.rclink r) (a :: l)
  | a, [], _, _, _ => List.IsChain.singleton a
  | a, b :: l, h, hnd, hw => by
    rw [List.isChain_cons_cons] at h ⊢
    have hnd' := List.nodup_cons.mp hnd
    refine ⟨?_, rclink_of_face_path b l h.2 hnd'.2 fun w hw' hwr => ?_⟩
    · have har : a ∉ r := by
        intro har
        have := hw a List.mem_cons_self har
        rw [List.getLast_cons_cons] at this
        have hm := List.getLast_mem (List.cons_ne_nil b l)
        rw [← this] at hm
        exact hnd'.1 hm
      unfold rclink
      rw [ite_eq_right har]
      exact h.1
    · have := hw w (List.mem_cons_of_mem _ hw') hwr
      rwa [List.getLast_cons_cons] at this

/-- The face arcs between consecutive darts of a ring segment (Gonthier's `c2` in the proof of
`diskE_edge`). -/
lemma ring_arcs (hsc : ∀ a ∈ r, ∀ b ∈ r, G.cface a b → a = b) :
    ∀ (r1 : List G.Dart) (y : G.Dart), List.IsChain G.rlink (y :: r1) →
    (∀ t ∈ y :: r1, t ∈ r) → (y :: r1).Nodup →
    ∃ c2, List.IsChain (G.rclink r) (y :: c2) ∧ c2.Nodup ∧
      (y :: c2).getLast (List.cons_ne_nil _ _) = (y :: r1).getLast (List.cons_ne_nil _ _) ∧
      (∀ t ∈ r1, t ∈ c2) ∧ ∀ t ∈ c2, ∃ s ∈ r1, G.cface t s
  | [], y, _, _, _ => ⟨[], List.IsChain.singleton y, List.nodup_nil, rfl, by simp, by simp⟩
  | z1 :: r1', y, hch, hsub, hnd => by
    rw [List.isChain_cons_cons] at hch
    have hyr : y ∈ r := hsub y List.mem_cons_self
    have hz1r : z1 ∈ r := hsub z1 (by simp)
    have hf : G.cface (G.face (G.edge y)) z1 := by
      have := hch.1
      unfold rlink at this
      unfold cface at this ⊢
      exact Equiv.Perm.sameCycle_apply_left.mpr this
    obtain ⟨c1, hc1, hl1, hn1⟩ := exists_face_path hf
    obtain ⟨c2', hc2, hn2, hl2, hs2, hf2⟩ := ring_arcs hsc r1' z1 hch.2
      (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) (List.nodup_cons.mp hnd).2
    have hz1r1' : z1 ∉ r1' := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hin1 : ∀ t ∈ G.face (G.edge y) :: c1, G.cface t z1 := fun t ht =>
      (face_path_cface _ _ hc1 t ht).symm.trans hf
    refine ⟨(G.face (G.edge y) :: c1) ++ c2', ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.cons_append, List.isChain_cons_cons]
      refine ⟨by unfold rclink; rw [ite_eq_left hyr], chain_glue ?_ hl1 hc2⟩
      refine rclink_of_face_path _ _ hc1 hn1 fun w hw hwr => ?_
      rw [hl1]
      exact hsc w hwr z1 hz1r (hin1 w hw)
    · refine List.nodup_append.mpr ⟨hn1, hn2, fun a ha b hb hab => ?_⟩
      subst hab
      obtain ⟨s', hs', hcs⟩ := hf2 a hb
      have : z1 = s' := hsc z1 hz1r s' (hsub s' (by simp [hs'])) ((hin1 a ha).symm.trans hcs)
      exact hz1r1' (this ▸ hs')
    · rw [List.cons_append, List.getLast_cons_cons, getLast_cons_append hl1, hl2,
        List.getLast_cons_cons]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · rw [← hl1]
        exact List.mem_append_left _ (List.getLast_mem _)
      · exact List.mem_append_right _ (hs2 t ht')
    · intro t ht
      rcases List.mem_append.mp ht with ht' | ht'
      · exact ⟨z1, List.mem_cons_self, hin1 t ht'⟩
      · obtain ⟨s', hs', hcs⟩ := hf2 t ht'
        exact ⟨s', List.mem_cons_of_mem _ hs', hcs⟩

/-- Gonthier's `diskN_node`: the disk is closed under `node`. -/
lemma diskN_node (x : G.Dart) : G.diskN r (G.node x) ↔ G.diskN r x := by
  have h := apply_mem_iff_of_closed G.nodePerm.symm (P := G.diskN r)
    (fun x hx => diskN_node_symm hx) (G.node x)
  rw [← h, nodePerm_symm_apply, face_edge_node]

/-- The darts of `r` lie in its disk. -/
lemma mem_diskN_of_mem {x : G.Dart} (hx : x ∈ r) : G.diskN r x := by
  have h := (diskN_node (G.nodePerm.symm x)).mpr ⟨x, hx, Relation.ReflTransGen.refl⟩
  rwa [nodePerm_symm_apply, node_face_edge] at h

/-- Gonthier's `diskN_E`: the disk of `r` consists of the darts of `r` and the edge interior of the
disk. -/
lemma diskN_iff (x : G.Dart) : G.diskN r x ↔ x ∈ r ∨ G.diskE r x := by
  constructor
  · intro h
    by_cases hx : x ∈ r
    · exact Or.inl hx
    · exact Or.inr ⟨h, hx⟩
  · rintro (h | h)
    · exact mem_diskN_of_mem h
    · exact h.1

/-- The face interior of the disk of `r` is closed under `face`. -/
lemma diskF_face_of {x : G.Dart} (hx : G.diskF r x) : G.diskF r (G.face x) := by
  obtain ⟨⟨y, hy, h⟩, hF⟩ := hx
  refine ⟨⟨y, hy, h.tail ⟨fun hr => hF (fband_of_mem hr), Or.inr rfl⟩⟩, ?_⟩
  rwa [fband_face]

/-- Gonthier's `diskF_face`: the face interior of the disk is closed under `face`. -/
lemma diskF_face (x : G.Dart) : G.diskF r (G.face x) ↔ G.diskF r x :=
  apply_mem_iff_of_closed G.facePerm (P := G.diskF r) (fun _ hx => diskF_face_of hx) x

/-- Gonthier's `diskFC_face`: the set of darts strictly outside the face closure of the disk of `r`
is closed under `face` and its inverse. -/
lemma diskFC_face (x : G.Dart) : G.diskFC r (G.face x) ↔ G.diskFC r x := by
  unfold diskFC
  rw [fband_face]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((diskF_face x).mpr ⟨h, h2⟩).1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => h1 ((diskF_face x).mp ⟨h, by rwa [fband_face]⟩).1, h2⟩

/-- The key step of Gonthier's `diskE_edge`: for a dart `x` of the disk off the ring, some dart
`x'` of the disk reaches `edge x` by a face path avoiding the ring. -/
lemma diskE_edge_aux (hpl : G.Planar) (hr : G.SCycle G.rlink r) {x : G.Dart}
    (hrx : x ∉ r) (hx : G.diskN r x) :
    ∃ x', G.diskN r x' ∧ ∃ p, List.IsChain (fun a b => G.face a = b) (x' :: p) ∧
      (x' :: p).getLast (List.cons_ne_nil _ _) = G.edge x ∧ ∀ w ∈ x' :: p, w ∉ r := by
  classical
  have hsc : ∀ a ∈ r, ∀ b ∈ r, G.cface a b → a = b := fun a ha b hb h =>
    hr.2.eq_of_cface ha hb h
  set x' := G.face (G.edge x) with hx'_def
  have hx'x : G.node x' = x := G.node_face_edge x
  have hdx' : G.diskN r x' := (diskN_node x').mp (hx'x ▸ hx)
  have hx'e : G.cface x' (G.edge x) := by
    unfold cface
    exact ((Equiv.Perm.SameCycle.refl _ _).apply_right).symm
  obtain ⟨q, hqc, hql, hqn⟩ := exists_face_path hx'e
  have hinF : ∀ w ∈ x' :: q, G.cface x' w := face_path_cface x' q hqc
  have hcover : ∀ w, G.cface x' w → w ∈ x' :: q := face_path_cover hqc (by rw [hql])
  by_cases hq : ∃ y ∈ x' :: q, y ∈ r
  swap
  · push Not at hq
    exact ⟨x', hdx', q, hqc, hql, hq⟩
  obtain ⟨y, hyq, hyr⟩ := hq
  obtain ⟨r1, hRmem, hRcyc, hRsimp⟩ := ring_rotate hr hyr
  have hRch : List.IsChain G.rlink (y :: r1) := (List.isChain_append.mp hRcyc).1
  set z := (y :: r1).getLast (List.cons_ne_nil _ _) with hz_def
  have hzy : G.rlink z y := chain_getLast_rel hRcyc (List.cons_ne_nil _ _)
  have hzr : z ∈ r := (hRmem z).mp (List.getLast_mem _)
  set z' := G.face (G.edge z) with hz'_def
  have hz'y : G.cface z' y := by
    unfold rlink at hzy
    unfold cface at hzy ⊢
    exact Equiv.Perm.sameCycle_apply_left.mpr hzy
  have hFy : G.cface x' y := hinF y hyq
  have hz'q : z' ∈ x' :: q := hcover z' (hFy.trans hz'y.symm)
  have hz'x' : z' ≠ x' := fun e => hrx (by
    have := G.edge_injective (G.face_injective e)
    rw [← this]
    exact hzr)
  have hz'q' : z' ∈ q := by
    rcases List.mem_cons.mp hz'q with h | h
    · exact absurd h hz'x'
    · exact h
  obtain ⟨q1, q2, hq12⟩ := List.append_of_mem hz'q'
  have hfull : x' :: q = (x' :: q1) ++ (z' :: q2) := by rw [hq12]; rfl
  have hndfull : ((x' :: q1) ++ (z' :: q2)).Nodup := hfull ▸ hqn
  have hdisj : ∀ a ∈ x' :: q1, ∀ b ∈ z' :: q2, a ≠ b := fun a ha b hb =>
    (List.nodup_append.mp hndfull).2.2 a ha b hb
  have hchfull : List.IsChain (fun a b => G.face a = b) ((x' :: q1) ++ (z' :: q2)) :=
    hfull ▸ hqc
  have hyq' : y ∈ (x' :: q1) ++ (z' :: q2) := hfull ▸ hyq
  have honly : ∀ w ∈ x' :: q, w ∈ r → w = y := fun w hw hwr =>
    hsc w hwr y hyr ((hinF w hw).symm.trans hFy)
  rcases List.mem_append.mp hyq' with hy1 | hy2
  · -- the ring meets the face before `z'`: start the face path at `z'`
    refine ⟨z', ?_, q2, (List.isChain_append.mp hchfull).2.1, ?_, ?_⟩
    · have : G.node z' = z := G.node_face_edge z
      exact (diskN_node z').mp (this ▸ mem_diskN_of_mem hzr)
    · rw [← hql, List.getLast_congr _ (by simp) hfull,
        List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    · intro w hw hwr
      have hwy := honly w (hfull ▸ List.mem_append_right _ hw) hwr
      exact hdisj y hy1 w hw hwy.symm
  · exfalso
    -- the face arc from `z'` to `y`
    obtain ⟨c1, q2', hc1split, hc1last⟩ := split_after_mem hy2
    have hc1sub : ∀ t ∈ z' :: c1, t ∈ z' :: q2 := fun t ht => by
      rw [hc1split]; exact List.mem_append_left _ ht
    have hc1in : ∀ t ∈ z' :: c1, t ∈ x' :: q := fun t ht => by
      rw [hfull]; exact List.mem_append_right _ (hc1sub t ht)
    have hchq2 : List.IsChain (fun a b => G.face a = b) (z' :: q2) :=
      (List.isChain_append.mp hchfull).2.1
    have hndq2 : (z' :: q2).Nodup := (List.nodup_append.mp hndfull).2.1
    have hchc1 : List.IsChain (fun a b => G.face a = b) (z' :: c1) := by
      rw [hc1split] at hchq2
      exact (List.isChain_append.mp hchq2).1
    have hndc1 : (z' :: c1).Nodup := by
      rw [hc1split] at hndq2
      exact (List.nodup_append.mp hndq2).1
    -- the arcs along the ring from `y` to `z`
    have hRsub : ∀ t ∈ y :: r1, t ∈ r := fun t ht => (hRmem t).mp ht
    obtain ⟨c2, hc2, hn2, hl2, hs2, hf2⟩ := ring_arcs hsc r1 y hRch hRsub hRsimp.nodup
    have hyr1 : y ∉ r1 := (List.nodup_cons.mp hRsimp.nodup).1
    -- darts of `c2` lie off the face of `y`
    have hc2F : ∀ t ∈ c2, ¬ G.cface x' t := fun t ht hFt => by
      obtain ⟨s', hs', hcs⟩ := hf2 t ht
      have : y = s' := hsc y hyr s' (hRsub s' (List.mem_cons_of_mem _ hs'))
        (hFy.symm.trans (hFt.trans hcs))
      exact hyr1 (this ▸ hs')
    set c := c1 ++ c2 with hc_def
    have hchc : List.IsChain (G.rclink r) (z' :: c) := by
      rw [hc_def, ← List.cons_append]
      refine chain_glue ?_ hc1last hc2
      refine rclink_of_face_path z' c1 hchc1 hndc1 fun w hw hwr => ?_
      rw [hc1last]
      exact honly w (hc1in w hw) hwr
    have hlastc : (z' :: c).getLast (List.cons_ne_nil _ _) = z := by
      rw [hc_def, getLast_cons_append hc1last, hl2]
    have hndc : (z' :: c).Nodup := by
      rw [hc_def, ← List.cons_append]
      refine List.nodup_append.mpr ⟨hndc1, hn2, fun a ha b hb hab => ?_⟩
      subst hab
      exact hc2F a hb (hinF a (hc1in a ha))
    have hringc : ∀ t ∈ r, t ∈ z' :: c := fun t ht => by
      rcases List.mem_cons.mp ((hRmem t).mpr ht) with rfl | ht'
      · rw [hc_def, ← List.cons_append, ← hc1last]
        exact List.mem_append_left _ (List.getLast_mem _)
      · rw [hc_def, ← List.cons_append]
        exact List.mem_append_right _ (hs2 t ht')
    have hclosed : ∀ w ∈ z' :: c, ∀ w', G.rclink r w w' → w' ∈ z' :: c := by
      intro w hw w' hww'
      rcases chain_succ_mem c z' hchc w hw with h | ⟨w'', hw'', h⟩
      · rw [hlastc] at h
        subst h
        unfold rclink at hww'
        rw [ite_eq_left hzr] at hww'
        rw [← hww']
        exact List.mem_cons_self
      · unfold rclink at h hww'
        rw [← hww', h]
        exact hw''
    have hcdisj : ∀ t ∈ z' :: c, t ∉ x' :: q1 := by
      intro t ht ht1
      rw [hc_def, ← List.cons_append] at ht
      rcases List.mem_append.mp ht with ht' | ht'
      · exact hdisj t ht1 t (hc1sub t ht') rfl
      · exact hc2F t ht' (hinF t (hfull ▸ List.mem_append_left _ ht1))
    -- a contour from the ring to `x'`, leaving `z' :: c` for good
    obtain ⟨x0, hx0r, hx0⟩ := hx
    obtain ⟨l, hl, hll⟩ := List.exists_isChain_cons_of_relationReflTransGen hx0
    have hext : List.IsChain (G.dlink r) (G.nodePerm.symm x0 :: (l ++ [x'])) :=
      chain_glue hl hll (List.isChain_pair.mpr ⟨hrx, Or.inl hx'x.symm⟩)
    have hstart : G.nodePerm.symm x0 ∈ z' :: c := by
      refine hclosed x0 (hringc x0 hx0r) _ ?_
      unfold rclink
      rw [ite_eq_left hx0r, nodePerm_symm_apply]
    have hendlast : (G.nodePerm.symm x0 :: (l ++ [x'])).getLast (List.cons_ne_nil _ _) = x' := by
      rw [getLast_cons_append hll]
      simp
    obtain ⟨w, x1, p, hw, hwx1, hpch, hplast, hpav⟩ := chain_last_exit (· ∈ z' :: c) _ _ hext
      hstart (by rw [hendlast]; exact fun h => hcdisj x' h List.mem_cons_self)
    rw [hendlast] at hplast
    have hnx1 : G.node x1 ∈ z' :: c := by
      obtain ⟨hwr, hwc⟩ := hwx1
      rcases hwc with h | h
      · rw [← h]; exact hw
      · refine absurd (hclosed w hw x1 ?_) (hpav x1 List.mem_cons_self)
        unfold rclink
        rw [ite_eq_right hwr]
        exact h
    -- the contour `x1 :: p ++ q1` reaching `z'`
    have hq1ch : List.IsChain (fun a b => G.face a = b) (x' :: q1) :=
      (List.isChain_append.mp hchfull).1
    have hclink_of_face : ∀ {l' : List G.Dart} {a : G.Dart},
        List.IsChain (fun a b => G.face a = b) (a :: l') → List.IsChain G.clink (a :: l') :=
      fun h => h.imp fun u v huv => Or.inr huv
    have hc0 : List.IsChain G.clink (x1 :: (p ++ q1)) :=
      chain_glue (hpch.imp fun u v huv => huv.2) hplast (hclink_of_face hq1ch)
    have hc0last : G.clink ((x1 :: (p ++ q1)).getLast (List.cons_ne_nil _ _)) z' := by
      rw [getLast_cons_append hplast]
      right
      have := chain_getLast_rel (l := x' :: q1) (a := z')
        (by
          have h := hchfull
          rw [List.isChain_append] at h ⊢
          refine ⟨h.1, List.IsChain.singleton _, ?_⟩
          intro u hu v hv
          exact h.2.2 u hu v (by simpa using hv))
        (List.cons_ne_nil _ _)
      exact this
    have hc0disj : ∀ t ∈ x1 :: (p ++ q1), t ∉ z' :: c := by
      intro t ht htc
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hpav t List.mem_cons_self htc
      rcases List.mem_append.mp ht' with ht'' | ht''
      · exact hpav t (List.mem_cons_of_mem _ ht'') htc
      · exact hcdisj t htc (List.mem_cons_of_mem _ ht'')
    obtain ⟨c1', hnd1', hch1', hlast1', hsub1'⟩ := chain_shorten (p ++ q1) x1 hc0
    -- the Moebius path
    have hM : G.MoebiusPath (x1 :: (c1' ++ z' :: c)) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← List.cons_append]
        refine List.nodup_append.mpr ⟨hnd1', hndc, fun a ha b hb hab => ?_⟩
        subst hab
        have ha' : a ∈ x1 :: (p ++ q1) := by
          rcases List.mem_cons.mp ha with rfl | ha''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub1' a ha'')
        exact hc0disj a ha' hb
      · rw [← List.cons_append]
        refine List.IsChain.append hch1' (hchc.imp fun u v huv => ?_) ?_
        · unfold rclink at huv
          by_cases hu : u ∈ r
          · rw [ite_eq_left hu] at huv
            left
            rw [← huv, G.node_face_edge]
          · rw [ite_eq_right hu] at huv
            exact Or.inr huv
        · intro u hu v hv
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_def,
            Option.some_inj] at hu
          simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hv
          rw [← hu, ← hv, hlast1']
          exact hc0last
      · have hlastM : (x1 :: (c1' ++ z' :: c)).getLast (List.cons_ne_nil _ _) = z := by
          have e : x1 :: (c1' ++ z' :: c) = (x1 :: c1') ++ (z' :: c) := rfl
          rw [List.getLast_congr _ (by simp) e, List.getLast_append_of_ne_nil _ (by simp),
            hlastc]
        rw [hlastM, nodePerm_symm_apply]
        exact ⟨c1', c, rfl, hnx1⟩
    exact planar_Jordan G hpl _ hM

/-- A face path that starts in the disk of `r` and has no dart in `r` ends in the disk of `r`. -/
lemma diskN_of_face_path : ∀ (p : List G.Dart) (x : G.Dart), G.diskN r x →
    List.IsChain (fun a b => G.face a = b) (x :: p) → (∀ w ∈ x :: p, w ∉ r) →
    G.diskN r ((x :: p).getLast (List.cons_ne_nil _ _))
  | [], _, hx, _, _ => hx
  | b :: p, x, hx, hch, hav => by
    rw [List.isChain_cons_cons] at hch
    rw [List.getLast_cons_cons]
    refine diskN_of_face_path p b ?_ hch.2 fun w hw => hav w (List.mem_cons_of_mem _ hw)
    obtain ⟨y, hy, h⟩ := hx
    exact ⟨y, hy, h.tail ⟨hav x List.mem_cons_self, Or.inr hch.1⟩⟩

/-- In a planar hypermap, the edge interior of the disk of a face-simple `rlink` cycle `r` is closed
under `edge`. -/
lemma diskE_edge_of (hpl : G.Planar) (hr : G.SCycle G.rlink r) {x : G.Dart}
    (hx : G.diskE r x) : G.diskE r (G.edge x) := by
  obtain ⟨x', hx', p, hch, hlast, hav⟩ := diskE_edge_aux hpl hr hx.2 hx.1
  refine ⟨hlast ▸ diskN_of_face_path p x' hx' hch hav, ?_⟩
  rw [← hlast]
  exact hav _ (List.getLast_mem _)

/-- Gonthier's `diskE_edge`: in a planar hypermap the edge interior of the disk of a ring is
closed under `edge`. -/
theorem diskE_edge (hpl : G.Planar) (hr : G.SCycle G.rlink r) (x : G.Dart) :
    G.diskE r (G.edge x) ↔ G.diskE r x :=
  apply_mem_iff_of_closed G.edgePerm (P := G.diskE r) (fun _ hx => diskE_edge_of hpl hr hx) x

/-! ### Cyclic successors in a list -/

/-- A duplicate-free list is a cycle for its successor function `List.next`. -/
lemma cyclePath_next {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) :
    CyclePath (fun a b => ∃ h : a ∈ l, l.next a h = b) l := by
  cases l with
  | nil => trivial
  | cons a l' =>
    change List.IsChain _ ((a :: l') ++ [a])
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    have hi' : i < (a :: l').length := by simp; omega
    have hmem : (a :: l')[i] ∈ a :: l' := List.getElem_mem hi'
    rw [List.getElem_append_left hi']
    refine ⟨hmem, ?_⟩
    rw [List.next_getElem _ hl i hi']
    by_cases h : i + 1 < (a :: l').length
    · rw [List.getElem_append_left h]
      simp only [Nat.mod_eq_of_lt h]
    · have : i + 1 = (a :: l').length := by simp at h ⊢; omega
      simp only [this, Nat.mod_self]
      simp

/-- In a cycle without repetitions every element is related to its successor. -/
lemma cyclePath_rel_next {α : Type*} [DecidableEq α] {R : α → α → Prop} {l : List α}
    (hl : l.Nodup) (hc : CyclePath R l) (a : α) (ha : a ∈ l) : R a (l.next a ha) := by
  cases l with
  | nil => simp at ha
  | cons b l' =>
    change List.IsChain R ((b :: l') ++ [b]) at hc
    rw [List.isChain_iff_getElem] at hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [List.next_getElem _ hl i hi]
    have := hc i (by simp; simp at hi; omega)
    rw [List.getElem_append_left hi] at this
    by_cases h : i + 1 < (b :: l').length
    · rw [List.getElem_append_left h] at this
      convert this using 2
      simp only [Nat.mod_eq_of_lt h]
    · have h' : i + 1 = (b :: l').length := by simp at h hi ⊢; omega
      simp only [h', Nat.mod_self]
      simpa [List.getElem_append_right (le_of_eq h'.symm), h'] using this

/-- The disk of a list depends only on its set of entries. -/
lemma diskN_congr {r' : List G.Dart} (h : ∀ t, t ∈ r ↔ t ∈ r') (x : G.Dart) :
    G.diskN r x ↔ G.diskN r' x := by
  have hd : G.dlink r = G.dlink r' := by
    funext a b'
    simp only [dlink, h]
  unfold diskN dconnect
  simp only [h, hd]

/-- The face band of a list depends only on its set of entries. -/
lemma fband_congr {r' : List G.Dart} (h : ∀ t, t ∈ r ↔ t ∈ r') (x : G.Dart) :
    G.fband r x ↔ G.fband r' x := by
  simp only [fband, h]

/-- Gonthier's `diskN_rot`: disks only depend on the darts of their ring. -/
lemma diskN_rotate (n : ℕ) (x : G.Dart) : G.diskN (r.rotate n) x ↔ G.diskN r x :=
  diskN_congr (fun _ => List.mem_rotate) x

/-- Gonthier's `diskE_rot`: rotating `r` does not change the edge interior of its disk. -/
lemma diskE_rotate (n : ℕ) (x : G.Dart) : G.diskE (r.rotate n) x ↔ G.diskE r x := by
  simp only [diskE, diskN_rotate, List.mem_rotate]

/-- Gonthier's `diskF_rot`: rotating `r` does not change the face interior of its disk. -/
lemma diskF_rotate (n : ℕ) (x : G.Dart) : G.diskF (r.rotate n) x ↔ G.diskF r x := by
  simp only [diskF, diskN_rotate, fband_congr (fun _ => List.mem_rotate (n := n)) x]

/-- Gonthier's `diskFC_rot`: rotating `r` does not change the set of darts strictly outside the face
closure of its disk. -/
lemma diskFC_rotate (n : ℕ) (x : G.Dart) : G.diskFC (r.rotate n) x ↔ G.diskFC r x := by
  simp only [diskFC, diskN_rotate, fband_congr (fun _ => List.mem_rotate (n := n)) x]

/-! ### The disk and remainder maps -/

section SnipMaps

variable (G)
variable (hpl : G.Planar) (hr : G.SCycle G.rlink r)

include hpl hr in
/-- In a planar hypermap with a face-simple `rlink` cycle `r`, the edge function of the disk map
stays in the disk: the disk contains `r.next u` for a dart `u ∈ r` of the disk, and `edge u` for any
other dart `u` of the disk. -/
lemma snipd_edge_mem (u : {x // G.diskN r x}) :
    G.diskN r (if h : (u : G.Dart) ∈ r then r.next u h else G.edge u) := by
  by_cases h : (u : G.Dart) ∈ r
  · simp only [h, ↓reduceDIte]
    exact mem_diskN_of_mem (List.next_mem _ _ _)
  · simp only [h, ↓reduceDIte]
    exact ((diskE_edge hpl hr u).mpr ⟨u.2, h⟩).1

include hpl hr in
/-- In a planar hypermap with a face-simple `rlink` cycle `r`, the face function of the disk map
stays in the disk: the disk contains `face (edge (r.prev u))` for a dart `u ∈ r` of the disk, and
`face u` for any other dart `u` of the disk. -/
lemma snipd_face_mem (u : {x // G.diskN r x}) :
    G.diskN r (if h : (u : G.Dart) ∈ r then G.face (G.edge (r.prev u h)) else G.face u) := by
  by_cases h : (u : G.Dart) ∈ r
  · simp only [h, ↓reduceDIte]
    rw [← diskN_node, G.node_face_edge]
    exact mem_diskN_of_mem (List.prev_mem _ _ _)
  · simp only [h, ↓reduceDIte]
    rw [← diskN_node, diskN_iff]
    right
    rw [← diskE_edge hpl hr, G.edge_node_face]
    exact ⟨u.2, h⟩

/-- Gonthier's `snip_disk`: the darts of the disk `diskN r`, with `edge` following the ring
inside `r`, `node` unchanged, and `face` adjusted on `r`:
`edge u = if u ∈ r then next r u else edge u`,
`face u = if u ∈ r then face (edge (prev r u)) else face u`. -/
noncomputable abbrev snipDisk : Hypermap where
  Dart := {x // G.diskN r x}
  instFintype := Fintype.ofFinite _
  edge u := ⟨if h : (u : G.Dart) ∈ r then r.next u h else G.edge u, snipd_edge_mem G hpl hr u⟩
  node u := ⟨G.node u, (diskN_node (r := r) (u : G.Dart)).mpr u.2⟩
  face u := ⟨if h : (u : G.Dart) ∈ r then G.face (G.edge (r.prev u h)) else G.face u,
    snipd_face_mem G hpl hr u⟩
  node_face_edge u := by
    refine Subtype.ext ?_
    have hnd : r.Nodup := hr.2.nodup
    by_cases h : (u : G.Dart) ∈ r
    · have hn : r.next u h ∈ r := List.next_mem _ _ _
      simp only [h, hn, ↓reduceDIte, List.prev_next _ hnd, G.node_face_edge]
    · have he : G.edge u ∉ r := ((diskE_edge hpl hr u).mpr ⟨u.2, h⟩).2
      simp only [h, he, ↓reduceDIte, G.node_face_edge]

/-- Gonthier's `snipd`: the injection of the disk map into `G`. -/
def snipd : (G.snipDisk hpl hr).Dart → G.Dart := Subtype.val

/-- The injection `snipd` of the darts of the disk map into `G` is injective. -/
lemma snipd_injective : Function.Injective (G.snipd hpl hr) := Subtype.val_injective

/-- Gonthier's `snipd_ring`: the ring `r` in the disk map. -/
noncomputable def snipdRing : List (G.snipDisk hpl hr).Dart :=
  r.pmap (fun x hx => (⟨x, mem_diskN_of_mem hx⟩ : {x // G.diskN r x})) fun _ h => h

/-- The border `snipdRing` of the disk map is mapped onto `r` by `snipd`. -/
lemma map_snipdRing : (G.snipdRing hpl hr).map (G.snipd hpl hr) = r := by
  rw [snipdRing, List.map_pmap]
  simp [snipd]

/-- Gonthier's `snip_rem`: the darts off the edge interior of the disk, with `edge` unchanged,
`node` following the ring backwards inside `r`, and `face` adjusted:
`node u = if u ∈ r then prev r u else node u`,
`face u = if node (face u) ∈ r then next r (node (face u)) else face u`. -/
noncomputable abbrev snipRem : Hypermap where
  Dart := {x // ¬ G.diskE r x}
  instFintype := Fintype.ofFinite _
  edge u := ⟨G.edge u, fun h => u.2 ((diskE_edge hpl hr u).mp h)⟩
  node u := ⟨if h : (u : G.Dart) ∈ r then r.prev u h else G.node u, by
    by_cases h : (u : G.Dart) ∈ r
    · simp only [h, ↓reduceDIte]
      exact fun h' => h'.2 (List.prev_mem _ _ _)
    · simp only [h, ↓reduceDIte]
      exact fun h' => u.2 ⟨(diskN_node (r := r) (u : G.Dart)).mp h'.1, h⟩⟩
  face u := ⟨if h : G.node (G.face u) ∈ r then r.next _ h else G.face u, by
    by_cases h : G.node (G.face u) ∈ r
    · simp only [h, ↓reduceDIte]
      exact fun h' => h'.2 (List.next_mem _ _ _)
    · simp only [h, ↓reduceDIte]
      intro h'
      apply u.2
      have := (diskE_edge hpl hr (G.node (G.face u))).mpr ⟨(diskN_node _).mpr h'.1, h⟩
      rwa [G.edge_node_face] at this⟩
  node_face_edge u := by
    apply Subtype.ext
    have hnd : r.Nodup := hr.2.nodup
    by_cases h : (u : G.Dart) ∈ r
    · have h1 : G.node (G.face (G.edge u)) ∈ r := by rwa [G.node_face_edge]
      have hn : r.next u h ∈ r := List.next_mem _ _ _
      simp only [G.node_face_edge, h, ↓reduceDIte, hn, List.prev_next _ hnd]
    · have hfe : G.face (G.edge u) ∉ r := by
        intro hf
        apply u.2
        refine ⟨?_, h⟩
        rw [← G.node_face_edge u, diskN_node]
        exact mem_diskN_of_mem hf
      simp only [G.node_face_edge, h, ↓reduceDIte, hfe]

/-- Gonthier's `snipr`: the injection of the remainder map into `G`. -/
def snipr : (G.snipRem hpl hr).Dart → G.Dart := Subtype.val

/-- The injection `snipr` of the darts of the remainder map into `G` is injective. -/
lemma snipr_injective : Function.Injective (G.snipr hpl hr) := Subtype.val_injective

/-- Gonthier's `snipr_ring`: the reversed ring `r` in the remainder map. -/
noncomputable def sniprRing : List (G.snipRem hpl hr).Dart :=
  r.reverse.pmap (fun x hx => (⟨x, fun h => h.2 (List.mem_reverse.mp hx)⟩ :
    {x // ¬ G.diskE r x})) fun _ h => h

/-- The border `sniprRing` of the remainder map is mapped onto the reverse of `r` by `snipr`. -/
lemma map_sniprRing : (G.sniprRing hpl hr).map (G.snipr hpl hr) = r.reverse := by
  rw [sniprRing, List.map_pmap]
  simp [snipr]

include hr in
/-- Each dart of the face-simple `rlink` cycle `r` is `rlink`-related to its successor in `r`. -/
lemma rlink_next (z : G.Dart) (hz : z ∈ r) : G.rlink z (r.next z hz) :=
  cyclePath_rel_next hr.2.nodup hr.1 z hz

include hpl in
/-- Faces of the disk map are faces of `G`. -/
lemma cface_of_cface_snipd {u v : (G.snipDisk hpl hr).Dart}
    (h : (G.snipDisk hpl hr).cface u v) : G.cface u v := by
  have step : ∀ w : (G.snipDisk hpl hr).Dart, G.cface w ((G.snipDisk hpl hr).face w) := by
    intro w
    change G.cface w (if h : (w : G.Dart) ∈ r then G.face (G.edge (r.prev w h)) else G.face w)
    by_cases hw : (w : G.Dart) ∈ r
    · simp only [hw, ↓reduceDIte]
      have hl := G.rlink_next hr (r.prev w hw) (List.prev_mem _ _ _)
      rw [List.next_prev _ hr.2.nodup] at hl
      unfold rlink at hl
      unfold cface at hl ⊢
      exact (Equiv.Perm.sameCycle_apply_left.mpr hl).symm
    · simp only [hw, ↓reduceDIte]
      exact (Equiv.Perm.SameCycle.refl _ _).apply_right
  change (G.snipDisk hpl hr).facePerm.SameCycle u v at h
  rw [sameCycle_iff_eqvGen] at h
  induction h with
  | rel a b hab =>
    rw [← hab]
    exact step a
  | refl a => exact Equiv.Perm.SameCycle.refl _ _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A dart of the disk map lies on its border `snipdRing` exactly when its image in `G` lies in `r`.
-/
lemma mem_snipdRing_iff (u : (G.snipDisk hpl hr).Dart) :
    u ∈ G.snipdRing hpl hr ↔ (u : G.Dart) ∈ r := by
  have h := List.mem_map_of_injective (snipd_injective G hpl hr) (a := u)
    (l := G.snipdRing hpl hr)
  rw [map_snipdRing] at h
  exact h.symm

/-- A dart of the remainder map lies on its border `sniprRing` exactly when its image in `G` lies in
`r`. -/
lemma mem_sniprRing_iff (u : (G.snipRem hpl hr).Dart) :
    u ∈ G.sniprRing hpl hr ↔ (u : G.Dart) ∈ r := by
  have h := List.mem_map_of_injective (snipr_injective G hpl hr) (a := u)
    (l := G.sniprRing hpl hr)
  rw [map_sniprRing, List.mem_reverse] at h
  exact h.symm

/-- Gonthier's `codom_snipd`: the image of `snipd` is the disk of `r`. -/
lemma range_snipd (x : G.Dart) : x ∈ Set.range (G.snipd hpl hr) ↔ G.diskN r x :=
  ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- Gonthier's `codom_snipr`: the image of `snipr` is the complement of the edge interior of the
disk of `r`. -/
lemma range_snipr (x : G.Dart) : x ∈ Set.range (G.snipr hpl hr) ↔ ¬ G.diskE r x :=
  ⟨fun ⟨u, hu⟩ => hu ▸ u.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

/-- Gonthier's `cface_snipd`: the disk map has the faces of `G`. -/
theorem cface_snipd (u v : (G.snipDisk hpl hr).Dart) :
    (G.snipDisk hpl hr).cface u v ↔ G.cface u v := by
  refine ⟨cface_of_cface_snipd G hpl hr, fun h => ?_⟩
  -- from a dart off the face band of the border, follow the faces of `G`
  have off : ∀ u v : (G.snipDisk hpl hr).Dart,
      ¬ (G.snipDisk hpl hr).fband (G.snipdRing hpl hr) u → G.cface u v →
      (G.snipDisk hpl hr).cface u v := by
    intro u v hu huv
    have key : ∀ n : ℕ, ∃ hD : G.diskN r ((G.facePerm ^ n) u),
        (G.snipDisk hpl hr).cface u ⟨_, hD⟩ ∧
          ¬ (G.snipDisk hpl hr).fband (G.snipdRing hpl hr) ⟨_, hD⟩ := by
      intro n
      induction n with
      | zero => exact ⟨u.2, Equiv.Perm.SameCycle.refl _ _, hu⟩
      | succ n ih =>
        obtain ⟨hD, hc, hb⟩ := ih
        set w : (G.snipDisk hpl hr).Dart := ⟨_, hD⟩
        have hwr : (w : G.Dart) ∉ r := fun hw =>
          hb (fband_of_mem ((mem_snipdRing_iff G hpl hr w).mpr hw))
        have hfw : (((G.snipDisk hpl hr).face w : (G.snipDisk hpl hr).Dart) : G.Dart) =
            (G.facePerm ^ (n + 1)) u := by
          change (if h : (w : G.Dart) ∈ r then G.face (G.edge (r.prev w h)) else G.face w) = _
          simp only [hwr, ↓reduceDIte]
          rw [pow_succ', Equiv.Perm.mul_apply]
          rfl
        refine ⟨hfw ▸ ((G.snipDisk hpl hr).face w).2, ?_, ?_⟩
        · have : (⟨_, hfw ▸ ((G.snipDisk hpl hr).face w).2⟩ : (G.snipDisk hpl hr).Dart) =
              (G.snipDisk hpl hr).face w := Subtype.ext hfw.symm
          rw [this]
          exact hc.trans ((Equiv.Perm.SameCycle.refl _ _).apply_right)
        · have : (⟨_, hfw ▸ ((G.snipDisk hpl hr).face w).2⟩ : (G.snipDisk hpl hr).Dart) =
              (G.snipDisk hpl hr).face w := Subtype.ext hfw.symm
          rw [this, fband_face]
          exact hb
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq huv
    obtain ⟨hD, hc, -⟩ := key n
    have : (⟨_, hD⟩ : (G.snipDisk hpl hr).Dart) = v := Subtype.ext hn
    rwa [this] at hc
  by_cases hu : (G.snipDisk hpl hr).fband (G.snipdRing hpl hr) u
  · by_cases hv : (G.snipDisk hpl hr).fband (G.snipdRing hpl hr) v
    · obtain ⟨u1, hu1, huu1⟩ := hu
      obtain ⟨v1, hv1, hvv1⟩ := hv
      have h1 : G.cface u1 v1 :=
        (cface_of_cface_snipd G hpl hr huu1).symm.trans (h.trans
          (cface_of_cface_snipd G hpl hr hvv1))
      have he : u1 = v1 := Subtype.ext (hr.2.eq_of_cface
        ((mem_snipdRing_iff G hpl hr u1).mp hu1) ((mem_snipdRing_iff G hpl hr v1).mp hv1) h1)
      rw [he] at huu1
      exact huu1.trans hvv1.symm
    · exact (off v u hv h.symm).symm
  · exact off u v hu h

/-- Gonthier's `scycle_snipd_ring`: the border `snipdRing` is a face-simple cycle of the edge
function of the disk map. -/
lemma scycle_snipdRing : (G.snipDisk hpl hr).SCycle (fun x y => (G.snipDisk hpl hr).edge x = y)
    (G.snipdRing hpl hr) := by
  have hnd := hr.2.nodup
  refine ⟨?_, ?_⟩
  · have h1 : CyclePath (fun a b => ∃ h : a ∈ r, r.next a h = b)
        ((G.snipdRing hpl hr).map (G.snipd hpl hr)) := by
      rw [map_snipdRing]; exact cyclePath_next hnd
    rw [cyclePath_map_iff] at h1
    refine cyclePath_imp (fun a b hab => ?_) h1
    obtain ⟨ha, hab⟩ := hab
    apply Subtype.ext
    have ha' : (a : G.Dart) ∈ r := ha
    change (if h : (a : G.Dart) ∈ r then r.next a h else G.edge a) = b
    simp only [ha', ↓reduceDIte]
    exact hab
  · have h2 := hr.2
    rw [← map_snipdRing G hpl hr] at h2
    rw [Simple, List.pairwise_map] at h2
    exact h2.imp fun {a b} hab h' => hab (cface_of_cface_snipd G hpl hr h')

/-- Gonthier's `ucycle_snipr_ring`: the border `sniprRing` is a duplicate-free cycle of the node
function of the remainder map. -/
lemma ucycle_sniprRing :
    UCycle (fun x y => (G.snipRem hpl hr).node x = y) (G.sniprRing hpl hr) := by
  have hnd := hr.2.nodup
  refine ⟨?_, ?_⟩
  · have h1 : CyclePath (fun a b => ∃ h : a ∈ r.reverse, r.reverse.next a h = b)
        ((G.sniprRing hpl hr).map (G.snipr hpl hr)) := by
      rw [map_sniprRing]; exact cyclePath_next (List.nodup_reverse.mpr hnd)
    rw [cyclePath_map_iff] at h1
    refine cyclePath_imp (fun a b hab => ?_) h1
    obtain ⟨ha, hab⟩ := hab
    apply Subtype.ext
    have ha' : (a : G.Dart) ∈ r := List.mem_reverse.mp ha
    change (if h : (a : G.Dart) ∈ r then r.prev a h else G.node a) = b
    simp only [ha', ↓reduceDIte]
    rw [← List.next_reverse_eq_prev _ hnd]
    exact hab
  · have := List.nodup_reverse.mpr hnd
    rw [← map_sniprRing G hpl hr] at this
    exact List.Nodup.of_map _ this

/-- Gonthier's `snip_patch`: `G` is the patch of its disk and remainder maps along `r`. -/
theorem snip_patch : Patch (G.snipd hpl hr) (G.snipr hpl hr) (G.snipdRing hpl hr)
    (G.sniprRing hpl hr) where
  injective_d := snipd_injective G hpl hr
  injective_r := snipr_injective G hpl hr
  cycle_d := scycle_snipdRing G hpl hr
  cycle_r := ucycle_sniprRing G hpl hr
  map_ring_r := by rw [map_sniprRing, map_snipdRing]
  range_r := by
    intro x
    rw [map_snipdRing]
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hx : G.diskN r (G.snipr hpl hr u)
      · exact Or.inr (by
          by_contra h
          exact u.2 ⟨hx, h⟩)
      · exact Or.inl (by rintro ⟨v, hv⟩; exact hx (hv ▸ v.2))
    · rintro (h | h)
      · refine ⟨⟨x, fun h' => h ⟨⟨x, h'.1⟩, rfl⟩⟩, rfl⟩
      · exact ⟨⟨x, fun h' => h'.2 h⟩, rfl⟩
  edge_d := by
    intro u hu
    rw [mem_snipdRing_iff] at hu
    change (if h : (u : G.Dart) ∈ r then r.next u h else G.edge u) = G.edge u
    simp only [hu, ↓reduceDIte]
  node_d := fun _ => rfl
  edge_r := fun _ => rfl
  node_r := by
    intro u hu
    rw [mem_sniprRing_iff] at hu
    change (if h : (u : G.Dart) ∈ r then r.prev u h else G.node u) = G.node u
    simp only [hu, ↓reduceDIte]

/-- Gonthier's `planar_snipd`: the disk map of a face-simple `rlink` cycle of a planar hypermap is
planar. -/
theorem planar_snipd : (G.snipDisk hpl hr).Planar :=
  ((planar_patch (snip_patch G hpl hr)).mp hpl).1

/-- Gonthier's `planar_snipr`: the remainder map of a face-simple `rlink` cycle of a planar hypermap
is planar. -/
theorem planar_snipr : (G.snipRem hpl hr).Planar :=
  ((planar_patch (snip_patch G hpl hr)).mp hpl).2

end SnipMaps

end Hypermap

end MetaMathlibExt.FourColor
