/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NoncrossingPartition.Basic
import all MathlibExt.Combinatorics.Enumerative.DescendingNaplesBinaryTrees
public import MathlibExt.Combinatorics.Enumerative.DescendingNaplesDyckPath
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The size of the distinguished block in a noncrossing partition

Read a partition as a word of block labels. Split after the first letter and before its next
occurrence: all labels strictly between these occurrences are disjoint from the suffix. The two
pieces become the left and right children of a binary tree. The distinguished block follows
the right spine; its intervening subtrees form the same ordered forest counted by the descending
strict Naples preferences.
-/

namespace MetaMathlibExt
namespace RootBlock
open List

private abbrev Tree := BinaryTree Unit
private abbrev Free {α} (w : List α) := ∀ a b, [a, b, a, b] <+ w → a = b
private abbrev injOn {α} (f : ℕ → α) (w : List ℕ) := Set.InjOn f {x | x ∈ w}
private def oddTag (a : ℕ) := 2 * a + 1
private def evenTag (a : ℕ) := 2 * a
private def code : Tree → List ℕ
  | .nil => []
  | .node _ l r => 0 :: ((code l).map oddTag ++ (code r).map evenTag)

private lemma size (t : Tree) : (code t).length = t.numNodes := by
  induction t <;> simp_all [code, BinaryTree.numNodes]

private def spine : Tree → ℕ
  | .nil => 0
  | .node _ _ r => spine r + 1

private lemma zeros (t : Tree) : (code t).count 0 = spine t := by
  induction t with
  | nil => rfl
  | node _ l r _ ih =>
    simp only [code, count_cons_self, count_append, spine, ← ih]
    have ho : ((code l).map oddTag).count 0 = 0 := count_eq_zero.mpr (by simp [oddTag])
    have he : ((code r).map evenTag).count 0 = (code r).count 0 := by
      induction code r with
      | nil => simp
      | cons a t hi => simp [count_cons, hi, evenTag]
    rw [ho, he, Nat.zero_add, Nat.add_comm]

private def parse {α} [DecidableEq α] (w : List α) : Tree := match w with
  | [] => .nil
  | x :: xs => .node () (parse (xs.takeWhile (· != x))) (parse (xs.dropWhile (· != x)))
termination_by w.length
decreasing_by
  all_goals simp only [length_cons]
  · exact Nat.lt_succ_of_le (takeWhile_sublist _).length_le
  · exact Nat.lt_succ_of_le (length_dropWhile_le ..)

private lemma parse_cut {α} [DecidableEq α] (x : α) (u v : List α) (hx : x ∉ u)
    (hv : v = [] ∨ ∃ t, v = x :: t) : parse (x :: (u ++ v)) = .node () (parse u) (parse v) := by
  have hu : ∀ a ∈ u, (a != x) = true := fun a ha => by
    simpa using (show a ≠ x by rintro rfl; exact hx ha)
  rw [parse, takeWhile_append_of_pos hu, dropWhile_append_of_pos hu]
  rcases hv with rfl | ⟨t, rfl⟩ <;> simp

private lemma parse_code {α} [DecidableEq α] (t : Tree) (f : ℕ → α) (hf : injOn f (code t)) :
    parse ((code t).map f) = t := by
  induction t generalizing f with
  | nil => exact parse.eq_1
  | node _ l r hl hr =>
    let w := code (.node () l r)
    have left (a) (ha : a ∈ code l) : oddTag a ∈ w := by
      exact mem_cons_of_mem _ (mem_append_left _ (mem_map_of_mem ha))
    have right (a) (ha : a ∈ code r) : evenTag a ∈ w := by
      exact mem_cons_of_mem _ (mem_append_right _ (mem_map_of_mem ha))
    have zero : 0 ∈ w := by simp [w, code]
    have hL : injOn (f ∘ oddTag) (code l) := fun a ha b hb h => by
      have e := hf (left _ ha) (left _ hb) h; unfold oddTag at e; omega
    have hR : injOn (f ∘ evenTag) (code r) := fun a ha b hb h => by
      have e := hf (right _ ha) (right _ hb) h; unfold evenTag at e; omega
    simp only [code, map_cons, map_append, map_map]
    rw [parse_cut, hl _ hL, hr _ hR]
    · intro h; obtain ⟨a, ha, e⟩ := mem_map.mp h
      have := hf (left _ ha) zero e; unfold oddTag at this; omega
    · cases r <;> simp [code, evenTag]

-- Prepending another copy of the first letter does not introduce an alternating pair.
private lemma repeat_head {α} {x : α} {v : List α} (h : Free v)
    (hv : v = [] ∨ ∃ w, v = x :: w) : Free (x :: v) := by
  intro a b hs
  rcases sublist_cons_iff.mp hs with hs | ⟨s, e, hs⟩
  · exact h _ _ hs
  · cases e
    rcases hv with rfl | ⟨u, rfl⟩
    · simp at hs
    rcases sublist_cons_iff.mp hs with hs | ⟨s, e,_⟩
    · exact h _ _ (hs.cons_cons _)
    · cases e; rfl

private lemma free_map {α β} (f : α → β) (hf : Function.Injective f) {w : List α} (h : Free w) :
    Free (w.map f) := by
  intro a b hs
  obtain ⟨s, he, hs⟩ := sublist_map_iff.mp hs
  have len : s.length = 4 := by simpa using (congrArg List.length hs).symm
  obtain ⟨u, v, u', v', rfl⟩ := length_eq_four.mp len
  simp only [map_cons, map_nil, cons.injEq, and_true] at hs
  obtain ⟨rfl, rfl, e₁, e₂⟩ := hs
  rw [← hf e₁, ← hf e₂] at he
  exact congrArg f (h _ _ he)

private lemma code_free (t : Tree) : Free (code t) := by
  induction t with
  | nil => simp [Free, code]
  | node _ l r hl hr =>
    let u := (code l).map oddTag
    let v := (code r).map evenTag
    let p (a : ℕ) := decide (a % 2 = 1)
    have pu : ∀ a ∈ u, p a = true := by simp [u, p, oddTag, Nat.add_mod]
    have pv : ∀ a ∈ v, p a = false := by simp [v, p, evenTag]
    have h0 : p 0 = false := rfl
    have hu := free_map oddTag (fun a b e => by unfold oddTag at e; omega) hl
    have hv := free_map evenTag (fun a b e => by unfold evenTag at e; omega) hr
    have outer : Free (0 :: v) := repeat_head hv (by cases r <;> simp [v, code, evenTag])
    have onlyU : (0 :: (u ++ v)).filter p = u := by
      have h : v.filter p = [] := filter_eq_nil_iff.mpr (by simpa using pv)
      simp [h0, filter_eq_self.mpr pu, h]
    have onlyV : (0 :: (u ++ v)).filter (fun a => !(p a)) = 0 :: v := by
      have h : u.filter (fun a => !(p a)) = [] := filter_eq_nil_iff.mpr (by simpa using pu)
      have e : v.filter (fun a => !(p a)) = v := filter_eq_self.mpr (by simpa using pv)
      simp [h0, h, e]
    have allmem {w : List ℕ} {R : ℕ → ℕ → Prop} (H : ∀ a ∈ w, ∀ b ∈ w, R a b) : w.Pairwise R :=
      (pairwise_of_forall (R := fun _ _ : ℕ => True) fun _ _ => trivial).imp_of_mem
        (fun ha hb _ => H _ ha _ hb)
    have tail : (u ++ v).Pairwise (fun a b => p b = true → p a = true) := by
      rw [pairwise_append]; exact ⟨allmem (fun a ha _ _ _ => pu a ha),
        allmem (fun _ _ b hb h => (by simp [pv b hb] at h : False).elim),
        fun a ha _ _ _ => pu a ha⟩
    intro a b hs
    change [a, b, a, b] <+ 0 :: (u ++ v) at hs
    have short : [b, a, b] <+ u ++ v := by
      rcases sublist_cons_iff.mp hs with e | ⟨s, e, hh⟩
      · exact (sublist_cons_self _ _).trans e
      · cases e; exact hh
    have eqp : p a = p b := by
      have H := tail.sublist short
      have ab := (pairwise_cons.mp H).1 a (by simp)
      have ba := (pairwise_cons.mp (pairwise_cons.mp H).2).1 b (by simp)
      cases ha : p a <;> cases hb : p b <;> simp only [ha, hb, Bool.false_eq_true,
        imp_false, not_true_eq_false, imp_self, imp_true_iff] at ab ba ⊢
    cases pb : p b with
    | true =>
      have H := hs.filter p; rw [onlyU] at H; exact hu a b (by simpa [eqp, pb] using H)
    | false =>
      have H := hs.filter (fun a => !(p a)); rw [onlyV] at H
      exact outer a b (by simpa [eqp, pb] using H)


-- Relabeling the canonical tree word recovers any word without a crossing, with the
-- relabeling injective on the colors that occur.
private lemma represents {α} [Inhabited α] (w : List α) (hw : Free w) :
    ∃ t f, (code t).map f = w ∧ injOn f (code t) := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases w with
    | nil => exact ⟨.nil, fun _ => default, rfl, by simp [injOn, code, Set.InjOn]⟩
    | cons x xs =>
      let u := xs.takeWhile (· != x)
      let v := xs.dropWhile (· != x)
      have split : u ++ v = xs := takeWhile_append_dropWhile
      have xu : x ∉ u := fun hx => by simpa [u] using (mem_takeWhile_imp hx)
      have vv : v = [] ∨ ∃ s, v = x :: s := by
        have h := head?_dropWhile_not (· != x) xs
        change (match v.head? with | some a => (a != x) = false | none => True) at h
        cases ev : v with
        | nil => exact Or.inl rfl
        | cons a s =>
          have ha : a = x := by simpa [ev] using h
          exact Or.inr ⟨s, by rw [ha]⟩
      have dis (a) (hu : a ∈ u) : a ∉ v := by
        intro hv; rcases vv with h | ⟨s, es⟩
        · simp [h] at hv
        · rw [es, mem_cons] at hv; rcases hv with rfl | hs
          · exact xu hu
          · have sub := (singleton_sublist.mpr hu).append ((singleton_sublist.mpr hs).cons_cons x)
            have eqn := hw x a (by rw [← split, es]; exact sub.cons_cons x)
            exact xu (eqn ▸ hu)
      have len := congrArg List.length split; simp only [length_append] at len
      simp only [length_cons] at hn
      have subu : u <+ x :: xs := by rw [← split]; exact (sublist_append_left u v).cons x
      have subv : v <+ x :: xs := by rw [← split]; exact (sublist_append_right u v).cons x
      obtain ⟨l, f, ef, hf⟩ := ih u.length (by omega) u (fun a b h => hw a b (h.trans subu)) rfl
      obtain ⟨r, g, eg, hg⟩ := ih v.length (by omega) v (fun a b h => hw a b (h.trans subv)) rfl
      let G (i : ℕ) := if v = [] then x else g i
      have Gg (i) (hi : i ∈ code r) : G i = g i := by
        have hv : g i ∈ v := eg ▸ mem_map_of_mem hi
        simp only [G, ite_eq_right_iff]; rintro h; simp [h] at hv
      have G0 : G 0 = x := by
        rcases vv with h | ⟨s, h⟩
        · simp [G, h]
        · rw [h] at eg; cases r <;> simp_all only [G, code, map_cons, map_nil,
            reduceCtorEq, cons.injEq, ite_false]
      let F (q : ℕ) := if q % 2 = 1 then f (q / 2) else G (q / 2)
      have Fo (i) : F (oddTag i) = f i := by
        simp [F, oddTag, Nat.add_mod, show (2 * i + 1) / 2 = i by omega]
      have Fe (i) : F (evenTag i) = G i := by simp [F, evenTag]
      have zero : F 0 = x := G0
      have fu {a} (ha : a ∈ code l) : f a ∈ u := ef ▸ mem_map_of_mem ha
      have gv {a} (ha : a ∈ code r) : g a ∈ v := eg ▸ mem_map_of_mem ha
      have cmem {a} : a ∈ code (.node () l r) → a = 0 ∨
          (∃ i ∈ code l, oddTag i = a) ∨ ∃ i ∈ code r, evenTag i = a := by simp [code]
      refine ⟨.node () l r, F, ?_, ?_⟩
      · simp only [code, map_cons, map_append, map_map, zero, ← split, cons.injEq, true_and]
        have hL : (code l).map (F ∘ oddTag) = u := (map_congr_left fun i _ => Fo i).trans ef
        have hR : (code r).map (F ∘ evenTag) = v :=
          (map_congr_left fun i hi => (Fe i).trans (Gg i hi)).trans eg
        rw [hL, hR]
      · intro a ha b hb e
        have cross {i j} (hi : i ∈ code l) (hj : j ∈ code r) : f i ≠ g j :=
          fun eq => dis _ (eq ▸ fu hi) (gv hj)
        have zL {i} (hi : i ∈ code l) : x ≠ f i := fun h => xu (h ▸ fu hi)
        have zR {i} (hi : i ∈ code r) (h : x = g i) : i = 0 := by
          have hz : 0 ∈ code r := by cases r <;> simp_all [code]
          exact hg hi hz ((h.symm.trans G0.symm).trans (Gg 0 hz))
        rcases cmem ha with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
          rcases cmem hb with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
          simp only [Fo, Fe, zero] at e <;> try rw [Gg _ hi] at e
        all_goals try rw [Gg _ hj] at e
        · rfl
        · exact (zL hj e).elim
        · rw [zR hj e]; rfl
        · exact (zL hi e.symm).elim
        · rw [hf hi hj e]
        · exact (cross hi hj e).elim
        · rw [zR hi e.symm]; rfl
        · exact (cross hj hi e.symm).elim
        · rw [hg hi hj e]

private lemma free_ofFn {n : ℕ} {α} (f : Fin n → α) : Free (ofFn f) ↔
    ∀ i j k l, i < j → j < k → k < l → f i = f k → f j = f l → f i = f j := by
  constructor
  · intro hc i j k l hij hjk hkl hik hjl
    let g : Fin 4 → Fin n := ![i, j, k, l]
    have mono : StrictMono g := Fin.strictMono_iff_lt_succ.mpr (by
      intro z; fin_cases z <;> assumption)
    have hs : [f i, f j, f k, f l] <+ ofFn f := by
      apply sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
      let emb : Fin 4 ↪o Fin (ofFn f).length := (OrderEmbedding.ofStrictMono g mono).trans
        (Fin.castOrderIso (length_ofFn.symm)).toOrderEmbedding
      refine ⟨emb, fun z => ?_⟩
      change Fin 4 at z; fin_cases z <;> simp [emb, g, List.get_eq_getElem]
    rw [← hik, ← hjl] at hs; exact hc _ _ hs
  · intro hc a b hs
    obtain ⟨g, h⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    let j (z : Fin 4) : Fin n := ⟨(g z).val, by simpa using (g z).isLt⟩
    have eqn (z : Fin 4) : [a, b, a, b].get z = f (j z) := by simpa [j, get_eq_getElem] using h z
    have sm : StrictMono j := fun _ _ hz => g.strictMono hz
    exact (eqn 0).trans ((hc (j 0) (j 1) (j 2) (j 3) (sm (by decide)) (sm (by decide))
      (sm (by decide)) ((eqn 0).symm.trans (eqn 2))
      ((eqn 1).symm.trans (eqn 3))).trans (eqn 1).symm)


private abbrev Sized (n : ℕ) := {t : Tree // t.numNodes = n}
private def key {n} (t : Sized n) (i : Fin n) : ℕ :=
  (code t.val)[i.val]'(by rw [size, t.property]; exact i.isLt)

private lemma keys {n} (t : Sized n) : ofFn (key t) = code t.val := by
  apply List.ext_getElem (by simp [size, t.property]); intro i _ _; simp [key]

private abbrev Parts (n) := NoncrossingPartition.SetPartition n
private noncomputable def partition {n} (t : Sized n) : Parts n := by
  classical exact Finpartition.ofSetoid (Setoid.ker (key t))

private lemma mem_part {n} (t : Sized n) (i j : Fin n) :
    j ∈ (partition t).part i ↔ key t i = key t j := by
  classical exact Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker (key t))

private lemma same_part {n} (t : Sized n) (i j : Fin n) :
    (partition t).part i = (partition t).part j ↔ key t i = key t j :=
  ((partition t).mem_part_iff_part_eq_part (Finset.mem_univ i) (Finset.mem_univ j)).symm.trans
    ((mem_part t j i).trans eq_comm)

private noncomputable def toNC {n} (t : Sized n) : NoncrossingPartition n := ⟨partition t, by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl, hne⟩
  have nc := (free_ofFn (key t)).mp (by rw [keys]; exact code_free _)
  exact hne ((same_part ..).mpr (nc i j k l hij hjk hkl
    ((same_part ..).mp hik) ((same_part ..).mp hjl)))⟩

private lemma parts_free {n} (P : NoncrossingPartition n) : Free (ofFn P.val.part) := by
  apply (free_ofFn _).mpr; intro i j k l hij hjk hkl hik hjl; by_contra ne
  exact P.2 ⟨i, j, k, l, hij, hjk, hkl, hik, hjl, ne⟩

private lemma ext_parts {n} {P Q : Parts n} (h : ∀ i, P.part i = Q.part i) : P = Q := by
  apply Finpartition.ext; ext s
  have mem (A : Parts n) : s ∈ A.parts ↔ ∃ i, A.part i = s := by
    constructor
    · intro hs; obtain ⟨i, hi⟩ := A.nonempty_of_mem_parts hs; exact ⟨i, A.part_eq_of_mem hs hi⟩
    · rintro ⟨i, rfl⟩; exact A.part_mem.mpr (Finset.mem_univ _)
  simp only [mem, h]

private lemma onto {n} (P : NoncrossingPartition n) : ∃ t : Sized n, toNC t = P := by
  classical
  obtain ⟨tree, f, he, hi⟩ := represents _ (parts_free P)
  let t : Sized n := ⟨tree, by simpa [size] using congrArg List.length he⟩
  have labels (i : Fin n) : f (key t i) = P.val.part i := by
    have e := List.getElem_of_eq he (i := i.val) (by
      rw [length_map, size, show tree.numNodes = n from t.property]; exact i.isLt)
    simpa [key, t] using e
  refine ⟨t, Subtype.ext (ext_parts fun i => ?_)⟩
  ext j; change j ∈ (partition t).part i ↔ _
  rw [mem_part, P.val.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i),
    ← labels i, ← labels j, eq_comm (a := f (key t j))]
  exact ⟨congrArg f, hi (getElem_mem ..) (getElem_mem ..)⟩

private lemma recover {n} (t : Sized n) : parse (ofFn (toNC t).val.part) = t.val := by
  let f (a : ℕ) := Finset.univ.filter fun i : Fin n => key t i = a
  have pf (i : Fin n) : (toNC t).val.part i = f (key t i) := by
    ext j; change j ∈ (partition t).part i ↔ _
    simpa only [f, Finset.mem_filter, Finset.mem_univ, true_and, eq_comm (a := key t j)] using
      mem_part t i j
  have e : ofFn (toNC t).val.part = (code t.val).map f := by
    rw [← keys, List.map_ofFn]; exact congrArg ofFn (funext pf)
  rw [e]; apply parse_code; intro a ha b _ hab
  rw [← keys t] at ha; obtain ⟨i, rfl⟩ := mem_ofFn.mp ha
  have hm : i ∈ f (key t i) := by simp [f]
  simpa only [f, Finset.mem_filter, Finset.mem_univ, true_and] using (hab ▸ hm : i ∈ f b)

private noncomputable def treeEquiv (n : ℕ) : Sized n ≃ NoncrossingPartition n :=
  Equiv.ofBijective toNC ⟨fun a b h => Subtype.ext ((recover a).symm.trans
    ((congrArg (fun P : NoncrossingPartition n => parse (ofFn P.val.part)) h).trans (recover b))),
    onto⟩

private lemma block_size {n} (t : Sized (n + 1)) :
    (NoncrossingPartition.block (toNC t) 0).card = spine t.val := by
  have head : key t 0 = 0 := by
    obtain ⟨t, ht⟩ := t; cases t with
    | nil => change 0 = n + 1 at ht; omega
    | node => rfl
  have eqn : NoncrossingPartition.block (toNC t) 0 = Finset.univ.filter (fun i => key t i = 0) := by
    ext j; change j ∈ (partition t).part 0 ↔ _; simp [mem_part, head, eq_comm]
  rw [eqn, ← List.count_ofFn, keys, zeros]

private def offSpine : Tree → List Tree
  | .nil => []
  | .node _ l r => l :: offSpine r
private def joinSpine (f : List Tree) : Tree := f.foldr (BinaryTree.node ()) .nil
private lemma off_length (t : Tree) : (offSpine t).length = spine t := by
  induction t <;> simp_all [offSpine, spine]
private lemma off_weight (t : Tree) : forestWeight (offSpine t) + spine t = t.numNodes := by
  induction t <;> simp_all [offSpine, spine, BinaryTree.numNodes, forestWeight]; omega
private lemma join_off (t : Tree) : joinSpine (offSpine t) = t := by
  induction t <;> simp_all [joinSpine, offSpine]
private lemma off_join (f : List Tree) : offSpine (joinSpine f) = f := by
  induction f <;> simp_all [joinSpine, offSpine]

private def forestEquiv (m r : ℕ) : {t : Sized (m + r) // spine t.val = r} ≃ Forest m r where
  toFun t := ⟨offSpine t.val.val, (off_length _).trans t.property, by
    have h := off_weight t.val.val; rw [t.val.property, t.property] at h; omega⟩
  invFun f := by
    have hs := off_length (joinSpine f.val); rw [off_join, f.property.1] at hs
    have hw := off_weight (joinSpine f.val); rw [off_join, f.property.2, ← hs] at hw
    exact ⟨⟨joinSpine f.val, hw.symm⟩, hs.symm⟩
  left_inv _ := Subtype.ext (Subtype.ext (join_off _))
  right_inv _ := Subtype.ext (off_join _)

private lemma count_root (m r : ℕ) :
    (Finset.univ.filter fun P : NoncrossingPartition (m + r + 1) =>
      (NoncrossingPartition.block P 0).card = r + 1).card = Nat.card (Forest m (r + 1)) := by
  classical
  let e := (treeEquiv (m + r + 1)).subtypeEquiv (p := fun t => spine t.val = r + 1)
    (q := fun P => (NoncrossingPartition.block P 0).card = r + 1)
    (fun t => (block_size t) ▸ Iff.rfl)
  let pred (P : NoncrossingPartition (m + r + 1)) := (NoncrossingPartition.block P 0).card = r + 1
  let s := Finset.univ.filter pred
  have eqn : ↥s ≃ {P // pred P} :=
    Equiv.subtypeEquivRight fun P => by simp [s]
  have hf : Nat.card {t : Sized (m + r + 1) // spine t.val = r + 1} =
      Nat.card (Forest m (r + 1)) := by
    rw [Nat.add_assoc]; exact Nat.card_congr (forestEquiv m (r + 1))
  exact (Nat.card_eq_finsetCard _).symm.trans ((Nat.card_congr (eqn.trans e.symm)).trans hf)

end RootBlock

open RootBlock Classical in
/-- **Descending strictly $k$-Naples parking functions and noncrossing partitions.** For every
$n$ and every $k \ge 1$, the number of descending strictly $k$-Naples parking functions of
length $n$ (descending preferences that are $k$-Naples but not $(k - 1)$-Naples) equals the
number of noncrossing partitions of $\{0, 1, \dots, n + k\}$ in which the block containing $0$
has exactly $2k + 2$ elements.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 6.4 (published as Proposition 7). -/
public theorem descendingStrictNaplesCount_eq_card_noncrossingPartition {n k : ℕ}
    (hk : 1 ≤ k) :
    descendingStrictNaplesCount n k = (Finset.univ.filter
      fun P : NoncrossingPartition (n + k + 1) =>
        (NoncrossingPartition.block P 0).card = 2 * k + 2).card := by
  classical
  rw [descendingStrictNaplesCount_eq_card_binaryTree hk]
  by_cases small : n ≤ k
  · rw [card_spines_eq_zero hk small, eq_comm, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro P h; have e := (Finset.mem_filter.mp h).2
    have le := Finset.card_le_univ (NoncrossingPartition.block P 0)
    simp only [Fintype.card_fin] at le; omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let m := n - (a + 2)
  have bound : m + (a + (a + 2) + 1) = n + (a + 1) := by dsimp [m]; omega
  have hs := card_spines a (a + 2) m
  rw [bound] at hs
  have move (z u : ℕ) (hz : z = m + u) :
      (Finset.univ.filter fun P : NoncrossingPartition (z + 1) =>
        (NoncrossingPartition.block P 0).card = u + 1).card = Nat.card (Forest m (u + 1)) := by
    subst z; exact count_root m u
  have hroot := move (n + (a + 1)) (2 * (a + 1) + 1) (by dsimp [m]; omega)
  rw [hs,hroot]; congr 2; omega

end MetaMathlibExt
