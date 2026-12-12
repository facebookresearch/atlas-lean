/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import Mathlib.Data.List.Triplewise
import Mathlib.Data.List.TakeWhile
import all MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
import all
  MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSetsInvSeqWilf000102120FiveClass

/-!
# Five classes of inversion sequences with six forbidden patterns

Avoiding 010 and 120 separates the word at its successive strict records: every letter from
the next record onward exceeds the current record. Encode each block by its first letter (the
maximum), its set of smaller letters and a bit. In the first four families the bit repeats the
maximum at the start or end of the block; in the fifth it repeats the minimum at the end.
Changing the family preserves block lengths and the positions of the strict records.
-/

namespace MetaMathlibExt
namespace SixPatternBlocks
open List
open invSeq_wilf_010_100_101_120_201_210 (Bounded bounded_append listEquiv split_prefix)

private inductive Kind | earlyDown | earlyUp | lateDown | lateUp | bottom deriving DecidableEq
private def up : Kind → Bool | .earlyUp | .lateUp => true | _ => false
private def late : Kind → Bool | .lateUp | .lateDown => true | _ => false

private def patterns (t : Kind) : Set (Fin 3 → ℕ) :=
  {![0, 0, 0], ![0, 1, 0], if t = .bottom then ![1, 0, 1] else ![1, 0, 0],
    if late t || t = .bottom then ![1, 1, 0] else ![1, 0, 1], ![1, 2, 0],
    if up t then ![2, 1, 0] else ![2, 0, 1]}

private def Rel (t : Kind) (a b c : ℕ) : Prop :=
  (a < b → a < c) ∧ ¬(a = b ∧ b = c) ∧ (t ≠ .bottom → b = c → a ≤ b) ∧
    (late t = false → a = c → a ≤ b) ∧ (late t = true ∨ t = .bottom → a = b → a ≤ c) ∧
    (b < a → c < a → if up t then b ≤ c else c ≤ b)

private lemma match010 (a b c : ℕ) : InvSeqPatternSameOrder a b c ![0, 1, 0] ↔
    a = c ∧ a < b := by simp [invSeqPatternSameOrder_iff]; omega

private lemma match100 (a b c : ℕ) : InvSeqPatternSameOrder a b c ![1, 0, 0] ↔
    b = c ∧ b < a := by simp [invSeqPatternSameOrder_iff]; omega

private lemma rel_iff (t a b c) :
    Rel t a b c ↔ ∀ p ∈ patterns t, ¬ InvSeqPatternSameOrder a b c p := by
  simp only [patterns, Set.forall_mem_insert, Set.forall_mem_singleton]
  cases t <;> simp [Rel, late, up, sameOrder000, match010, match100, sameOrder101, sameOrder110,
    sameOrder120, sameOrder201, sameOrder210] <;> omega

private def ord (t : Kind) (a b : ℕ) := if up t then a < b else b < a
private def orient (t : Kind) (l : List ℕ) := if up t then l.reverse else l
private def opt (M : ℕ) (bit : Bool) := if bit then [M] else []
private def tail (t : Kind) (M : ℕ) (l : List ℕ) (bit : Bool) :=
  if t = .bottom then l ++ opt (l.getLastD M) bit else
    if late t then orient t l ++ opt M bit else opt M bit ++ orient t l

private lemma mem_block (t M l bit x) : x ∈ M :: tail t M l bit ↔ x = M ∨ x ∈ l := by
  have mem := mem_cons.mp (getLastD_mem_cons (l := l) (a := M))
  cases t <;> cases bit <;> simp [tail, opt, orient, up, late, -getLastD_eq_getLast?] <;> grind only

private lemma len_tail (t M l bit) : (tail t M l bit).length = l.length + bit.toNat := by
  cases t <;> cases bit <;> simp [tail, opt, orient, up, late, Bool.toNat]

private lemma orient_ord (t) {l : List ℕ} (hl : l.Pairwise (· > ·)) :
    (orient t l).Pairwise (ord t) := by
  unfold orient ord; cases up t <;> simpa [pairwise_reverse] using hl

private lemma pairTriple {l : List ℕ} {P : ℕ → ℕ → Prop} {R : ℕ → ℕ → ℕ → Prop}
    (hp : l.Pairwise P) (h : ∀ a b c, P a b → P b c → R a b c) : l.Triplewise R := by
  rw [triplewise_iff_getElem]; intro i j k ij jk hk
  exact h _ _ _ (pairwise_iff_getElem.mp hp i j (by omega) (by omega) ij)
    (pairwise_iff_getElem.mp hp j k (by omega) hk jk)

private lemma ordered_good {t : Kind} {l : List ℕ} (h : l.Pairwise (ord t)) :
    l.Triplewise (Rel t) :=
  pairTriple h (by intro x y z; cases t <;> simp [ord, Rel, up, late] <;> omega)

private lemma below_pair {t : Kind} {M : ℕ} {l : List ℕ} (h : l.Pairwise (ord t))
    (lt : ∀ a ∈ l, a < M) :
    l.Pairwise (Rel t M) := h.imp_of_mem fun ha hb hh => by
  have := lt _ ha; have := lt _ hb; cases t <;> simp [Rel, ord, up, late] at * <;> omega

private lemma ordinary_block {t : Kind} (hC : t ≠ .bottom) (M) {v : List ℕ} (bit : Bool)
    (lt : ∀ a ∈ v, a < M) (ho : v.Pairwise (ord t)) :
    (M :: (if late t then v ++ opt M bit else opt M bit ++ v)).Triplewise (Rel t) := by
  have pair := below_pair ho lt
  have good := ordered_good ho
  have early {x : ℕ} (h : late t = false) (hx : x < M) : Rel t M M x := by
    cases t <;> simp [late] at h hC <;> simp [Rel, late, up] <;> omega
  have endMax {x : ℕ} (h : late t = true) (hx : x < M) : Rel t M x M := by
    cases t <;> simp [late] at h <;> simp [Rel, late, up] <;> omega
  have high {x y : ℕ} (h : ord t x y) (hx : x < M) (hy : y < M) : Rel t x y M := by
    cases t <;> simp [ord, up] at h <;> simp [Rel, late, up] <;> omega
  cases h : late t <;> cases bit
  · simpa [opt] using (Triplewise.cons pair good)
  · change (M :: M :: v).Triplewise _
    exact .cons (pairwise_cons.mpr ⟨fun x hx => early h (lt x hx), pair⟩) (.cons pair good)
  · simpa [opt] using (Triplewise.cons pair good)
  · change ((M :: v) ++ [M]).Triplewise _
    rw [triplewise_append]; refine ⟨.cons pair good, by simp, by simp, ?_⟩
    intro a ha; have ea : a = M := by simpa using ha
    rw [ea, pairwise_cons]; exact ⟨fun x hx => endMax h (lt x hx),
      ho.imp_of_mem (fun hx hy hh => high hh (lt _ hx) (lt _ hy))⟩

private lemma bottom_good (M) {v : List ℕ} (bit : Bool) (lt : ∀ x ∈ v, x < M)
    (hd : v.Pairwise (· > ·)) :
    (M :: (v ++ opt (v.getLastD M) bit)).Triplewise (Rel .bottom) ∧
    (M :: (v ++ opt (v.getLastD M) bit)).Pairwise (· ≥ ·) := by
  induction v generalizing M with
  | nil => cases bit <;> simp [opt]
  | cons x v ih =>
    simp only [getLastD_cons, cons_append]
    have lt' := (pairwise_cons.mp hd).1
    obtain ⟨g, p⟩ := ih x lt' (pairwise_cons.mp hd).2
    have all_lt : ∀ a ∈ x :: (v ++ opt (v.getLastD x) bit), a < M := by
      intro a ha; have ea : a ∈ x :: tail .bottom x v bit := ha
      rcases (mem_block ..).mp ea with rfl | ha
      · exact lt _ (by simp)
      · exact lt _ (by simp [ha])
    refine ⟨.cons (p.imp_of_mem ?_) g, pairwise_cons.mpr ⟨fun y hy => (all_lt y hy).le, p⟩⟩
    intro a b ha hb hab; have := all_lt a ha; have := all_lt b hb; simp [Rel, up, late]; omega

private lemma block_good (t M l bit) (lt : ∀ x ∈ l, x < M) (hd : l.Pairwise (· > ·)) :
    (M :: tail t M l bit).Triplewise (Rel t) := by
  by_cases c : t = .bottom
  · subst t; exact (bottom_good M bit lt hd).1
  · rw [tail, ite_eq_right c]; apply ordinary_block c _ _ _ (orient_ord t hd)
    cases h : up t <;> simpa [orient, h] using lt

private lemma narrow {t : Kind} (c : t ≠ .bottom) {M x y} (hx : x < M) (hy : y < M)
    (H : Rel t M x y) : ord t x y := by
  cases t <;> simp [Rel, ord, late, up] at H c ⊢ <;> omega

private lemma peel {t : Kind} (c : t ≠ .bottom) {M : ℕ} {r : List ℕ}
    (bound : ∀ x ∈ r, x ≤ M) (pw : r.Pairwise (Rel t M)) : ∃ v bit,
    r = (if late t then v ++ opt M bit else opt M bit ++ v) ∧
      (∀ x ∈ v, x < M) ∧ v.Pairwise (ord t) := by
  by_cases hm : M ∈ r
  · obtain ⟨u, v, rfl⟩ := append_of_mem hm
    obtain ⟨pU, pV, cross⟩ := pairwise_append.mp pw
    have left (x) (hx : x ∈ u) := cross x hx M (by simp)
    have right := (pairwise_cons.mp pV).1
    have bU (x) (hx : x ∈ u) : x ≤ M := bound x (mem_append_left _ hx)
    have bV (x) (hx : x ∈ v) : x ≤ M := bound x (mem_append_right _ (mem_cons_of_mem _ hx))
    cases hL : late t with
    | true =>
      have endNil : v = [] := eq_nil_iff_forall_not_mem.mpr fun y hy => by
        have H := right y hy; have := bV y hy; simp [Rel, hL] at H; omega
      have lt (x) (hx : x ∈ u) : x < M := by
        have H := left x hx; have := bU x hx; exact lt_of_le_of_ne this fun e => H.2.1 ⟨e.symm, e⟩
      exact ⟨u, true, by simp [opt, endNil], lt,
        pU.imp_of_mem fun hx hy => narrow c (lt _ hx) (lt _ hy)⟩
    | false =>
      have startNil : u = [] := eq_nil_iff_forall_not_mem.mpr fun y hy => by
        have H := left y hy; have := bU y hy; simp [Rel, hL] at H; omega
      have lt (x) (hx : x ∈ v) : x < M := by
        have H := right x hx; exact lt_of_le_of_ne (bV x hx) fun e => H.2.1 ⟨rfl, e.symm⟩
      exact ⟨v, true, by simp [opt, startNil], lt, (pairwise_cons.mp pV).2.imp_of_mem
        fun hx hy => narrow c (lt _ hx) (lt _ hy)⟩
  · have lt (x) (hx : x ∈ r) : x < M := lt_of_le_of_ne (bound x hx) (fun e => hm (e ▸ hx))
    exact ⟨r, false, by cases late t <;> simp [opt], lt,
      pw.imp_of_mem fun hx hy => narrow c (lt _ hx) (lt _ hy)⟩

-- In the fifth family the block decreases strictly until a possible final pair.
-- Unlike the other four families, it is this bottom value that may be repeated.
private lemma bottom_peel {M : ℕ} {r : List ℕ} (bd : ∀ x ∈ r, x ≤ M)
    (H : (M :: r).Triplewise (Rel .bottom)) : ∃ (l : List ℕ) (bit : Bool),
    r = l ++ opt (l.getLastD M) bit ∧ (∀ x ∈ l, x < M) ∧ l.Pairwise (· > ·) := by
  induction r generalizing M with
  | nil => exact ⟨[], false, rfl, by simp, .nil⟩
  | cons x r ih =>
    obtain ⟨pw, ht⟩ := triplewise_cons.mp H
    have compare := (pairwise_cons.mp pw).1
    by_cases e : x = M
    · subst x; have empty : r = [] := eq_nil_iff_forall_not_mem.mpr fun y hy => by
        have K := compare y hy; have le := bd y (mem_cons_of_mem _ hy)
        simp [Rel, late, up] at K; omega
      exact ⟨[], true, by simp [empty, opt], by simp, .nil⟩
    · have xlt := lt_of_le_of_ne (bd x (by simp)) e
      have le (y) (hy : y ∈ r) : y ≤ x := by
        have K := compare y hy; have byM := bd y (mem_cons_of_mem _ hy)
        simp [Rel, up, late] at K; omega
      obtain ⟨l, bit, eqn, lx, order⟩ := ih le ht
      refine ⟨x :: l, bit, ?_, ?_, pairwise_cons.mpr ⟨lx, order⟩⟩
      · simpa only [getLastD_cons, cons_append] using congrArg (x :: ·) eqn
      · intro y hy; rcases mem_cons.mp hy with rfl | hy
        · exact xlt
        · exact (lx _ hy).trans xlt

private lemma block_shape (t M) {r : List ℕ} (bd : ∀ x ∈ r, x ≤ M)
    (H : (M :: r).Triplewise (Rel t)) :
    ∃ l bit, r = tail t M l bit ∧ (∀ x ∈ l, x < M) ∧ l.Pairwise (· > ·) := by
  by_cases c : t = .bottom
  · subst t; exact bottom_peel bd H
  obtain ⟨v, bit, eqn, lt, pw⟩ := peel c bd (triplewise_cons.mp H).1
  refine ⟨orient t v, bit, ?_, ?_, ?_⟩
  · cases h : up t <;> simpa [tail, c, orient, h] using eqn
  · simpa [orient, apply_ite (fun l : List ℕ => ∀ x ∈ l, x < M)] using lt
  · unfold orient ord at *; cases h : up t <;> simpa [h, pairwise_reverse] using pw

private structure Block where
  peak : ℕ
  small : List ℕ
  dup : Bool

private def width (b : Block) := 1 + b.small.length + b.dup.toNat
private def word (t : Kind) (b : Block) := b.peak :: tail t b.peak b.small b.dup
private def render (t : Kind) (ds : List Block) := ds.flatMap (word t)
private def Valid (start floor : ℕ) : List Block → Prop
  | [] => True
  | b :: bs => floor ≤ b.peak ∧ b.peak ≤ start ∧ (∀ x ∈ b.small, floor ≤ x ∧ x < b.peak) ∧
    b.small.Pairwise (· > ·) ∧ Valid (start + width b) (b.peak + 1) bs

private lemma word_len (t b) : (word t b).length = width b := by simp [word, width, len_tail]; omega
private lemma render_len (t bs) : (render t bs).length = (bs.map width).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => change (word t b ++ render t bs).length = _; simp [word_len, ih]

private def Good (t : Kind) (start floor : ℕ) (l : List ℕ) := l.Triplewise (Rel t) ∧
  (∀ x ∈ l, floor ≤ x) ∧ Bounded start l

private lemma join_good {t : Kind} {u v : List ℕ} (hu : u.Triplewise (Rel t))
    (hv : v.Triplewise (Rel t))
    (inc : ∀ a ∈ u, ∀ b ∈ v, a < b) : (u ++ v).Triplewise (Rel t) := by
  rw [triplewise_append]; refine ⟨hu, hv, ?_, ?_⟩
  · intro a ha
    apply pairwise_of_forall_mem_list
    intro b hb c hc; have := inc a ha b hb; have := inc a ha c hc
    cases t <;> simp [Rel, up, late] <;> omega
  · intro c hc
    apply pairwise_of_forall_mem_list
    intro a ha b hb; have := inc a ha c hc; have := inc b hb c hc
    cases t <;> simp [Rel, up, late] <;> omega

private lemma render_good {o f ds} (t : Kind) (ok : Valid o f ds) : Good t o f (render t ds) := by
  induction ds generalizing o f with
  | nil => simp [Good, render, Bounded]
  | cons b bs ih =>
    obtain ⟨fl, pk, small, order, next⟩ := ok
    obtain ⟨trip, low, bd⟩ := ih next
    have bounds (x) (hx : x ∈ word t b) : f ≤ x ∧ x ≤ b.peak := by
      rcases (mem_block ..).mp hx with rfl | h
      · exact ⟨fl, le_rfl⟩
      · exact ⟨(small x h).1, (small x h).2.le⟩
    change Good t o f (word t b ++ render t bs)
    refine ⟨join_good (block_good _ _ _ _ (fun x hx => (small x hx).2) order) trip
      (fun a ha x hx => (bounds a ha).2.trans_lt (low x hx)), ?_, ?_⟩
    · intro x hx; rcases mem_append.mp hx with h | h
      · exact (bounds _ h).1
      · have := low _ h; omega
    · apply bounded_append.mpr
      refine ⟨?_, by simpa only [word_len] using bd⟩
      intro i hi
      exact (bounds _ (getElem_mem hi)).2.trans (by omega)

-- Cut off the maximal initial segment bounded by the first letter M. Forbidding
-- 010 and 120 ensures every letter of the remaining suffix is strictly greater.
private lemma has_blocks (t o f l) (good : Good t o f l) :
    ∃ ds, Valid o f ds ∧ render t ds = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing o f l with
  | ind n ih =>
    cases l with
    | nil => exact ⟨[], trivial, rfl⟩
    | cons M r =>
      obtain ⟨u, v, cut, bu, hv⟩ := split_prefix (P := (· ≤ M))
        ((triplewise_cons.mp good.1).1.imp fun h hx => not_le_of_gt (h.1 (lt_of_not_ge hx)))
      have split := cut.symm
      have bv (x) (hx : x ∈ v) : M < x := lt_of_not_ge (hv x hx)
      have T : ((M :: u) ++ v).Triplewise (Rel t) := by simpa only [cons_append, split] using good.1
      obtain ⟨localT, restT, _, _⟩ := triplewise_append.mp T
      obtain ⟨small, bit, eqn, lt, desc⟩ := block_shape t M bu localT
      let b : Block := ⟨M, small, bit⟩
      have wb : word t b = M :: u := congrArg (M :: ·) eqn.symm
      have len := word_len t b; rw [wb] at len
      have tot := congrArg List.length split; simp only [length_append] at tot
      have memS (x) (hx : x ∈ small) : x ∈ M :: r := by
        have h1 : x ∈ word t b := (mem_block ..).mpr (Or.inr hx)
        rw [wb] at h1; rw [← split]; exact mem_append_left v h1
      have bound : Bounded o ((M :: u) ++ v) := by simpa only [cons_append, split] using good.2.2
      have gv : Good t (o + width b) (M + 1) v :=
        ⟨restT, bv, by simpa only [len] using (bounded_append.mp bound).2⟩
      obtain ⟨ds, ok, ev⟩ :=
        ih v.length (by simp only [length_cons] at hn; omega) (o + width b) (M + 1) v gv rfl
      have atStart := good.2.2 0 (by simp)
      change M ≤ o + 0 at atStart
      refine ⟨b :: ds, ⟨good.2.1 M (by simp), atStart,
        fun x hx => ⟨good.2.1 x (memS x hx), lt x hx⟩, desc, ok⟩, ?_⟩
      change word t b ++ render t ds = _; rw [wb, ev]; exact congrArg (M :: ·) split

private lemma split_unique {M : ℕ} {a b u v : List ℕ}
    (ha : ∀ x ∈ a, x ≤ M) (hb : ∀ x ∈ b, x ≤ M)
    (hu : ∀ x ∈ u, M < x) (hv : ∀ x ∈ v, M < x) (h : a ++ u = b ++ v) : a = b ∧ u = v := by
  have cut (l r : List ℕ) (small : ∀ x ∈ l, x ≤ M) (large : ∀ x ∈ r, M < x) :
      (l ++ r).takeWhile (fun x => decide (x ≤ M)) = l := by
    rw [takeWhile_append_of_pos (by simpa using small)]
    cases r with
    | nil => simp
    | cons z zs => have hz := large z (by simp); simp [hz.not_ge]
  have both := congrArg (List.takeWhile (fun x : ℕ => decide (x ≤ M))) h
  have eqn := (cut a u ha hu).symm.trans (both.trans (cut b v hb hv))
  exact ⟨eqn, append_cancel_left (eqn ▸ h)⟩

private lemma word_injective {o f a b ds es} (t : Kind) (ha : Valid o f (a :: ds))
    (hb : Valid o f (b :: es)) (h : word t a = word t b) : a = b := by
  have M : a.peak = b.peak := (cons.inj h).1
  have H (x) : x ∈ a.small ↔ x ∈ b.small := by
    by_cases e : x = a.peak
    · have an : x ∉ a.small := fun hx => (ha.2.2.1 x hx).2.ne e
      have bn : x ∉ b.small := fun hx => (hb.2.2.1 x hx).2.ne (e.trans M)
      exact iff_of_false an bn
    · have he := congrArg (fun w : List ℕ => x ∈ w) h
      change (x ∈ a.peak :: tail t a.peak a.small a.dup) =
        (x ∈ b.peak :: tail t b.peak b.small b.dup) at he
      simpa only [mem_block, ← M, e, false_or] using Iff.of_eq he
  have da := ha.2.2.2.1; have db := hb.2.2.2.1
  have small := List.Perm.eq_of_pairwise (fun x y _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) da db
    ((perm_ext_iff_of_nodup da.nodup db.nodup).mpr H)
  have len := congrArg List.length h; simp only [word_len, width, small] at len
  have faithful {a b : Bool} (h : a.toNat = b.toNat) : a = b := by cases a <;> cases b <;> simp_all
  have bit : a.dup = b.dup := faithful (by omega)
  cases a; cases b; simp_all

private lemma render_injective (t : Kind) {o f as bs} (ha : Valid o f as) (hb : Valid o f bs)
    (h : render t as = render t bs) : as = bs := by
  induction as generalizing o f bs with
  | nil => cases bs <;> simp_all [render, word]
  | cons a as ih =>
    cases bs with
    | nil => simp [render, word] at h
    | cons b bs =>
      change a.peak :: (tail t a.peak a.small a.dup ++ render t as) =
        b.peak :: (tail t b.peak b.small b.dup ++ render t bs) at h
      obtain ⟨pk, et⟩ := cons.inj h
      have low {c : Block} {cs} (ok : Valid o f (c :: cs)) (x)
          (hx : x ∈ tail t c.peak c.small c.dup) : x ≤ c.peak := by
        rcases (mem_block ..).mp (mem_cons_of_mem c.peak hx) with rfl | h
        · exact le_rfl
        · exact (ok.2.2.1 x h).2.le
      obtain ⟨tails, rest⟩ := split_unique (low ha) (pk ▸ low hb)
        (render_good t ha.2.2.2.2).2.1 (pk ▸ (render_good t hb.2.2.2.2).2.1) et
      have e := word_injective t ha hb (cons.injEq .. |>.mpr ⟨pk, tails⟩)
      subst b; rw [ih ha.2.2.2.2 hb.2.2.2.2 rest]

private abbrev Codes (n : ℕ) := {ds // Valid 0 0 ds ∧ (ds.map width).sum = n}
private abbrev Words (t : Kind) (n : ℕ) := {l // Good t 0 0 l ∧ l.length = n}

private noncomputable def codeEquiv (t n) : Codes n ≃ Words t n := Equiv.ofBijective
  (fun ds => ⟨render t ds.val, render_good t ds.2.1, (render_len ..).trans ds.2.2⟩) ⟨
    fun a b h => Subtype.ext (render_injective t a.2.1 b.2.1 (congrArg Subtype.val h)), by
      rintro ⟨l, good, hl⟩; obtain ⟨ds, hd, eqn⟩ := has_blocks t 0 0 l good
      exact ⟨⟨ds, hd, (render_len t ds).symm.trans ((congrArg List.length eqn).trans hl)⟩,
        Subtype.ext eqn⟩⟩

private noncomputable def wordEquiv (t n) :
    {e : Fin n → ℕ // (∀ i, e i ≤ i) ∧ ∀ p ∈ patterns t, ¬ InvSeqContainsPattern e p} ≃
      Words t n :=
  (listEquiv (R := Rel t) (S := patterns t) (rel_iff t) n).trans
    (Equiv.subtypeEquivRight fun _ => by simp [Good, and_assoc])

private lemma counts (t u : Kind) :
    invSeqAvoidCount (patterns t) = invSeqAvoidCount (patterns u) := by
  funext n; exact Nat.card_congr (((wordEquiv t n).trans (codeEquiv t n).symm).trans
    ((codeEquiv u n).trans (wordEquiv u n).symm))

end SixPatternBlocks

open SixPatternBlocks in
/-- **Five I-Wilf-equivalent sets of six patterns containing $000$, $010$ and $120$.** Write
length-3 patterns as digit strings ($101$ is the pattern $(1, 0, 1)$) and let $|I_n(B)|$ be the
number of inversion sequences of length $n$ that avoid every pattern in the set $B$. For a pattern
$\tau$ let $A_\tau = \{000, 010, 100, 101, 120, \tau\}$ and $B_\tau = \{000, 010, 100, 110, 120,
\tau\}$, and let $C = \{000, 010, 101, 110, 120, 201\}$. Then for every $n \ge 0$,
$|I_n(A_{201})| = |I_n(A_{210})| = |I_n(B_{201})| = |I_n(B_{210})| = |I_n(C)|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 13 (`integers-2024-A76-thm-13`). -/
public theorem invSeq_wilf_000_010_120_six_class :
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
          : Set (Fin 3 → ℕ)) := by
  exact ⟨counts .earlyDown .earlyUp, counts .earlyUp .lateDown,
    counts .lateDown .lateUp, counts .lateUp .bottom⟩

end MetaMathlibExt
