/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.Avoid2313124
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fintype

/-!
# Block fountains and vincular pattern avoidance

For each row above the base, record its left endpoint plus its height minus one,
and its exclusive right endpoint. Taken in opposite orders these give the values
and positions of the entries which are not left-to-right maxima of the permutation.

Source: Gil, Xu and Zhu, *Odd-Indexed Fibonacci Numbers via Pattern-Avoiding Permutations*,
Proposition 6, pp. 9–10, <https://math.colgate.edu/~integers/z79/z79.pdf#page=9>.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted

/-- The vincular pattern `2143`: a classical `2143`
occurrence at positions `i₁ < i₂ < i₃ < i₄` with
`i₂ = i₁ + 1`, i.e. `σ(i₁ + 1) < σ(i₁) < σ(i₄) < σ(i₃)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 1 (vincular
pattern `2143`). -/
def HasVincular2143 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i i' j k : Fin n, i'.val = i.val + 1 ∧ i' < j ∧ j < k ∧
    σ i' < σ i ∧ σ i < σ k ∧ σ k < σ j

/-- Rows of coins stacked on a row occupying the positions
`a, …, a + l - 1`: each further row `(a', l')` is a nonempty
contiguous block whose coin at position `p` rests on the
coins at positions `p` and `p + 1` of the row beneath, i.e.
`a ≤ a'` and `a' + l' + 1 ≤ a + l` (a row at height `h`
is drawn shifted right by `h/2`). A block `n`-fountain is a
list `rows` with `IsBlockFountainAbove 0 n rows`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Section 3.1
(block `n`-fountains). -/
def IsBlockFountainAbove : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | _, _, [] => True
  | a, l, (a', l') :: rows =>
      a ≤ a' ∧ 1 ≤ l' ∧ a' + l' + 1 ≤ a + l ∧ IsBlockFountainAbove a' l' rows

namespace FountainEncoding

-- The positions and values of the nonrecords, in increasing order. The shifted
-- value at rank i lies strictly before every nonrecord position.
private structure Code (n : ℕ) where
  count : ℕ
  pos : Fin count → Fin n
  val : Fin count → Fin n
  pos_inc : StrictMono pos
  val_inc : StrictMono val
  separated : ∀ i j, (val i).val < (pos j).val + i.val

private abbrev Rows (n : ℕ) := {r : List (ℕ × ℕ) // IsBlockFountainAbove 0 n r}
private abbrev Avoider (n : ℕ) :=
  {w : Equiv.Perm (Fin n) // ¬ HasPattern w pat321 ∧ ¬ HasVincular2143 w}

private lemma valid_rows {a l} (r : List (ℕ × ℕ)) : IsBlockFountainAbove a l r ↔
    (∀ i : Fin r.length, 0 < (r.get i).2 ∧ a ≤ (r.get i).1 ∧ (r.get i).1 + (r.get i).2 < a + l) ∧
    (∀ i j : Fin r.length, i < j → (r.get i).1 ≤ (r.get j).1 ∧
      (r.get j).1 + (r.get j).2 < (r.get i).1 + (r.get i).2) := by
  induction r generalizing a l with
  | nil => simp [IsBlockFountainAbove]
  | cons x r ih =>
    rcases x with ⟨b, k⟩
    simp only [IsBlockFountainAbove, ih, List.length_cons, Fin.forall_fin_succ, List.get_cons_zero,
      Fin.succ_pos, true_implies, Fin.succ_lt_succ_iff, Fin.not_lt_zero,
      false_implies, true_and]
    constructor
    · rintro ⟨ab, hk, bd, rest, mono⟩
      refine ⟨⟨⟨by omega, ab, by omega⟩, fun i => ?_⟩, fun i => ?_, mono⟩
      · have h := rest i; exact ⟨h.1, ab.trans h.2.1, h.2.2.trans (by omega)⟩
      · exact (rest i).2
    · rintro ⟨⟨first, all⟩, step, mono⟩
      exact ⟨first.2.1, first.1, by omega, fun i => ⟨(all i).1, step i⟩, mono⟩

private lemma rank_gap {s n} {f : Fin s → Fin n} (inc : StrictMono f) {i j : Fin s} (h : i ≤ j) :
    (f i).val + j.val ≤ (f j).val + i.val := by
  have add (k : ℕ) (hk : i.val + k < s) : (f i).val + k ≤ (f ⟨i.val + k, hk⟩).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      have prev := ih (by omega)
      have nxt := inc (show (⟨i.val + k, by omega⟩ : Fin s) < ⟨i.val + (k + 1), hk⟩ by
        exact Nat.lt_succ_self _)
      omega
  have hj := j.isLt; change i.val ≤ j.val at h
  have e : i.val + (j.val - i.val) = j.val := by omega
  have b := add (j.val - i.val) (by omega); simp only [e, Fin.eta] at b; omega

private lemma rank_le {s n} {f : Fin s → Fin n} (inc : StrictMono f) (i : Fin s) :
    i.val ≤ (f i).val := by
  let z : Fin s := ⟨0, by have := i.isLt; omega⟩
  have h := rank_gap inc (i := z) (j := i) (Nat.zero_le _)
  change (f z).val + i.val ≤ (f i).val + 0 at h; omega

private def encode {n} (r : Rows n) : Code n := by
  let a (i : Fin r.val.length) := (r.val.get i).1
  let e (i : Fin r.val.length) := (r.val.get i).1 + (r.val.get i).2
  have bound := ((valid_rows r.val).mp r.prop).1
  have mono := ((valid_rows r.val).mp r.prop).2
  have small (i) : e i < n := by simpa [e] using (bound i).2.2
  have left {i j : Fin r.val.length} (h : i ≤ j) : a i ≤ a j := by
    rcases lt_or_eq_of_le h with h | rfl
    · exact (mono _ _ h).1
    · rfl
  have right (i : Fin r.val.length) : a i < e i := by exact Nat.lt_add_of_pos_right (bound i).1
  have below (i j) : a i < e j := by
    rcases le_or_gt i j with h | h
    · exact (left h).trans_lt (right j)
    · exact (right i).trans (mono _ _ h).2
  let pos (i : Fin r.val.length) : Fin n := ⟨e i.rev, small _⟩
  have pi : StrictMono pos := fun i j h => (mono _ _ (Fin.rev_lt_rev.mpr h)).2
  have vbound (i : Fin r.val.length) : a i + i.val < n := by
    let z : Fin r.val.length := ⟨0, by have := i.isLt; omega⟩
    have h := rank_gap pi (i := z) (j := i) (Nat.zero_le _)
    have lt := below i z.rev; have lim := (pos i).isLt
    change e z.rev + i.val ≤ (pos i).val + 0 at h; omega
  exact ⟨r.val.length, pos, fun i => ⟨a i + i.val, vbound i⟩,
    pi, fun i j h => by change a i + i.val < a j + j.val; have := left h.le; omega,
    fun i j => by change a i + i.val < e j.rev + i.val; have := below i j.rev; omega⟩

private def decode {n} (c : Code n) : Rows n := by
  let a (i : Fin c.count) := (c.val i).val - i.val
  let e (i : Fin c.count) := (c.pos i.rev).val
  have lo (i) : a i < e i := by
    dsimp [a, e]; have := c.separated i i.rev; have := rank_le c.val_inc i; omega
  let row (i : Fin c.count) := (a i, e i - a i)
  refine ⟨List.ofFn row, (valid_rows _).mpr ?_⟩
  constructor
  · intro i; let k : Fin c.count := ⟨i.val, by simpa using i.isLt⟩
    change _ < _ ∧ _ ≤ _ ∧ _ < _
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    change 0 < e k - a k ∧ 0 ≤ a k ∧ a k + (e k - a k) < 0 + n
    have lt := lo k; have lim : e k < n := (c.pos k.rev).isLt; omega
  · intro i j h
    let k : Fin c.count := ⟨i.val, by simpa using i.isLt⟩
    let t : Fin c.count := ⟨j.val, by simpa using j.isLt⟩
    have lt : k < t := h
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    change a k ≤ a t ∧ a t + (e t - a t) < a k + (e k - a k)
    have hi := lo k; have hj := lo t; have l := rank_gap c.val_inc lt.le
    have r := c.pos_inc (Fin.rev_lt_rev.mpr lt); change e t < e k at r
    dsimp only [a] at *; omega

private lemma decode_encode {n} (r : Rows n) : decode (encode r) = r := by
  apply Subtype.ext
  apply List.ext_getElem
  · simp [decode, encode]
  · intro i hi hj; have sz := ((valid_rows r.val).mp r.prop).1 ⟨i, hj⟩
    simp only [decode, encode, List.getElem_ofFn, List.get_eq_getElem, Fin.val_mk, Fin.rev_rev,
      Nat.add_sub_cancel, Nat.add_sub_cancel_left, Prod.mk.eta]

private lemma code_ext {n} {c d : Code n} (h : c.count = d.count)
    (p : ∀ i j, i.val = j.val → c.pos i = d.pos j)
    (v : ∀ i j, i.val = j.val → c.val i = d.val j) : c = d := by
  cases c; cases d; dsimp at *; subst_vars; congr 1 <;> funext i
  · exact p i i rfl
  · exact v i i rfl

private lemma encode_decode {n} (c : Code n) : encode (decode c) = c := by
  have len : (decode c).val.length = c.count := List.length_ofFn
  apply code_ext len
  · intro i j eqn
    have tr : (⟨i.rev.val, by rw [← len]; exact i.rev.isLt⟩ : Fin c.count) = j.rev := by
      apply Fin.ext; simp only [Fin.val_rev]
      change (decode c).val.length - (_ + 1) = _; rw [len, eqn]
    simp only [encode, decode, List.get_eq_getElem, List.getElem_ofFn]
    let k : Fin c.count := ⟨i.rev.val, by rw [← len]; exact i.rev.isLt⟩
    apply Fin.ext
    change (c.val k).val - k.val + ((c.pos k.rev).val - ((c.val k).val - k.val)) = (c.pos j).val
    change k = j.rev at tr; rw [tr, Fin.rev_rev]
    have h := c.separated j.rev j; have b := rank_le c.val_inc j.rev; omega
  · intro i j eqn; simp only [encode, decode, List.get_eq_getElem, List.getElem_ofFn]
    apply Fin.ext; have tr : (⟨i.val, by rw [← len]; exact i.isLt⟩ : Fin c.count) = j := Fin.ext eqn
    change (c.val ⟨i.val, by rw [← len]; exact i.isLt⟩).val - i.val + i.val = (c.val j).val
    rw [tr, eqn]; have := rank_le c.val_inc j; omega


open Finset

private def vals {s n} (f : Fin s → Fin n) := univ.image f

private lemma in_vals {s n} {f : Fin s → Fin n} {x} : x ∈ vals f ↔ ∃ i, f i = x := by simp [vals]

private lemma vals_size {s n} {f : Fin s → Fin n} (inc : StrictMono f) : (vals f).card = s := by
  rw [vals, card_image_of_injective _ inc.injective, card_univ, Fintype.card_fin]

private lemma rank_below {n s} (v : Fin s → Fin n) (inc : StrictMono v) (i) :
    ((Iio (v i)) \ vals v).card + i.val = (v i).val := by
  have eq : Iio (v i) ∩ vals v = (Iio i).image v := by
    ext x; simp only [mem_inter, mem_Iio, in_vals, mem_image]; constructor
    · rintro ⟨lt, j, rfl⟩; exact ⟨j, inc.lt_iff_lt.mp lt, rfl⟩
    · rintro ⟨j, lt, rfl⟩; exact ⟨inc lt, j, rfl⟩
  have h := card_sdiff_add_card_inter (Iio (v i)) (vals v)
  rwa [eq, card_image_of_injective _ inc.injective, Fin.card_Iio, Fin.card_Iio] at h

private def Matches {n} (c : Code n) (w : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, w (c.pos i) = c.val i) ∧ StrictMonoOn w (↑(vals c.pos) : Set (Fin n))ᶜ

private lemma maps_iff {n} {c : Code n} {w : Equiv.Perm (Fin n)} (mat : Matches c w) (x) :
    w x ∈ vals c.val ↔ x ∈ vals c.pos := by
  simp only [in_vals]; constructor
  · rintro ⟨i, e⟩; exact ⟨i, w.injective ((mat.1 i).trans e)⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, (mat.1 i).symm⟩

private lemma exists_match {n} (c : Code n) : ∃ w, Matches c w := by
  classical
  let A := vals c.pos; let B := vals c.val
  have ac : A.card = c.count := vals_size c.pos_inc
  have bc : B.card = c.count := vals_size c.val_inc
  let PA := A.orderIsoOfFin ac
  let on (x : A) := c.val (PA.symm x)
  have cp : Aᶜ.card = Bᶜ.card := by rw [card_compl, card_compl, ac, bc]
  let rest := (Aᶜ.orderIsoOfFin cp).symm.trans (Bᶜ.orderIsoOfFin rfl)
  let f (x : Fin n) := if h : x ∈ A then on ⟨x, h⟩ else (rest ⟨x, mem_compl.mpr h⟩).val
  have stays (x) : f x ∈ B ↔ x ∈ A := by
    dsimp only [f]; split <;> rename_i h
    · exact iff_of_true (in_vals.mpr ⟨_, rfl⟩) h
    · exact iff_of_false (mem_compl.mp (rest _).prop) h
  have inject : Function.Injective f := by
    intro x y eqn
    have iff := (stays x).symm.trans (eqn ▸ stays y)
    by_cases h : x ∈ A
    · have h' := iff.mp h; simp only [f, dite_eq_left h, dite_eq_left h', on] at eqn
      exact congrArg Subtype.val (PA.symm.injective (c.val_inc.injective eqn))
    · have h' := mt iff.mpr h; simp only [f, dite_eq_right h, dite_eq_right h'] at eqn
      exact congrArg Subtype.val (rest.injective (Subtype.ext eqn))
  refine ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inject), ?_, ?_⟩
  · intro i; change f (c.pos i) = c.val i
    have h : c.pos i ∈ A := in_vals.mpr ⟨i, rfl⟩
    rw [show f (c.pos i) = on ⟨_, h⟩ by simp [f, h]]
    apply congrArg c.val; apply PA.symm_apply_eq.mpr; apply Subtype.ext
    exact congrFun (orderEmbOfFin_unique ac (fun j => in_vals.mpr ⟨j, rfl⟩) c.pos_inc) i
  · intro x hx y hy lt; change f x < f y
    simp only [f, dite_eq_right (show x ∉ A from hx), dite_eq_right (show y ∉ A from hy)]
    apply rest.strictMono
    exact lt

private lemma match_unique {n} {c : Code n} {w v : Equiv.Perm (Fin n)} (hw : Matches c w)
    (hv : Matches c v) : w = v := by
  classical
  let A := (vals c.pos)ᶜ; let B := (vals c.val)ᶜ
  have ab : B.card = A.card := by simp [A, B, card_compl, vals_size c.pos_inc, vals_size c.val_inc]
  let p := A.orderEmbOfFin rfl
  have uniq {u : Equiv.Perm (Fin n)} (m : Matches c u) :
      (fun i => u (p i)) = B.orderEmbOfFin ab := by
    apply orderEmbOfFin_unique ab
    · intro i; apply mem_compl.mpr; rw [maps_iff m]; exact mem_compl.mp (A.orderEmbOfFin_mem rfl i)
    · intro i j lt; exact m.2 (mem_compl.mp (A.orderEmbOfFin_mem rfl i))
        (mem_compl.mp (A.orderEmbOfFin_mem rfl j)) (p.strictMono lt)
  apply Equiv.ext; intro x
  by_cases h : x ∈ vals c.pos
  · obtain ⟨i, rfl⟩ := in_vals.mp h; exact (hw.1 i).trans (hv.1 i).symm
  · have incl : x ∈ Set.range p := by
      rw [show Set.range p = _ from A.range_orderEmbOfFin rfl]; exact mem_compl.mpr h
    obtain ⟨i, rfl⟩ := incl; exact congrFun ((uniq hw).trans (uniq hv).symm) i

private def nonrecords {n} (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ∃ j < i, w i < w j

private lemma nonrec_iff {n} {w : Equiv.Perm (Fin n)} {i} :
    i ∈ nonrecords w ↔ ∃ j < i, w i < w j := by
  simp [nonrecords]

private lemma records_rise {n} (w : Equiv.Perm (Fin n)) {a b} (hb : b ∉ nonrecords w) (lt : a < b) :
    w a < w b := by
  exact lt_of_not_ge fun le =>
    hb (nonrec_iff.mpr ⟨a, lt, lt_of_le_of_ne le (w.injective.ne lt.ne.symm)⟩)

private lemma lows_rise {n} (w : Equiv.Perm (Fin n)) (free : ¬HasPattern w pat321) {a b}
    (ha : a ∈ nonrecords w) (lt : a < b) : w a < w b := by
  obtain ⟨j, ja, wa⟩ := nonrec_iff.mp ha
  exact lt_of_not_ge fun le => free ((hasPattern_pat321_iff w).mpr
    ⟨j, a, b, ja, lt, lt_of_le_of_ne le (w.injective.ne lt.ne.symm), wa⟩)

-- The entry immediately before the first nonrecord is above every nonrecord
-- value. If a later nonrecord exceeded it, its earlier, larger witness and the
-- first descent would give a vincular 2143.
private lemma earliest_cap {n} (w : Avoider n) {x} (hx : x ∈ nonrecords w.val)
    (first : ∀ j ∈ nonrecords w.val, x ≤ j) : ∃ r : Fin n, r.val + 1 = x.val ∧
    ∀ k ∈ nonrecords w.val, w.val k < w.val r := by
  obtain ⟨t, tx, inv⟩ := nonrec_iff.mp hx
  let r : Fin n := ⟨x.val - 1, by have := x.isLt; omega⟩
  have rx : r.val + 1 = x.val := by change x.val - 1 + 1 = _; omega
  have lt : r < x := by omega
  have rr : r ∉ nonrecords w.val := fun h => (first _ h).not_gt lt
  have wx : w.val x < w.val r := by
    rcases lt_or_eq_of_le (show t ≤ r by change t.val ≤ x.val - 1;omega) with tl | eq
    · exact inv.trans (records_rise w.val rr tl)
    · exact eq ▸ inv
  refine ⟨r, rx, ?_⟩; intro k hk
  by_contra! le
  have rk := lt.trans_le (first k hk)
  have wk := lt_of_le_of_ne le (w.val.injective.ne rk.ne)
  obtain ⟨j, jk, large⟩ := nonrec_iff.mp hk
  have xj : x < j := by
    by_contra! early
    rcases lt_or_eq_of_le early with early | eq
    · have jr : j ≤ r := by change j.val ≤ r.val; omega
      rcases lt_or_eq_of_le jr with jl | eq
      · exact (records_rise _ rr jl).not_gt (wk.trans large)
      · subst j; exact large.not_ge le
    · subst j; exact large.not_ge (wx.le.trans le)
  exact w.prop.2 ⟨r, x, j, k, rx.symm, xj, jk, wx, wk, large⟩

private noncomputable def fromPerm {n} (w : Avoider n) : Code n := by
  let A := nonrecords w.val
  let f := A.orderEmbOfFin rfl
  have inc : StrictMono (fun i => w.val (f i)) := fun i j h =>
    lows_rise w.val w.prop.1 (A.orderEmbOfFin_mem rfl i) (f.strictMono h)
  refine ⟨A.card, f, fun i => w.val (f i), f.strictMono, inc, ?_⟩
  intro i j
  have jne := j.isLt
  let zero : Fin A.card := ⟨0, by omega⟩
  let x := f zero
  have first (t) (ht : t ∈ A) : x ≤ t := by
    obtain ⟨k, ek⟩ := (show t ∈ Set.range f from by
      rw [show Set.range f = _ from A.range_orderEmbOfFin rfl]; exact ht)
    rw [← ek]; exact f.monotone (Nat.zero_le _)
  have xm : x ∈ nonrecords w.val := A.orderEmbOfFin_mem rfl zero
  obtain ⟨r, rx, cap⟩ := earliest_cap w xm first
  let v (k) := w.val (f k)
  have rank := rank_below v inc i
  have bound := card_le_card_of_injOn (s := Iio (v i) \ vals v) (t := Iio r) w.val.symm (by
    intro y hy; obtain ⟨yl, no⟩ := mem_sdiff.mp hy
    have clean : w.val.symm y ∉ A := by
      intro h; obtain ⟨k, ek⟩ := (show w.val.symm y ∈ Set.range f from by
        rw [show Set.range f = _ from A.range_orderEmbOfFin rfl]; exact h)
      exact no (in_vals.mpr ⟨k, by dsimp [v];rw [ek, w.val.apply_symm_apply]⟩)
    apply mem_Iio.mpr; by_contra! le
    have yr := (mem_Iio.mp yl).trans (cap (f i) (A.orderEmbOfFin_mem rfl i))
    rcases lt_or_eq_of_le le with lt | eq
    · have h := records_rise w.val clean lt; rw [w.val.apply_symm_apply] at h; exact h.not_gt yr
    · have h := congrArg w.val eq; rw [w.val.apply_symm_apply] at h; exact yr.ne h.symm
    ) w.val.symm.injective.injOn
  rw [Fin.card_Iio] at bound; have xj := first _ (A.orderEmbOfFin_mem rfl j)
  change x.val ≤ (f j).val at xj; change r.val + 1 = x.val at rx
  change (v i).val < (f j).val + i.val; omega


private lemma from_positions {n} (w : Avoider n) : vals (fromPerm w).pos = nonrecords w.val :=
  image_orderEmbOfFin_univ _ rfl

private lemma original_matches {n} (w : Avoider n) : Matches (fromPerm w) w.val := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [from_positions]; exact fun _ _ _ hb lt => records_rise _ hb lt

-- There are v_i - i complementary values below v_i. Separation makes this fewer
-- than the number of record positions before the first marked position. Their
-- last value therefore exceeds every marked value.
private lemma cap_of_code {n} {c : Code n} {w : Equiv.Perm (Fin n)} (mat : Matches c w)
    (start : Fin c.count) (hz : start.val = 0) :
    ∃ r : Fin n, r.val + 1 = (c.pos start).val ∧ ∀ i, c.val i < w r := by
  let x := c.pos start
  have lo := c.separated start start; rw [hz, Nat.add_zero] at lo
  let r : Fin n := ⟨x.val - 1, by have := x.isLt; omega⟩
  have rx : r.val + 1 = x.val := by change x.val - 1 + 1 = x.val; change _ < x.val at lo; omega
  have out {z : Fin n} (le : z ≤ r) : z ∉ vals c.pos := by
    intro h; obtain ⟨j, rfl⟩ := in_vals.mp h
    have e : start ≤ j := by change start.val ≤ j.val; omega
    have xj : x ≤ c.pos j := c.pos_inc.monotone e; omega
  refine ⟨r, rx, ?_⟩; intro i; by_contra! low
  have neq : w r ≠ c.val i := by
    intro eqn; exact out le_rfl ((maps_iff mat _).mp (in_vals.mpr ⟨i, eqn.symm⟩))
  have strict := lt_of_le_of_ne low neq
  have bound := card_le_card_of_injOn (s := Iic r) (t := Iio (c.val i) \ vals c.val) w (by
    intro y hy; have le := mem_Iic.mp hy
    refine mem_sdiff.mpr ⟨mem_Iio.mpr (?_ : w y < c.val i), fun h => out le ((maps_iff mat y).mp h)⟩
    rcases lt_or_eq_of_le le with lt | rfl
    · exact (mat.2 (out lt.le) (out le_rfl) lt).trans strict
    · exact strict) w.injective.injOn
  rw [Fin.card_Iic] at bound; have rank := rank_below c.val c.val_inc i
  have sep := c.separated i start; change _ < x.val + _ at sep; omega

private lemma match_avoid {n} {c : Code n} {w : Equiv.Perm (Fin n)} (mat : Matches c w) :
    nonrecords w = vals c.pos ∧ ¬ HasPattern w pat321 ∧ ¬ HasVincular2143 w := by
  classical
  let A := vals c.pos
  have incLow : StrictMonoOn w (A : Set _) := by
    intro x hx y hy lt; obtain ⟨i, rfl⟩ := in_vals.mp hx; obtain ⟨j, rfl⟩ := in_vals.mp hy
    rw [mat.1, mat.1]; exact c.val_inc (c.pos_inc.lt_iff_lt.mp lt)
  have cap (x : Fin n) (hx : x ∈ A) : ∃ r : Fin n, r < x ∧ r ∉ A ∧
      (∀ z ∈ A, r.val + 1 ≤ z.val) ∧ ∀ z ∈ A, w z < w r := by
    obtain ⟨j, rfl⟩ := in_vals.mp hx
    let zero : Fin c.count := ⟨0, by have := j.isLt;omega⟩
    obtain ⟨r, rx, all⟩ := cap_of_code mat zero rfl
    have first (t) (h : t ∈ A) : r.val + 1 ≤ t.val := by
      obtain ⟨i, rfl⟩ := in_vals.mp h; rw [rx]
      exact c.pos_inc.monotone (show zero ≤ i from Nat.zero_le _)
    have rj : r < c.pos j := by have := first _ (in_vals.mpr ⟨j, rfl⟩); omega
    refine ⟨r, rj, fun h => by have := first _ h; omega, first, ?_⟩
    intro z hz; obtain ⟨i, rfl⟩ := in_vals.mp hz; rw [mat.1]; exact all i
  have actual : nonrecords w = A := by
    ext k; constructor
    · intro h; by_contra off; obtain ⟨j, lt, inv⟩ := nonrec_iff.mp h
      by_cases jA : j ∈ A
      · obtain ⟨r, rj, notR, _, hi⟩ := cap j jA
        exact inv.not_ge ((hi j jA).trans (mat.2 notR off (rj.trans lt))).le
      · exact inv.not_gt (mat.2 jA off lt)
    · intro h; obtain ⟨r, rk, _, _, hi⟩ := cap k h; exact nonrec_iff.mpr ⟨r, rk, hi k h⟩
  refine ⟨actual, ?_, ?_⟩
  · intro bad; obtain ⟨i, j, k, ij, jk, kj, ji⟩ := (hasPattern_pat321_iff _).mp bad
    have low {a b : Fin n} (lt : a < b) (inv : w b < w a) : b ∈ A :=
      actual ▸ nonrec_iff.mpr ⟨a, lt, inv⟩
    exact kj.not_gt (incLow (low ij ji) (low jk kj) jk)
  · rintro ⟨i, i', j, k, adj, ij, jk, inv, ik, kj⟩
    have ii' : i < i' := by omega
    have ka : k ∈ A := actual ▸ nonrec_iff.mpr ⟨j, jk, kj⟩
    have ia : i' ∈ A := actual ▸ nonrec_iff.mpr ⟨i, ii', inv⟩
    have top : i ∉ A := fun h => inv.not_gt (incLow h ia ii')
    obtain ⟨r, _, ra, first, hi⟩ := cap i' ia
    have ri : r ≤ i := by have := first i' ia; omega
    have le : w r ≤ w i := by
      rcases lt_or_eq_of_le ri with lt | rfl
      · exact (mat.2 ra top lt).le
      · rfl
    exact ik.not_ge ((hi k ka).le.trans le)

private lemma rebuild_code {n} {c : Code n} (w : Avoider n) (mat : Matches c w.val) :
    fromPerm w = c := by
  have eqn := (match_avoid mat).1
  have sz : (nonrecords w.val).card = c.count :=
    (congrArg Finset.card eqn).trans (vals_size c.pos_inc)
  have order : c.pos = (nonrecords w.val).orderEmbOfFin sz :=
    orderEmbOfFin_unique sz (fun j => eqn ▸ in_vals.mpr ⟨j, rfl⟩) c.pos_inc
  have positions (i : Fin (fromPerm w).count) (j : Fin c.count) (eq : i.val = j.val) :
      (fromPerm w).pos i = c.pos j := by
    rw [congrFun order j]; exact orderEmbOfFin_eq_orderEmbOfFin_iff.mpr eq
  exact code_ext sz positions fun i j eq => (congrArg w.val (positions i j eq)).trans (mat.1 j)

private noncomputable def avoiderEquiv (n : ℕ) : Avoider n ≃ Code n :=
  Equiv.ofBijective fromPerm ⟨by
    intro a b e; apply Subtype.ext; apply match_unique (original_matches a)
    rw [e]; exact original_matches b, by
    intro c; obtain ⟨w, m⟩ := exists_match c
    let p : Avoider n := ⟨w, (match_avoid m).2⟩
    exact ⟨p, rebuild_code p m⟩⟩

private def rowsEquiv (n : ℕ) : Rows n ≃ Code n where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

end FountainEncoding
/-- **Proposition 6**: the block `n`-fountains (see
`IsBlockFountainAbove`) are in bijection with
`Sₙ(321, 2143)` (vincular `2143`).

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Proposition 6. -/
theorem blockFountain_equiv_avoid_321_vincular2143 (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ({rows : List (ℕ × ℕ) // IsBlockFountainAbove 0 n rows} ≃
      {σ : Equiv.Perm (Fin n) // ¬ HasPattern σ pat321 ∧ ¬ HasVincular2143 σ}) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ⟨(FountainEncoding.rowsEquiv (m+1)).trans (FountainEncoding.avoiderEquiv (m+1)).symm⟩

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
