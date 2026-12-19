/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Sharp Frobenius-moment separation thresholds for partitions through size 24 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def part (v : List ℕ) : Prop :=
  (∀ a ∈ v, 0 < a) ∧ v.Pairwise (· ≥ ·)

private def mom (v : List ℕ) (k : ℕ) : ℤ :=
  ((List.range v.length).map
      (fun j ↦
        let a := v[j]!;
        if j < a then
          ((2 * (a - j - 1) + 1 : ℕ) : ℤ) ^ k -
            (-((2 * ((v.countP (fun x ↦ j < x)) - j - 1) + 1 : ℕ) : ℤ)) ^ k
        else 0)).sum

private def sameM (i : ℕ) (v w : List ℕ) : Prop :=
  ∀ j : Fin i, mom v (j.val + 2) = mom w (j.val + 2)

private def exceptions : Fin 3 → List (List ℕ × List ℕ) :=
  ![[([4, 1, 1], [3, 3]), ([3, 1, 1, 1], [2, 2, 2])],
    [([7, 4, 2, 2], [6, 6, 1, 1, 1]), ([6, 3, 2, 2, 2], [5, 5, 2, 1, 1, 1]),
      ([5, 2, 2, 2, 2, 2], [4, 4, 2, 2, 1, 1, 1])],
    [([8, 4, 4, 4, 1, 1, 1, 1], [7, 7, 2, 2, 2, 2, 2])]]

private def bound : Fin 3 → ℕ :=
  ![6, 15, 24]

private def genP : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, m, _ => if m = 0 then [[]] else []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | f + 1, m + 1, c + 1 =>
    genP f (m + 1) c ++
      (if c ≤ m then (genP f (m - c) (c + 1)).map (fun l ↦ (c + 1) :: l) else [])

private theorem complete (v : List ℕ) (m cap fuel : ℕ) (en : m + cap ≤ fuel) (pv : part v)
    (h : v.sum = m) (hcap : ∀ a ∈ v, a ≤ cap) : v ∈ genP fuel m cap := by
  induction fuel generalizing v m cap with
  | zero =>
    have z : m = 0 := by omega
    rw [z] at h ⊢;
    cases v with
    | nil => simp [genP]
    | cons a l => have hp := pv.1 a (by simp); simp only [List.sum_cons] at h; omega
  | succ f ih =>
    cases m with
    | zero =>
      cases v with
      | nil => simp [genP]
      | cons a l => have hp := pv.1 a (by simp); simp only [List.sum_cons] at h; omega
    | succ m =>
      cases cap with
      | zero =>
        cases v with
        | nil => simp at h
        | cons a l => have b := hcap a (by simp); have z := pv.1 a (by simp); omega
      | succ c =>
        rw [genP, List.mem_append]; by_cases small : ∀ a ∈ v, a ≤ c
        · exact Or.inl (ih v _ _ (by omega) pv h small)
        · right; push Not at small; rcases small with ⟨a, ha, hlt⟩;
          cases v with
          | nil => simp at ha
          | cons b
            l =>
            have ba : b ≥ a := by
              rcases List.mem_cons.mp ha with rfl | hh
              · rfl
              · exact (List.pairwise_cons.mp pv.2).1 a hh
            have bc := hcap b (by simp)
            have eq : b = c + 1 := by omega
            subst b; simp only [List.sum_cons] at h;
            simp only [show c ≤ m by omega, ↓reduceIte]; apply List.mem_map.mpr;
            refine
              ⟨l,
                ih l (m - c) (c + 1) (by omega)
                  ⟨fun a ha ↦ pv.1 a (by simp [ha]), (List.pairwise_cons.mp pv.2).2⟩
                  (by omega) (fun a ha ↦ hcap a (by simp [ha])),
                rfl⟩

private def lvl (n : ℕ) :=
  if n ≤ 6 then 1 else if n ≤ 15 then 2 else 3

private def key (n : ℕ) (v : List ℕ) : ℕ :=
  let a := mom v 2;
  let b := if n ≤ 6 then 0 else mom v 3;
  let d := if n ≤ 15 then 0 else mom v 4;
  ((a + 257 * b + 257 ^ 2 * d) % 16777213).toNat

private def normP (v : List ℕ) :=
  let a := exceptions 0 ++ exceptions 1 ++ exceptions 2;
  ((a.find? (fun p ↦ p.2 == v)).map Prod.fst).getD v

private def checkB (l : List (ℕ × List ℕ)) : Bool :=
  match l with
  | [] => true
  | z :: xs => xs.all (fun w ↦ w.2 == z.2)

private def tree : ℕ → List (ℕ × List ℕ) → Bool
  | 0, l => checkB l
  | k + 1, l =>
    match l with
    | [] => true
    | [_] => true
    | x :: y :: xs =>
      let a := x :: y :: xs;
      let f := fun p : ℕ × List ℕ ↦ p.1.testBit k;
      tree k (a.filter f) && tree k (a.filter (fun x ↦ !f x))

private theorem uniform (l : List (ℕ × List ℕ)) (h : checkB l = true) (a b : ℕ × List ℕ)
    (ha : a ∈ l) (hb : b ∈ l) : a.2 = b.2 := by
  cases l with
  | nil => simp at ha
  | cons z
    xs =>
    have f (p : ℕ × List ℕ) (hp : p ∈ z :: xs) : p.2 = z.2 := by
      rcases List.mem_cons.mp hp with rfl | hh
      · rfl
      · exact beq_iff_eq.mp (List.all_eq_true.mp h p hh)
    exact (f a ha).trans (f b hb).symm

private theorem uniqueK (k : ℕ) (l : List (ℕ × List ℕ)) (h : tree k l = true)
    (a b : ℕ × List ℕ) (ha : a ∈ l) (hb : b ∈ l) (e : a.1 = b.1) : a.2 = b.2 := by
  induction k generalizing l with
  | zero => exact uniform l h a b ha hb
  | succ k ih =>
    cases l with
    | nil => simp at ha
    | cons x xs =>
      cases xs with
      | nil => simp_all
      | cons y ys =>
        simp only [tree, Bool.and_eq_true] at h; by_cases c : a.1.testBit k = true
        · exact ih _ h.1 (List.mem_filter.mpr ⟨ha, c⟩) (List.mem_filter.mpr ⟨hb, e ▸ c⟩)
        · exact
            ih _ h.2 (List.mem_filter.mpr ⟨ha, by simpa using c⟩)
              (List.mem_filter.mpr ⟨hb, by simpa [← e] using c⟩)

private def data (n : ℕ) :=
  (genP (n + n) n n).map (fun v ↦ (key n v, normP v))

private theorem ck0 : tree 24 (data 0) = true := by decide +kernel

private theorem ck1 : tree 24 (data 1) = true := by decide +kernel

private theorem ck2 : tree 24 (data 2) = true := by decide +kernel

private theorem ck3 : tree 24 (data 3) = true := by decide +kernel

private theorem ck4 : tree 24 (data 4) = true := by decide +kernel

private theorem ck5 : tree 24 (data 5) = true := by decide +kernel

private theorem ck6 : tree 24 (data 6) = true := by decide +kernel

private theorem ck7 : tree 24 (data 7) = true := by decide +kernel

private theorem ck8 : tree 24 (data 8) = true := by decide +kernel

private theorem ck9 : tree 24 (data 9) = true := by decide +kernel

private theorem ck10 : tree 24 (data 10) = true := by decide +kernel

private theorem ck11 : tree 24 (data 11) = true := by decide +kernel

private theorem ck12 : tree 24 (data 12) = true := by decide +kernel

private theorem ck13 : tree 24 (data 13) = true := by decide +kernel

private theorem ck14 : tree 24 (data 14) = true := by decide +kernel

private theorem ck15 : tree 24 (data 15) = true := by decide +kernel

private theorem ck16 : tree 24 (data 16) = true := by decide +kernel

private theorem ck17 : tree 24 (data 17) = true := by decide +kernel

private theorem ck18 : tree 24 (data 18) = true := by decide +kernel

private theorem ck19 : tree 24 (data 19) = true := by decide +kernel

private theorem ck20 : tree 24 (data 20) = true := by decide +kernel

private theorem ck21 : tree 24 (data 21) = true := by decide +kernel

private theorem ck22 : tree 24 (data 22) = true := by decide +kernel

private theorem ck23 : tree 24 (data 23) = true := by decide +kernel

private theorem ck24 : tree 24 (data 24) = true := by decide +kernel

private theorem enough (n : Fin 25) : tree 24 (data n.val) = true := by
  fin_cases n
  · exact ck0
  · exact ck1
  · exact ck2
  · exact ck3
  · exact ck4
  · exact ck5
  · exact ck6
  · exact ck7
  · exact ck8
  · exact ck9
  · exact ck10
  · exact ck11
  · exact ck12
  · exact ck13
  · exact ck14
  · exact ck15
  · exact ck16
  · exact ck17
  · exact ck18
  · exact ck19
  · exact ck20
  · exact ck21
  · exact ck22
  · exact ck23
  · exact ck24

private theorem keyEq (n : ℕ) (a b : List ℕ) (h : sameM (lvl n) a b) : key n a = key n b := by
  unfold key; by_cases p : n ≤ 6
  · simp only [p, show n ≤ 15 by omega, ↓reduceIte]; rw [h ⟨0, by simp [lvl, p]⟩]
  by_cases q : n ≤ 15
  · simp only [p, q, ↓reduceIte]; rw [h ⟨0, by simp [lvl, p, q]⟩, h ⟨1, by simp [lvl, p, q]⟩]
  · simp only [p, q, ↓reduceIte];
    rw [h ⟨0, by simp [lvl, p, q]⟩, h ⟨1, by simp [lvl, p, q]⟩, h ⟨2, by simp [lvl, p, q]⟩]

private theorem canon (n : Fin 25) (a b : List ℕ) (pa : part a) (pb : part b)
    (ea : a.sum = n.val) (eb : b.sum = n.val) (h : sameM (lvl n.val) a b) :
    normP a = normP b := by
  have mem (v : List ℕ) (pv : part v) (e : v.sum = n.val) :
    (key n.val v, normP v) ∈ data n.val :=
    List.mem_map.mpr
      ⟨v,
        complete v _ _ _ (by rfl) pv e (fun z hz ↦ by rw [← e]; exact List.le_sum_of_mem hz),
        rfl⟩
  exact uniqueK _ _ (enough n) _ _ (mem a pa ea) (mem b pb eb) (keyEq _ _ _ h)

private def pool : Fin 12 → List ℕ :=
  ![[4, 1, 1], [3, 3], [3, 1, 1, 1], [2, 2, 2], [7, 4, 2, 2], [6, 6, 1, 1, 1],
    [6, 3, 2, 2, 2], [5, 5, 2, 1, 1, 1], [5, 2, 2, 2, 2, 2], [4, 4, 2, 2, 1, 1, 1],
    [8, 4, 4, 4, 1, 1, 1, 1], [7, 7, 2, 2, 2, 2, 2]]

private def pairs :=
  exceptions 0 ++ exceptions 1 ++ exceptions 2

private theorem matchPool (p : List ℕ) :
    normP p = p ∨ ∃ i j : Fin 12, p = pool i ∧ normP p = pool j := by
  have member (a b : List ℕ) (h : (a, b) ∈ pairs) :
    (∃ i : Fin 12, a = pool i) ∧ ∃ j : Fin 12, b = pool j := by
    have hh :
      pairs.all (fun p ↦ decide ((∃ i : Fin 12, p.1 = pool i) ∧ ∃ j : Fin 12, p.2 = pool j)) =
        true :=
      by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hh _ h)
  cases h : pairs.find? (fun a ↦ a.2 == p) with
  | none => left; change ((pairs.find? _).map Prod.fst).getD p = p; rw [h]; rfl
  | some z =>
    right
    have e : z.2 = p :=
      beq_iff_eq.mp (List.find?_some (p := fun a : List ℕ × List ℕ ↦ a.2 == p) h);
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := member z.1 z.2 (List.mem_of_find?_eq_some h);
    refine ⟨j, i, e.symm.trans hj, ?_⟩; change ((pairs.find? _).map Prod.fst).getD p = _;
    rw [h]; exact hi

private theorem onlyPool {a b : List ℕ} (ne : a ≠ b) (h : normP a = normP b) :
    ∃ i j : Fin 12, a = pool i ∧ b = pool j := by
  rcases matchPool a with ha | ⟨i, j, hi, hj⟩ <;> rcases matchPool b with hb | ⟨r, t, hr, ht⟩
  · exact False.elim (ne (ha.symm.trans (h.trans hb)))
  · exact ⟨t, r, ha.symm.trans (h.trans ht), hr⟩
  · exact ⟨i, j, hi, hb.symm.trans (h.symm.trans hj)⟩
  · exact ⟨i, r, hi, hr⟩

private theorem monotone (m n : ℕ) (h : m ≤ n) (x y : List ℕ) (eq : sameM n x y) :
    sameM m x y := fun j ↦ eq ⟨j.val, lt_of_lt_of_le j.isLt h⟩

private theorem collided (t : Fin 3) (x y : List ℕ) (px : part x) (py : part y)
    (hxy : x.sum = y.sum) (h : x.sum ≤ bound t) (ne : x ≠ y) :
    sameM (t.val + 1) x y ↔ (x, y) ∈ exceptions t ∨ (y, x) ∈ exceptions t := by
  have top : bound t ≤ 24 := (by
  decide +kernel : ∀ t : Fin 3, bound t ≤ 24) t
  let n : Fin 25 := ⟨x.sum, by omega⟩; constructor
  · intro eq;
    have comp : lvl n.val ≤ t.val + 1 :=
      (by decide +kernel : ∀ n : Fin 25, ∀ t : Fin 3, n.val ≤ bound t → lvl n.val ≤ t.val + 1)
        n t h
    have nc := canon n x y px py rfl hxy.symm (monotone _ _ comp _ _ eq);
    obtain ⟨a, b, rfl, rfl⟩ := onlyPool ne nc
    have c :
      ∀ t : Fin 3,
        ∀ a b : Fin 12,
          (pool a).sum = (pool b).sum →
            (pool a).sum ≤ bound t →
              pool a ≠ pool b →
                (∀ j : Fin (t.val + 1), mom (pool a) (j.val + 2) = mom (pool b) (j.val + 2)) →
                  (pool a, pool b) ∈ exceptions t ∨ (pool b, pool a) ∈ exceptions t :=
      by intro t; fin_cases t <;> decide +kernel
    exact c t a b hxy h ne eq
  · intro p;
    have listCert :
      ∀ t : Fin 3,
        (exceptions t).all
            (fun p ↦
              decide (∀ j : Fin (t.val + 1), mom p.1 (j.val + 2) = mom p.2 (j.val + 2))) =
          true :=
      by decide +kernel
    have cert (t : Fin 3) (p : List ℕ × List ℕ) (hp : p ∈ exceptions t) :
      (∀ j : Fin (t.val + 1), mom p.1 (j.val + 2) = mom p.2 (j.val + 2)) :=
      of_decide_eq_true (List.all_eq_true.mp (listCert t) _ hp)
    rcases p with p | p
    · exact cert t _ p
    · exact fun j ↦ (cert t _ p j).symm

private theorem firstFor (t : Fin 3) :
    (exceptions t).length = (![2, 3, 1] : Fin 3 → ℕ) t ∧
      ∀ p ∈ exceptions t,
        part p.1 ∧
          part p.2 ∧
            p.1 ≠ p.2 ∧ p.1.sum = bound t ∧ p.2.sum = bound t ∧ sameM (t.val + 1) p.1 p.2 := by
  have h :
    ∀ t : Fin 3,
      (exceptions t).all
          (fun p ↦
            decide
              (p.1.all (fun a ↦ 0 < a) ∧
                p.1.Pairwise (· ≥ ·) ∧
                  p.2.all (fun a ↦ 0 < a) ∧
                    p.2.Pairwise (· ≥ ·) ∧
                      p.1 ≠ p.2 ∧
                        p.1.sum = bound t ∧
                          p.2.sum = bound t ∧
                            (∀ j : Fin (t.val + 1),
                              mom p.1 (j.val + 2) = mom p.2 (j.val + 2)))) =
        true :=
    by decide +kernel
  refine
    ⟨(by decide +kernel : ∀ t : Fin 3, (exceptions t).length = (![2, 3, 1] : Fin 3 → ℕ) t) t,
      ?_⟩;
  intro p hp;
  obtain ⟨h1, h2, h3, h4, h5⟩ := of_decide_eq_true (List.all_eq_true.mp (h t) p hp);
  exact
    ⟨⟨fun a ha ↦ of_decide_eq_true (List.all_eq_true.mp h1 a ha), h2⟩,
      ⟨fun a ha ↦ of_decide_eq_true (List.all_eq_true.mp h3 a ha), h4⟩, h5⟩

private theorem weight0 : (genP 0 0 0).all (fun v ↦ decide (mom v 1 = 2 * (0 : ℤ))) = true :=
  by decide +kernel

private theorem weight1 : (genP 2 1 1).all (fun v ↦ decide (mom v 1 = 2 * (1 : ℤ))) = true :=
  by decide +kernel

private theorem weight2 : (genP 4 2 2).all (fun v ↦ decide (mom v 1 = 2 * (2 : ℤ))) = true :=
  by decide +kernel

private theorem weight3 : (genP 6 3 3).all (fun v ↦ decide (mom v 1 = 2 * (3 : ℤ))) = true :=
  by decide +kernel

private theorem weight4 : (genP 8 4 4).all (fun v ↦ decide (mom v 1 = 2 * (4 : ℤ))) = true :=
  by decide +kernel

private theorem weight5 : (genP 10 5 5).all (fun v ↦ decide (mom v 1 = 2 * (5 : ℤ))) = true :=
  by decide +kernel

private theorem weight6 : (genP 12 6 6).all (fun v ↦ decide (mom v 1 = 2 * (6 : ℤ))) = true :=
  by decide +kernel

private theorem weight7 : (genP 14 7 7).all (fun v ↦ decide (mom v 1 = 2 * (7 : ℤ))) = true :=
  by decide +kernel

private theorem weight8 : (genP 16 8 8).all (fun v ↦ decide (mom v 1 = 2 * (8 : ℤ))) = true :=
  by decide +kernel

private theorem weight9 : (genP 18 9 9).all (fun v ↦ decide (mom v 1 = 2 * (9 : ℤ))) = true :=
  by decide +kernel

private theorem weight10 :
    (genP 20 10 10).all (fun v ↦ decide (mom v 1 = 2 * (10 : ℤ))) = true := by decide +kernel

private theorem weight11 :
    (genP 22 11 11).all (fun v ↦ decide (mom v 1 = 2 * (11 : ℤ))) = true := by decide +kernel

private theorem weight12 :
    (genP 24 12 12).all (fun v ↦ decide (mom v 1 = 2 * (12 : ℤ))) = true := by decide +kernel

private theorem weight13 :
    (genP 26 13 13).all (fun v ↦ decide (mom v 1 = 2 * (13 : ℤ))) = true := by decide +kernel

private theorem weight14 :
    (genP 28 14 14).all (fun v ↦ decide (mom v 1 = 2 * (14 : ℤ))) = true := by decide +kernel

private theorem weight15 :
    (genP 30 15 15).all (fun v ↦ decide (mom v 1 = 2 * (15 : ℤ))) = true := by decide +kernel

private theorem weight16 :
    (genP 32 16 16).all (fun v ↦ decide (mom v 1 = 2 * (16 : ℤ))) = true := by decide +kernel

private theorem weight17 :
    (genP 34 17 17).all (fun v ↦ decide (mom v 1 = 2 * (17 : ℤ))) = true := by decide +kernel

private theorem weight18 :
    (genP 36 18 18).all (fun v ↦ decide (mom v 1 = 2 * (18 : ℤ))) = true := by decide +kernel

private theorem weight19 :
    (genP 38 19 19).all (fun v ↦ decide (mom v 1 = 2 * (19 : ℤ))) = true := by decide +kernel

private theorem weight20 :
    (genP 40 20 20).all (fun v ↦ decide (mom v 1 = 2 * (20 : ℤ))) = true := by decide +kernel

private theorem weight21 :
    (genP 42 21 21).all (fun v ↦ decide (mom v 1 = 2 * (21 : ℤ))) = true := by decide +kernel

private theorem weight22 :
    (genP 44 22 22).all (fun v ↦ decide (mom v 1 = 2 * (22 : ℤ))) = true := by decide +kernel

private theorem weight23 :
    (genP 46 23 23).all (fun v ↦ decide (mom v 1 = 2 * (23 : ℤ))) = true := by decide +kernel

private theorem weight24 :
    (genP 48 24 24).all (fun v ↦ decide (mom v 1 = 2 * (24 : ℤ))) = true := by decide +kernel

private theorem weight (v : List ℕ) (pv : part v) (le : v.sum ≤ 24) :
    mom v 1 = 2 * (v.sum : ℤ) := by
  let n : Fin 25 := ⟨v.sum, by omega⟩;
  have w :
    ∀ j : Fin 25,
      (genP (j.val + j.val) j.val j.val).all (fun v ↦ decide (mom v 1 = 2 * (j.val : ℤ))) =
        true := by
    intro j; fin_cases j
    · exact weight0
    · exact weight1
    · exact weight2
    · exact weight3
    · exact weight4
    · exact weight5
    · exact weight6
    · exact weight7
    · exact weight8
    · exact weight9
    · exact weight10
    · exact weight11
    · exact weight12
    · exact weight13
    · exact weight14
    · exact weight15
    · exact weight16
    · exact weight17
    · exact weight18
    · exact weight19
    · exact weight20
    · exact weight21
    · exact weight22
    · exact weight23
    · exact weight24
  exact
    of_decide_eq_true
      (List.all_eq_true.mp (w n) v
        (complete _ _ _ _ (by rfl) pv rfl (fun a ha ↦ List.le_sum_of_mem ha)))

private theorem separates (x y : List ℕ) (px : part x) (py : part y) (sz : x.sum = y.sum)
    (h : x.sum ≤ 24) (eq : sameM 4 x y) : x = y := by
  by_contra ne;
  have hc := (collided 2 x y px py sz h ne).mp (monotone 3 4 (by
  decide) _ _ eq)
  have ex : exceptions 2 = [(pool 10, pool 11)] := rfl; rw [ex] at hc;
  simp only [List.mem_singleton, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (by decide +kernel : mom (pool 10) 5 ≠ mom (pool 11) 5) (eq (3 : Fin 4))
  · exact (by decide +kernel : mom (pool 11) 5 ≠ mom (pool 10) 5) (eq (3 : Fin 4))

/-- **Sharp Frobenius-moment separation thresholds for partitions through size 24**

For a partition let $a_i,b_i$ be the arm and leg lengths at its diagonal cells.
Set $M_k=\sum_i((2a_i+1)^k-(-2b_i-1)^k)$, so $M_1=2|\lambda|$. Among partitions
of the same size, the first repetition of $M_2$ is at size six, with two unordered
pairs. The first for $(M_2,M_3)$ is at size fifteen, with three pairs. For
$(M_2,M_3,M_4)$ it occurs at size twenty-four for just one pair:
$(8,4,4,4,1,1,1,1)$ and $(7,7,2,2,2,2,2)$. Both give $(48,0,7056,0)$ for the first
four moments. Their fifth moments are $1525488$ and $1064688$, respectively.
The five moments distinguish all partitions through size twenty-four.

Source: Don Zagier, [Partitions, quasimodular forms, and the Bloch–Okounkov theorem](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/s11139-015-9730-8/bloch-okounkov-print.pdf#page=7),
§3, pp. 350–351, Frobenius coordinates and signed power sums in (19)–(21). The
thresholds and multiplicities through size twenty-four are derived here. -/
public theorem sharp_separation_by_frobenius_moments_for_partitions_through_size_twenty_four :
    let part (v : List ℕ) : Prop := (∀ a ∈ v, 0 < a) ∧ v.Pairwise (· ≥ ·)
    let mom (v : List ℕ) (k : ℕ) : ℤ :=
      ((List.range v.length).map
          (fun j ↦
            let a := v[j]!;
            if j < a then
              ((2 * (a - j - 1) + 1 : ℕ) : ℤ) ^ k -
                (-((2 * ((v.countP (fun x ↦ j < x)) - j - 1) + 1 : ℕ) : ℤ)) ^ k
            else 0)).sum
    let sameM (i : ℕ) (v w : List ℕ) : Prop :=
      ∀ j : Fin i, mom v (j.val + 2) = mom w (j.val + 2)
    let exceptions : Fin 3 → List (List ℕ × List ℕ) :=
      ![[([4, 1, 1], [3, 3]), ([3, 1, 1, 1], [2, 2, 2])],
        [([7, 4, 2, 2], [6, 6, 1, 1, 1]), ([6, 3, 2, 2, 2], [5, 5, 2, 1, 1, 1]),
          ([5, 2, 2, 2, 2, 2], [4, 4, 2, 2, 1, 1, 1])],
        [([8, 4, 4, 4, 1, 1, 1, 1], [7, 7, 2, 2, 2, 2, 2])]]
    let bound : Fin 3 → ℕ := ![6, 15, 24]
    (∀ t : Fin 3,
        ∀ x y : List ℕ,
          part x →
            part y →
              x.sum = y.sum →
                x.sum ≤ bound t →
                  x ≠ y →
                    (sameM (t.val + 1) x y ↔ (x, y) ∈ exceptions t ∨ (y, x) ∈ exceptions t)) ∧
      (∀ t : Fin 3,
          (exceptions t).length = (![2, 3, 1] : Fin 3 → ℕ) t ∧
            ∀ p ∈ exceptions t,
              part p.1 ∧
                part p.2 ∧
                  p.1 ≠ p.2 ∧
                    p.1.sum = bound t ∧ p.2.sum = bound t ∧ sameM (t.val + 1) p.1 p.2) ∧
        (∀ x : List ℕ, part x → x.sum ≤ 24 → mom x 1 = 2 * (x.sum : ℤ)) ∧
          (∀ x y : List ℕ,
              part x → part y → x.sum = y.sum → x.sum ≤ 24 → sameM 4 x y → x = y) ∧
            (∀ j : Fin 5,
              mom [8, 4, 4, 4, 1, 1, 1, 1] (j.val + 1) =
                  (![48, 0, 7056, 0, 1525488] : Fin 5 → ℤ) j ∧
                mom [7, 7, 2, 2, 2, 2, 2] (j.val + 1) =
                  (![48, 0, 7056, 0, 1064688] : Fin 5 → ℤ) j) := by
  intro part mom sameM exceptions bound
  refine ⟨collided, firstFor, weight, separates, ?_⟩; dsimp only [mom]; decide +kernel

end MetaMathlibExt
