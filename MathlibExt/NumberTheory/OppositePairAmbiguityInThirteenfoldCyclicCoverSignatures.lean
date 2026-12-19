/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Inverting branch signatures in degree thirteen
-/
namespace CyclicCoverSignatures
open Finset
private def mult (v : Fin 12 → ℚ) (n : Fin 12) : ℚ :=
  ∑ j : Fin 12, (((13 - (n.val + 1) * (j.val + 1) % 13) % 13 : ℕ) : ℚ) * v j

private def total (v : Fin 12 → ℚ) : ℚ :=
  ∑ j, v j

private def oddPart (v : Fin 12 → ℚ) (r : Fin 6) : ℚ :=
  v ⟨r.val, by omega⟩ - v ⟨11 - r.val, by omega⟩

private lemma evalMult (v : Fin 12 → ℚ) (j : Fin 12) :
    mult v j =
      (![12 * v 0 + 11 * v 1 + 10 * v 2 + 9 * v 3 + 8 * v 4 + 7 * v 5 + 6 * v 6 +
                      5 * v 7 +
                    4 * v 8 +
                  3 * v 9 +
                2 * v 10 +
              1 * v 11,
            11 * v 0 + 9 * v 1 + 7 * v 2 + 5 * v 3 + 3 * v 4 + 1 * v 5 + 12 * v 6 +
                      10 * v 7 +
                    8 * v 8 +
                  6 * v 9 +
                4 * v 10 +
              2 * v 11,
            10 * v 0 + 7 * v 1 + 4 * v 2 + 1 * v 3 + 11 * v 4 + 8 * v 5 + 5 * v 6 +
                      2 * v 7 +
                    12 * v 8 +
                  9 * v 9 +
                6 * v 10 +
              3 * v 11,
            9 * v 0 + 5 * v 1 + 1 * v 2 + 10 * v 3 + 6 * v 4 + 2 * v 5 + 11 * v 6 +
                      7 * v 7 +
                    3 * v 8 +
                  12 * v 9 +
                8 * v 10 +
              4 * v 11,
            8 * v 0 + 3 * v 1 + 11 * v 2 + 6 * v 3 + 1 * v 4 + 9 * v 5 + 4 * v 6 +
                      12 * v 7 +
                    7 * v 8 +
                  2 * v 9 +
                10 * v 10 +
              5 * v 11,
            7 * v 0 + 1 * v 1 + 8 * v 2 + 2 * v 3 + 9 * v 4 + 3 * v 5 + 10 * v 6 +
                      4 * v 7 +
                    11 * v 8 +
                  5 * v 9 +
                12 * v 10 +
              6 * v 11,
            6 * v 0 + 12 * v 1 + 5 * v 2 + 11 * v 3 + 4 * v 4 + 10 * v 5 + 3 * v 6 +
                      9 * v 7 +
                    2 * v 8 +
                  8 * v 9 +
                1 * v 10 +
              7 * v 11,
            5 * v 0 + 10 * v 1 + 2 * v 2 + 7 * v 3 + 12 * v 4 + 4 * v 5 + 9 * v 6 +
                      1 * v 7 +
                    6 * v 8 +
                  11 * v 9 +
                3 * v 10 +
              8 * v 11,
            4 * v 0 + 8 * v 1 + 12 * v 2 + 3 * v 3 + 7 * v 4 + 11 * v 5 + 2 * v 6 +
                      6 * v 7 +
                    10 * v 8 +
                  1 * v 9 +
                5 * v 10 +
              9 * v 11,
            3 * v 0 + 6 * v 1 + 9 * v 2 + 12 * v 3 + 2 * v 4 + 5 * v 5 + 8 * v 6 +
                      11 * v 7 +
                    1 * v 8 +
                  4 * v 9 +
                7 * v 10 +
              10 * v 11,
            2 * v 0 + 4 * v 1 + 6 * v 2 + 8 * v 3 + 10 * v 4 + 12 * v 5 + 1 * v 6 +
                      3 * v 7 +
                    5 * v 8 +
                  7 * v 9 +
                9 * v 10 +
              11 * v 11,
            1 * v 0 + 2 * v 1 + 3 * v 2 + 4 * v 3 + 5 * v 4 + 6 * v 5 + 7 * v 6 +
                      8 * v 7 +
                    9 * v 8 +
                  10 * v 9 +
                11 * v 10 +
              12 * v 11] :
          Fin 12 → ℚ)
        j :=
  by fin_cases j <;> norm_num [mult, Fin.sum_univ_succ, Fin.isValue] <;> ring

private lemma recover (v : Fin 12 → ℚ) (h : ∀ j, mult v j = 0) : ∀ r, oddPart v r = 0 := by
  simp_rw [evalMult] at h
  have h0 :
    12 * v 0 + 11 * v 1 + 10 * v 2 + 9 * v 3 + 8 * v 4 + 7 * v 5 + 6 * v 6 + 5 * v 7 +
              4 * v 8 +
            3 * v 9 +
          2 * v 10 +
        1 * v 11 =
      0 :=
    h 0
  have h1 :
    11 * v 0 + 9 * v 1 + 7 * v 2 + 5 * v 3 + 3 * v 4 + 1 * v 5 + 12 * v 6 + 10 * v 7 +
              8 * v 8 +
            6 * v 9 +
          4 * v 10 +
        2 * v 11 =
      0 :=
    h 1
  have h2 :
    10 * v 0 + 7 * v 1 + 4 * v 2 + 1 * v 3 + 11 * v 4 + 8 * v 5 + 5 * v 6 + 2 * v 7 +
              12 * v 8 +
            9 * v 9 +
          6 * v 10 +
        3 * v 11 =
      0 :=
    h 2
  have h3 :
    9 * v 0 + 5 * v 1 + 1 * v 2 + 10 * v 3 + 6 * v 4 + 2 * v 5 + 11 * v 6 + 7 * v 7 +
              3 * v 8 +
            12 * v 9 +
          8 * v 10 +
        4 * v 11 =
      0 :=
    h 3
  have h4 :
    8 * v 0 + 3 * v 1 + 11 * v 2 + 6 * v 3 + 1 * v 4 + 9 * v 5 + 4 * v 6 + 12 * v 7 +
              7 * v 8 +
            2 * v 9 +
          10 * v 10 +
        5 * v 11 =
      0 :=
    h 4
  have h5 :
    7 * v 0 + 1 * v 1 + 8 * v 2 + 2 * v 3 + 9 * v 4 + 3 * v 5 + 10 * v 6 + 4 * v 7 +
              11 * v 8 +
            5 * v 9 +
          12 * v 10 +
        6 * v 11 =
      0 :=
    h 5
  have h6 :
    6 * v 0 + 12 * v 1 + 5 * v 2 + 11 * v 3 + 4 * v 4 + 10 * v 5 + 3 * v 6 + 9 * v 7 +
              2 * v 8 +
            8 * v 9 +
          1 * v 10 +
        7 * v 11 =
      0 :=
    h 6
  have h7 :
    5 * v 0 + 10 * v 1 + 2 * v 2 + 7 * v 3 + 12 * v 4 + 4 * v 5 + 9 * v 6 + 1 * v 7 +
              6 * v 8 +
            11 * v 9 +
          3 * v 10 +
        8 * v 11 =
      0 :=
    h 7
  have h8 :
    4 * v 0 + 8 * v 1 + 12 * v 2 + 3 * v 3 + 7 * v 4 + 11 * v 5 + 2 * v 6 + 6 * v 7 +
              10 * v 8 +
            1 * v 9 +
          5 * v 10 +
        9 * v 11 =
      0 :=
    h 8
  have h9 :
    3 * v 0 + 6 * v 1 + 9 * v 2 + 12 * v 3 + 2 * v 4 + 5 * v 5 + 8 * v 6 + 11 * v 7 +
              1 * v 8 +
            4 * v 9 +
          7 * v 10 +
        10 * v 11 =
      0 :=
    h 9
  have h10 :
    2 * v 0 + 4 * v 1 + 6 * v 2 + 8 * v 3 + 10 * v 4 + 12 * v 5 + 1 * v 6 + 3 * v 7 +
              5 * v 8 +
            7 * v 9 +
          9 * v 10 +
        11 * v 11 =
      0 :=
    h 10
  have h11 :
    1 * v 0 + 2 * v 1 + 3 * v 2 + 4 * v 3 + 5 * v 4 + 6 * v 5 + 7 * v 6 + 8 * v 7 +
              9 * v 8 +
            10 * v 9 +
          11 * v 10 +
        12 * v 11 =
      0 :=
    h 11
  intro r; fin_cases r <;> change v _ - v _ = 0
  · change v 0 - v 11 = 0
    linear_combination
      (1 / 26 : ℚ) * (h0 - h11) + (1 / 26 : ℚ) * (h2 - h9) + (1 / 26 : ℚ) * (h3 - h8) +
        (1 / 26 : ℚ) * (h4 - h7)
  · change v 1 - v 10 = 0
    linear_combination
      (1 / 26 : ℚ) * (h1 - h10) + (-1 / 26 : ℚ) * (h3 - h8) + (-1 / 26 : ℚ) * (h4 - h7) +
        (-1 / 26 : ℚ) * (h5 - h6)
  · change v 2 - v 9 = 0
    linear_combination
      (1 / 26 : ℚ) * (h0 - h11) + (-1 / 26 : ℚ) * (h2 - h9) + (-1 / 26 : ℚ) * (h3 - h8) +
        (1 / 26 : ℚ) * (h5 - h6)
  · change v 3 - v 8 = 0
    linear_combination
      (1 / 26 : ℚ) * (h0 - h11) + (-1 / 26 : ℚ) * (h1 - h10) + (-1 / 26 : ℚ) * (h2 - h9) +
        (1 / 26 : ℚ) * (h3 - h8)
  · change v 4 - v 7 = 0
    linear_combination
      (1 / 26 : ℚ) * (h0 - h11) + (-1 / 26 : ℚ) * (h1 - h10) + (-1 / 26 : ℚ) * (h4 - h7) +
        (1 / 26 : ℚ) * (h5 - h6)
  · change v 5 - v 6 = 0
    linear_combination
      (-1 / 26 : ℚ) * (h1 - h10) + (1 / 26 : ℚ) * (h2 - h9) + (1 / 26 : ℚ) * (h4 - h7) +
        (-1 / 26 : ℚ) * (h5 - h6)

private lemma forward (v : Fin 12 → ℚ) (h : ∀ r, oddPart v r = 0) (ht : total v = 0) :
    ∀ j, mult v j = 0 := by
  have p0 : v 0 = v 11 := sub_eq_zero.mp (h 0)
  have p1 : v 1 = v 10 := sub_eq_zero.mp (h 1)
  have p2 : v 2 = v 9 := sub_eq_zero.mp (h 2)
  have p3 : v 3 = v 8 := sub_eq_zero.mp (h 3)
  have p4 : v 4 = v 7 := sub_eq_zero.mp (h 4)
  have p5 : v 5 = v 6 := sub_eq_zero.mp (h 5)
  simp [total, Fin.sum_univ_succ, Fin.isValue, p0, p1, p2, p3, p4, p5] at ht
  intro j; rw [evalMult]
  fin_cases j <;> simp [Fin.isValue, p0, p1, p2, p3, p4, p5] <;> linarith

private lemma cmp (A B : Fin 12 → ℚ) (h : total A = total B) :
    (∀ j, mult A j = mult B j) ↔ (∀ r, oddPart A r = oddPart B r) := by
  let v := fun j => A j - B j
  have q : ∀ j, mult v j = mult A j - mult B j := by
    intro j
    simp [mult, v, mul_sub, sum_sub_distrib]
  have e : ∀ r, oddPart v r = oddPart A r - oddPart B r := by
    intro r; unfold oddPart
    dsimp [v]; ring
  constructor
  · intro hh r; have z := recover v (fun j => by rw [q, hh, sub_self]) r; rw [e] at z
    exact sub_eq_zero.mp z
  · intro hh j
    have z :=
      forward v (fun r => by rw [e, hh, sub_self])
        (by simpa [total, v, sum_sub_distrib] using sub_eq_zero.mpr h) j
    rw [q] at z; exact sub_eq_zero.mp z

private def units : List ℕ :=
  (List.range 12).map (· + 1)

private def act (u : ℕ) (l : List ℕ) : List ℕ :=
  (units.flatMap fun j => List.replicate ((l.map fun n => u * n % 13).count j) j)

private def least (l : List ℕ) (more : List (List ℕ)) : List ℕ :=
  more.foldl min l

private def repr (l : List ℕ) : List ℕ :=
  least l (units.map fun u => act u l)

private def signature (l : List ℕ) : List ℕ :=
  units.map fun n => (l.map fun x => (13 - n * x % 13) % 13).sum / 13 - 1

private def shape (l : List ℕ) : List ℕ :=
  least (signature l) (units.map fun u => signature (act u l))

private def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, m => (units.filter (m ≤ ·)).flatMap fun a => (words n a).map (a :: ·)

private lemma wordsNodup (n m : ℕ) : (words n m).Nodup := by
  induction n generalizing m with
  | zero => simp [words]
  | succ n ih =>
    have hu : units.Nodup := by decide
    apply List.nodup_flatMap.mpr
    refine
      ⟨fun a _ => (ih a).map (fun t t' e => (List.cons.inj e).2), (hu.filter _).imp ?_⟩
    intro a b hab x hx hy
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t', _, e⟩ := List.mem_map.mp hy
    exact hab (List.cons.inj e).1.symm

private def admits (l : List ℕ) : Prop :=
  l.length = 6 ∧ (∀ a ∈ l, 1 ≤ a ∧ a ≤ 12) ∧ l.Pairwise (· ≤ ·) ∧ l.sum % 13 = 0

private lemma unitMem (a : ℕ) : a ∈ units ↔ 1 ≤ a ∧ a ≤ 12 := by
  cases a with
  | zero => decide
  | succ a => simp [units]

private lemma wordsMem (l : List ℕ) (n m : ℕ) :
    l ∈ words n m ↔
      l.length = n ∧ (∀ a ∈ l, 1 ≤ a ∧ a ≤ 12 ∧ m ≤ a) ∧ l.Pairwise (· ≤ ·) := by
  induction n generalizing m l with
  | zero => simp [words]; grind
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons b
      t =>
      simp only [words, List.mem_flatMap, List.mem_filter, List.mem_map, List.cons.injEq,
        decide_eq_true_eq, unitMem, List.length_cons, Nat.succ_inj, List.pairwise_cons]
      constructor
      · rintro ⟨a, ⟨ha, hm⟩, s, hs, rfl, rfl⟩; obtain ⟨len, hv, ord⟩ := (ih _ _).mp hs
        exact
          ⟨len, by
            simpa using
              And.intro (And.intro ha.1 (And.intro ha.2 hm))
                (fun v ht => ⟨(hv v ht).1, (hv v ht).2.1, le_trans hm (hv v ht).2.2⟩),
            fun x hx => (hv x hx).2.2, ord⟩
      · rintro ⟨len, hv, ho, ord⟩; have hb := hv b List.mem_cons_self
        exact
          ⟨b, ⟨⟨hb.1, hb.2.1⟩, hb.2.2⟩, t,
            (ih _ _).mpr
              ⟨len, fun a ha =>
                ⟨(hv a (List.mem_cons_of_mem _ ha)).1,
                  (hv a (List.mem_cons_of_mem _ ha)).2.1, ho a ha⟩,
                ord⟩,
            rfl, rfl⟩

private def allSix : List (List ℕ) :=
  (words 6 1).filter fun l => l.sum % 13 = 0

private def branch : List (List ℕ) :=
  allSix.filter fun l => repr l = l

private def classShapes (R : List (List ℕ)) :=
  (R.map shape).eraseDups

private def fibers (R : List (List ℕ)) (k : ℕ) :=
  (classShapes R).filter fun s => (R.map shape).count s = k

private lemma allMem (l : List ℕ) : l ∈ allSix ↔ admits l := by
  simp [allSix, wordsMem, admits]; grind

private def reps : List (List ℕ) :=
  [[1, 1, 1, 1, 1, 8], [1, 1, 1, 1, 2, 7], [1, 1, 1, 1, 3, 6], [1, 1, 1, 1, 4, 5],
    [1, 1, 1, 1, 10, 12], [1, 1, 1, 1, 11, 11], [1, 1, 1, 2, 2, 6], [1, 1, 1, 2, 3, 5],
    [1, 1, 1, 2, 4, 4], [1, 1, 1, 2, 9, 12], [1, 1, 1, 2, 10, 11], [1, 1, 1, 3, 3, 4],
    [1, 1, 1, 3, 8, 12], [1, 1, 1, 3, 9, 11], [1, 1, 1, 3, 10, 10], [1, 1, 1, 4, 7, 12],
    [1, 1, 1, 4, 8, 11], [1, 1, 1, 4, 9, 10], [1, 1, 1, 5, 6, 12], [1, 1, 1, 5, 7, 11],
    [1, 1, 1, 5, 8, 10], [1, 1, 1, 5, 9, 9], [1, 1, 1, 6, 6, 11], [1, 1, 1, 6, 7, 10],
    [1, 1, 1, 6, 8, 9], [1, 1, 1, 7, 7, 9], [1, 1, 1, 7, 8, 8], [1, 1, 1, 12, 12, 12],
    [1, 1, 2, 2, 3, 4], [1, 1, 2, 2, 8, 12], [1, 1, 2, 2, 9, 11], [1, 1, 2, 2, 10, 10],
    [1, 1, 2, 3, 7, 12], [1, 1, 2, 3, 8, 11], [1, 1, 2, 3, 9, 10], [1, 1, 2, 4, 6, 12],
    [1, 1, 2, 4, 7, 11], [1, 1, 2, 4, 8, 10], [1, 1, 2, 4, 9, 9], [1, 1, 2, 5, 5, 12],
    [1, 1, 2, 5, 6, 11], [1, 1, 2, 5, 7, 10], [1, 1, 2, 5, 8, 9], [1, 1, 2, 6, 6, 10],
    [1, 1, 2, 6, 7, 9], [1, 1, 2, 6, 8, 8], [1, 1, 2, 11, 12, 12], [1, 1, 3, 3, 7, 11],
    [1, 1, 3, 3, 8, 10], [1, 1, 3, 3, 9, 9], [1, 1, 3, 4, 5, 12], [1, 1, 3, 4, 6, 11],
    [1, 1, 3, 4, 7, 10], [1, 1, 3, 4, 8, 9], [1, 1, 3, 5, 5, 11], [1, 1, 3, 5, 6, 10],
    [1, 1, 3, 5, 7, 9], [1, 1, 3, 6, 6, 9], [1, 1, 3, 6, 7, 8], [1, 1, 3, 10, 12, 12],
    [1, 1, 3, 11, 11, 12], [1, 1, 4, 4, 5, 11], [1, 1, 4, 4, 6, 10], [1, 1, 4, 4, 7, 9],
    [1, 1, 4, 5, 6, 9], [1, 1, 4, 5, 7, 8], [1, 1, 4, 6, 6, 8], [1, 1, 4, 9, 12, 12],
    [1, 1, 4, 10, 11, 12], [1, 1, 5, 5, 6, 8], [1, 1, 5, 8, 12, 12], [1, 1, 5, 9, 11, 12],
    [1, 1, 6, 7, 12, 12], [1, 1, 6, 8, 11, 12], [1, 1, 6, 9, 10, 12],
    [1, 1, 7, 8, 10, 12], [1, 1, 7, 9, 10, 11], [1, 2, 3, 4, 5, 11], [1, 2, 3, 4, 6, 10],
    [1, 2, 3, 4, 7, 9], [1, 2, 3, 5, 6, 9], [1, 2, 3, 10, 11, 12], [1, 2, 4, 9, 11, 12],
    [1, 2, 5, 8, 11, 12], [1, 2, 6, 8, 10, 12], [1, 3, 4, 9, 10, 12]]

private def sigs : List (List ℕ) :=
  [[0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4], [0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4],
    [0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4], [0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4],
    [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3],
    [0, 1, 1, 2, 2, 3, 1, 2, 2, 3, 3, 4], [0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 4],
    [0, 1, 2, 1, 2, 3, 1, 2, 3, 2, 3, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3],
    [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], [0, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 4],
    [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3], [1, 1, 1, 2, 1, 1, 3, 3, 2, 3, 3, 3],
    [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3],
    [1, 1, 2, 1, 1, 2, 2, 3, 3, 2, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3],
    [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3], [1, 1, 1, 1, 2, 1, 3, 2, 3, 3, 3, 3],
    [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], [0, 1, 2, 3, 1, 2, 2, 3, 1, 2, 3, 4],
    [1, 2, 1, 2, 1, 2, 2, 3, 2, 3, 2, 3], [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3],
    [1, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 1, 1, 2, 3, 3, 4],
    [0, 1, 2, 3, 2, 3, 1, 2, 1, 2, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [0, 1, 2, 2, 2, 3, 1, 2, 2, 2, 3, 4], [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3],
    [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 3, 1, 3, 1, 3, 3, 3, 3],
    [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3],
    [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
    [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3], [1, 1, 2, 1, 2, 3, 1, 2, 3, 2, 3, 3],
    [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3],
    [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3], [1, 1, 1, 1, 3, 2, 2, 1, 3, 3, 3, 3],
    [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 1, 3, 2, 2, 2, 3, 3],
    [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 1, 3, 1, 3, 2, 2, 3, 3],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 2, 2, 1, 1, 3, 3, 2, 2, 3, 3],
    [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3], [1, 1, 1, 3, 1, 1, 3, 3, 1, 3, 3, 3],
    [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [1, 2, 2, 2, 1, 2, 2, 3, 2, 2, 2, 3],
    [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3], [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3],
    [1, 1, 2, 3, 2, 2, 2, 2, 1, 2, 3, 3], [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3],
    [1, 1, 1, 2, 2, 1, 3, 2, 2, 3, 3, 3], [1, 1, 1, 3, 2, 2, 2, 2, 1, 3, 3, 3],
    [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3], [1, 2, 2, 1, 2, 2, 2, 2, 3, 2, 2, 3],
    [1, 1, 2, 2, 3, 2, 2, 1, 2, 2, 3, 3], [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3],
    [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3], [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3],
    [1, 1, 3, 2, 2, 2, 2, 2, 2, 1, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3],
    [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
    [1, 1, 1, 2, 3, 2, 2, 1, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3],
    [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
    [1, 2, 1, 3, 2, 2, 2, 2, 1, 3, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
    [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]

private def parts (i : ℕ) : List (List ℕ) :=
  ((words 5 i).map (i :: ·)).filter fun l => l.sum % 13 = 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z1 :
      (parts 1).length = 336 ∧
        ((parts 1).filter (fun l => decide (repr l = l))) =
          [[1, 1, 1, 1, 1, 8], [1, 1, 1, 1, 2, 7], [1, 1, 1, 1, 3, 6], [1, 1, 1, 1, 4, 5],
            [1, 1, 1, 1, 10, 12], [1, 1, 1, 1, 11, 11], [1, 1, 1, 2, 2, 6],
            [1, 1, 1, 2, 3, 5], [1, 1, 1, 2, 4, 4], [1, 1, 1, 2, 9, 12],
            [1, 1, 1, 2, 10, 11], [1, 1, 1, 3, 3, 4], [1, 1, 1, 3, 8, 12],
            [1, 1, 1, 3, 9, 11], [1, 1, 1, 3, 10, 10], [1, 1, 1, 4, 7, 12],
            [1, 1, 1, 4, 8, 11], [1, 1, 1, 4, 9, 10], [1, 1, 1, 5, 6, 12],
            [1, 1, 1, 5, 7, 11], [1, 1, 1, 5, 8, 10], [1, 1, 1, 5, 9, 9],
            [1, 1, 1, 6, 6, 11], [1, 1, 1, 6, 7, 10], [1, 1, 1, 6, 8, 9],
            [1, 1, 1, 7, 7, 9], [1, 1, 1, 7, 8, 8], [1, 1, 1, 12, 12, 12],
            [1, 1, 2, 2, 3, 4], [1, 1, 2, 2, 8, 12], [1, 1, 2, 2, 9, 11],
            [1, 1, 2, 2, 10, 10], [1, 1, 2, 3, 7, 12], [1, 1, 2, 3, 8, 11],
            [1, 1, 2, 3, 9, 10], [1, 1, 2, 4, 6, 12], [1, 1, 2, 4, 7, 11],
            [1, 1, 2, 4, 8, 10], [1, 1, 2, 4, 9, 9], [1, 1, 2, 5, 5, 12],
            [1, 1, 2, 5, 6, 11], [1, 1, 2, 5, 7, 10], [1, 1, 2, 5, 8, 9],
            [1, 1, 2, 6, 6, 10], [1, 1, 2, 6, 7, 9], [1, 1, 2, 6, 8, 8],
            [1, 1, 2, 11, 12, 12], [1, 1, 3, 3, 7, 11], [1, 1, 3, 3, 8, 10],
            [1, 1, 3, 3, 9, 9], [1, 1, 3, 4, 5, 12], [1, 1, 3, 4, 6, 11],
            [1, 1, 3, 4, 7, 10], [1, 1, 3, 4, 8, 9], [1, 1, 3, 5, 5, 11],
            [1, 1, 3, 5, 6, 10], [1, 1, 3, 5, 7, 9], [1, 1, 3, 6, 6, 9],
            [1, 1, 3, 6, 7, 8], [1, 1, 3, 10, 12, 12], [1, 1, 3, 11, 11, 12],
            [1, 1, 4, 4, 5, 11], [1, 1, 4, 4, 6, 10], [1, 1, 4, 4, 7, 9],
            [1, 1, 4, 5, 6, 9], [1, 1, 4, 5, 7, 8], [1, 1, 4, 6, 6, 8],
            [1, 1, 4, 9, 12, 12], [1, 1, 4, 10, 11, 12], [1, 1, 5, 5, 6, 8],
            [1, 1, 5, 8, 12, 12], [1, 1, 5, 9, 11, 12], [1, 1, 6, 7, 12, 12],
            [1, 1, 6, 8, 11, 12], [1, 1, 6, 9, 10, 12], [1, 1, 7, 8, 10, 12],
            [1, 1, 7, 9, 10, 11], [1, 2, 3, 4, 5, 11], [1, 2, 3, 4, 6, 10],
            [1, 2, 3, 4, 7, 9], [1, 2, 3, 5, 6, 9], [1, 2, 3, 10, 11, 12],
            [1, 2, 4, 9, 11, 12], [1, 2, 5, 8, 11, 12], [1, 2, 6, 8, 10, 12],
            [1, 3, 4, 9, 10, 12]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z2 :
      (parts 2).length = 231 ∧ ((parts 2).filter (fun l => decide (repr l = l))) = [] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z3 :
      (parts 3).length = 154 ∧ ((parts 3).filter (fun l => decide (repr l = l))) = [] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z4 :
      (parts 4).length = 99 ∧ ((parts 4).filter (fun l => decide (repr l = l))) = [] := by
    decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z5 :
      (parts 5).length = 61 ∧ ((parts 5).filter (fun l => decide (repr l = l))) = [] := by
    decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z6 :
      (parts 6).length = 36 ∧ ((parts 6).filter (fun l => decide (repr l = l))) = [] := by
    decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z7 :
      (parts 7).length = 20 ∧ ((parts 7).filter (fun l => decide (repr l = l))) = [] := by
    decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z8 :
      (parts 8).length = 8 ∧ ((parts 8).filter (fun l => decide (repr l = l))) = [] := by
    decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z9 :
      (parts 9).length = 4 ∧ ((parts 9).filter (fun l => decide (repr l = l))) = [] := by
    decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z10 :
      (parts 10).length = 3 ∧ ((parts 10).filter (fun l => decide (repr l = l))) = [] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z11 :
      (parts 11).length = 0 ∧ ((parts 11).filter (fun l => decide (repr l = l))) = [] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma z12 :
      (parts 12).length = 0 ∧ ((parts 12).filter (fun l => decide (repr l = l))) = [] :=
    by decide +kernel

set_option maxRecDepth 30000 in
private lemma expand :
    allSix =
      parts 1 ++ parts 2 ++ parts 3 ++ parts 4 ++ parts 5 ++ parts 6 ++ parts 7 ++
                parts 8 ++
              parts 9 ++
            parts 10 ++
          parts 11 ++
        parts 12 := by
  unfold allSix
  change
    List.filter _
        (((words 5 1).map (1 :: ·)) ++ ((words 5 2).map (2 :: ·)) ++
                            ((words 5 3).map (3 :: ·)) ++
                          ((words 5 4).map (4 :: ·)) ++
                        ((words 5 5).map (5 :: ·)) ++
                      ((words 5 6).map (6 :: ·)) ++
                    ((words 5 7).map (7 :: ·)) ++
                  ((words 5 8).map (8 :: ·)) ++
                ((words 5 9).map (9 :: ·)) ++
              ((words 5 10).map (10 :: ·)) ++
            ((words 5 11).map (11 :: ·)) ++
          ((words 5 12).map (12 :: ·))) =
      _
  simp only [List.filter_append, parts]

set_option maxRecDepth 30000 in
private lemma sizes : allSix.length = 952 ∧ branch = reps := by
  constructor
  · simp only [expand, List.length_append, z1.1, z2.1, z3.1, z4.1, z5.1, z6.1, z7.1, z8.1,
      z9.1, z10.1, z11.1, z12.1]
  · simp only [branch, expand, List.filter_append, z1.2, z2.2, z3.2, z4.2, z5.2, z6.2,
      z7.2, z8.2, z9.2, z10.2, z11.2, z12.2]
    rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh0 :
      [[1, 1, 1, 1, 1, 8], [1, 1, 1, 1, 2, 7], [1, 1, 1, 1, 3, 6], [1, 1, 1, 1, 4, 5],
              [1, 1, 1, 1, 10, 12], [1, 1, 1, 1, 11, 11], [1, 1, 1, 2, 2, 6],
              [1, 1, 1, 2, 3, 5]].map
          shape =
        [[0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4], [0, 0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4],
          [0, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4], [0, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4],
          [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3],
          [0, 1, 1, 2, 2, 3, 1, 2, 2, 3, 3, 4], [0, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 4]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh1 :
      [[1, 1, 1, 2, 4, 4], [1, 1, 1, 2, 9, 12], [1, 1, 1, 2, 10, 11], [1, 1, 1, 3, 3, 4],
              [1, 1, 1, 3, 8, 12], [1, 1, 1, 3, 9, 11], [1, 1, 1, 3, 10, 10],
              [1, 1, 1, 4, 7, 12]].map
          shape =
        [[0, 1, 2, 1, 2, 3, 1, 2, 3, 2, 3, 4], [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3],
          [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], [0, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 4],
          [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3], [1, 1, 1, 2, 1, 1, 3, 3, 2, 3, 3, 3],
          [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh2 :
      [[1, 1, 1, 4, 8, 11], [1, 1, 1, 4, 9, 10], [1, 1, 1, 5, 6, 12], [1, 1, 1, 5, 7, 11],
              [1, 1, 1, 5, 8, 10], [1, 1, 1, 5, 9, 9], [1, 1, 1, 6, 6, 11],
              [1, 1, 1, 6, 7, 10]].map
          shape =
        [[1, 1, 2, 1, 1, 2, 2, 3, 3, 2, 3, 3], [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3],
          [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3], [1, 1, 1, 1, 2, 1, 3, 2, 3, 3, 3, 3],
          [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3], [0, 1, 2, 3, 1, 2, 2, 3, 1, 2, 3, 4],
          [1, 2, 1, 2, 1, 2, 2, 3, 2, 3, 2, 3], [1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh3 :
      [[1, 1, 1, 6, 8, 9], [1, 1, 1, 7, 7, 9], [1, 1, 1, 7, 8, 8], [1, 1, 1, 12, 12, 12],
              [1, 1, 2, 2, 3, 4], [1, 1, 2, 2, 8, 12], [1, 1, 2, 2, 9, 11],
              [1, 1, 2, 2, 10, 10]].map
          shape =
        [[1, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 3], [0, 1, 1, 2, 3, 3, 1, 1, 2, 3, 3, 4],
          [0, 1, 2, 3, 2, 3, 1, 2, 1, 2, 3, 4], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
          [0, 1, 2, 2, 2, 3, 1, 2, 2, 2, 3, 4], [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3],
          [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 1, 1, 3, 1, 3, 1, 3, 3, 3, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh4 :
      [[1, 1, 2, 3, 7, 12], [1, 1, 2, 3, 8, 11], [1, 1, 2, 3, 9, 10], [1, 1, 2, 4, 6, 12],
              [1, 1, 2, 4, 7, 11], [1, 1, 2, 4, 8, 10], [1, 1, 2, 4, 9, 9],
              [1, 1, 2, 5, 5, 12]].map
          shape =
        [[1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3],
          [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
          [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3], [1, 1, 2, 1, 2, 3, 1, 2, 3, 2, 3, 3],
          [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh5 :
      [[1, 1, 2, 5, 6, 11], [1, 1, 2, 5, 7, 10], [1, 1, 2, 5, 8, 9], [1, 1, 2, 6, 6, 10],
              [1, 1, 2, 6, 7, 9], [1, 1, 2, 6, 8, 8], [1, 1, 2, 11, 12, 12],
              [1, 1, 3, 3, 7, 11]].map
          shape =
        [[1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3], [1, 1, 1, 1, 3, 2, 2, 1, 3, 3, 3, 3],
          [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 2, 1, 3, 2, 2, 2, 3, 3],
          [1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3], [1, 1, 2, 2, 1, 3, 1, 3, 2, 2, 3, 3],
          [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 2, 2, 1, 1, 3, 3, 2, 2, 3, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh6 :
      [[1, 1, 3, 3, 8, 10], [1, 1, 3, 3, 9, 9], [1, 1, 3, 4, 5, 12], [1, 1, 3, 4, 6, 11],
              [1, 1, 3, 4, 7, 10], [1, 1, 3, 4, 8, 9], [1, 1, 3, 5, 5, 11],
              [1, 1, 3, 5, 6, 10]].map
          shape =
        [[1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3], [1, 1, 1, 3, 1, 1, 3, 3, 1, 3, 3, 3],
          [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [1, 2, 2, 2, 1, 2, 2, 3, 2, 2, 2, 3],
          [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3], [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3],
          [1, 1, 2, 3, 2, 2, 2, 2, 1, 2, 3, 3], [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh7 :
      [[1, 1, 3, 5, 7, 9], [1, 1, 3, 6, 6, 9], [1, 1, 3, 6, 7, 8], [1, 1, 3, 10, 12, 12],
              [1, 1, 3, 11, 11, 12], [1, 1, 4, 4, 5, 11], [1, 1, 4, 4, 6, 10],
              [1, 1, 4, 4, 7, 9]].map
          shape =
        [[1, 1, 1, 2, 2, 1, 3, 2, 2, 3, 3, 3], [1, 1, 1, 3, 2, 2, 2, 2, 1, 3, 3, 3],
          [1, 1, 2, 2, 1, 2, 2, 3, 2, 2, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
          [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3], [1, 2, 2, 1, 2, 2, 2, 2, 3, 2, 2, 3],
          [1, 1, 2, 2, 3, 2, 2, 1, 2, 2, 3, 3], [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh8 :
      [[1, 1, 4, 5, 6, 9], [1, 1, 4, 5, 7, 8], [1, 1, 4, 6, 6, 8], [1, 1, 4, 9, 12, 12],
              [1, 1, 4, 10, 11, 12], [1, 1, 5, 5, 6, 8], [1, 1, 5, 8, 12, 12],
              [1, 1, 5, 9, 11, 12]].map
          shape =
        [[1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3], [1, 1, 2, 1, 2, 2, 2, 2, 3, 2, 3, 3],
          [1, 1, 3, 2, 2, 2, 2, 2, 2, 1, 3, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
          [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [1, 2, 1, 2, 2, 2, 2, 2, 2, 3, 2, 3],
          [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh9 :
      [[1, 1, 6, 7, 12, 12], [1, 1, 6, 8, 11, 12], [1, 1, 6, 9, 10, 12],
              [1, 1, 7, 8, 10, 12], [1, 1, 7, 9, 10, 11], [1, 2, 3, 4, 5, 11],
              [1, 2, 3, 4, 6, 10], [1, 2, 3, 4, 7, 9]].map
          shape =
        [[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3],
          [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3],
          [1, 1, 1, 2, 3, 2, 2, 1, 2, 3, 3, 3], [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3],
          [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
-- The kernel verifies all branch and signature multiplicities in this part of the census.
private lemma sh10 :
      [[1, 2, 3, 5, 6, 9], [1, 2, 3, 10, 11, 12], [1, 2, 4, 9, 11, 12],
              [1, 2, 5, 8, 11, 12], [1, 2, 6, 8, 10, 12], [1, 3, 4, 9, 10, 12]].map
          shape =
        [[1, 2, 1, 3, 2, 2, 2, 2, 1, 3, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
          [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
          [1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]] :=
    by decide +kernel

set_option maxRecDepth 30000 in
private lemma allShapes : reps.map shape = sigs := by
  change
    ([[1, 1, 1, 1, 1, 8], [1, 1, 1, 1, 2, 7], [1, 1, 1, 1, 3, 6], [1, 1, 1, 1, 4, 5],
                                [1, 1, 1, 1, 10, 12], [1, 1, 1, 1, 11, 11],
                                [1, 1, 1, 2, 2, 6], [1, 1, 1, 2, 3, 5]] ++
                              [[1, 1, 1, 2, 4, 4], [1, 1, 1, 2, 9, 12],
                                [1, 1, 1, 2, 10, 11], [1, 1, 1, 3, 3, 4],
                                [1, 1, 1, 3, 8, 12], [1, 1, 1, 3, 9, 11],
                                [1, 1, 1, 3, 10, 10], [1, 1, 1, 4, 7, 12]] ++
                            [[1, 1, 1, 4, 8, 11], [1, 1, 1, 4, 9, 10],
                              [1, 1, 1, 5, 6, 12], [1, 1, 1, 5, 7, 11],
                              [1, 1, 1, 5, 8, 10], [1, 1, 1, 5, 9, 9],
                              [1, 1, 1, 6, 6, 11], [1, 1, 1, 6, 7, 10]] ++
                          [[1, 1, 1, 6, 8, 9], [1, 1, 1, 7, 7, 9], [1, 1, 1, 7, 8, 8],
                            [1, 1, 1, 12, 12, 12], [1, 1, 2, 2, 3, 4],
                            [1, 1, 2, 2, 8, 12], [1, 1, 2, 2, 9, 11],
                            [1, 1, 2, 2, 10, 10]] ++
                        [[1, 1, 2, 3, 7, 12], [1, 1, 2, 3, 8, 11], [1, 1, 2, 3, 9, 10],
                          [1, 1, 2, 4, 6, 12], [1, 1, 2, 4, 7, 11], [1, 1, 2, 4, 8, 10],
                          [1, 1, 2, 4, 9, 9], [1, 1, 2, 5, 5, 12]] ++
                      [[1, 1, 2, 5, 6, 11], [1, 1, 2, 5, 7, 10], [1, 1, 2, 5, 8, 9],
                        [1, 1, 2, 6, 6, 10], [1, 1, 2, 6, 7, 9], [1, 1, 2, 6, 8, 8],
                        [1, 1, 2, 11, 12, 12], [1, 1, 3, 3, 7, 11]] ++
                    [[1, 1, 3, 3, 8, 10], [1, 1, 3, 3, 9, 9], [1, 1, 3, 4, 5, 12],
                      [1, 1, 3, 4, 6, 11], [1, 1, 3, 4, 7, 10], [1, 1, 3, 4, 8, 9],
                      [1, 1, 3, 5, 5, 11], [1, 1, 3, 5, 6, 10]] ++
                  [[1, 1, 3, 5, 7, 9], [1, 1, 3, 6, 6, 9], [1, 1, 3, 6, 7, 8],
                    [1, 1, 3, 10, 12, 12], [1, 1, 3, 11, 11, 12], [1, 1, 4, 4, 5, 11],
                    [1, 1, 4, 4, 6, 10], [1, 1, 4, 4, 7, 9]] ++
                [[1, 1, 4, 5, 6, 9], [1, 1, 4, 5, 7, 8], [1, 1, 4, 6, 6, 8],
                  [1, 1, 4, 9, 12, 12], [1, 1, 4, 10, 11, 12], [1, 1, 5, 5, 6, 8],
                  [1, 1, 5, 8, 12, 12], [1, 1, 5, 9, 11, 12]] ++
              [[1, 1, 6, 7, 12, 12], [1, 1, 6, 8, 11, 12], [1, 1, 6, 9, 10, 12],
                [1, 1, 7, 8, 10, 12], [1, 1, 7, 9, 10, 11], [1, 2, 3, 4, 5, 11],
                [1, 2, 3, 4, 6, 10], [1, 2, 3, 4, 7, 9]] ++
            [[1, 2, 3, 5, 6, 9], [1, 2, 3, 10, 11, 12], [1, 2, 4, 9, 11, 12],
              [1, 2, 5, 8, 11, 12], [1, 2, 6, 8, 10, 12], [1, 3, 4, 9, 10, 12]]).map
        shape =
      sigs
  simp only [List.map_append, sh0, sh1, sh2, sh3, sh4, sh5, sh6, sh7, sh8, sh9, sh10]; rfl

set_option maxRecDepth 30000 in
private lemma certificates :
    reps.Nodup ∧
      reps.length = 86 ∧
        sigs.eraseDups.length = 42 ∧
          (sigs.eraseDups.filter (fun s => sigs.count s = 1)).length = 34 ∧
            (sigs.eraseDups.filter (fun s => sigs.count s = 6)).length = 7 ∧
              sigs.eraseDups.filter (fun s => sigs.count s = 10) =
                [List.replicate 12 2] :=
  by decide +kernel

private def census (R Y : List (List ℕ)) : Prop :=
  R.Nodup ∧
    R.length = 86 ∧
      Y.eraseDups.length = 42 ∧
        (Y.eraseDups.filter (fun s => Y.count s = 1)).length = 34 ∧
          (Y.eraseDups.filter (fun s => Y.count s = 6)).length = 7 ∧
            Y.eraseDups.filter (fun s => Y.count s = 10) = [List.replicate 12 2]

private lemma countBranch : census branch (branch.map shape) := by
  rw [sizes.2, allShapes]; exact certificates

-- Remarks not stated by any declaration here: equivalently, the ambiguity replaces opposite
-- pairs by other opposite pairs; changing the generator of the cyclic group multiplies all
-- branch residues by one common unit and permutes the signature characters accordingly.
/--
**When do degree-thirteen cyclic covers have the same signature?** For a multiset $A$ of
nonzero residues modulo thirteen and $1\le n\le12$ put
$s_A(n)=-1+\frac1{13}\sum_{a\in A}[-na]_{13}$, where $[v]_{13}$ is the least nonnegative
residue of $v$, and let $\#_A(r)$ be the multiplicity of $r$ in $A$. For any two such
multisets $A$ and $B$ of equal cardinality, with no condition on their size or sum,
$s_A(n)=s_B(n)$ for every $n$ exactly when

$$\#_A(r)-\#_A(-r)=\#_B(r)-\#_B(-r)\qquad(1\le r\le6).$$

There are 952 multisets of six nonzero residues with sum zero, in 86 classes under
multiplying every residue by a common unit $u$. Grouping the classes by the
lexicographically least of the vectors $(s_{uA}(1),\dots,s_{uA}(12))$ over the units $u$
gives 42 groups: 34 of one class, seven of six classes and one of ten classes, the last
with least vector the constant $2$. These counts concern branch data, not isomorphism
classes of the underlying curves.

Source: Rachel Pries, [The Torelli locus and Newton polygons](https://swc-math.github.io/aws/2024/2024PriesNotes.pdf#page=61), §§7.2.2–7.3, Lemma 7.2.5, equation (7.5), p. 61, and Remark 7.3.2, p. 62. The opposite-pair criterion at thirteen and six-branch census are derived here.
-/
public theorem opposite_pair_ambiguity_in_thirteenfold_cyclic_cover_signatures :
    let U : List ℕ := (List.range 12).map (· + 1)
    let mulU (u : ℕ) (l : List ℕ) : List ℕ :=
      U.flatMap fun j => List.replicate ((l.map fun x => u * x % 13).count j) j
    let rep (l : List ℕ) : List ℕ := (U.map fun u => mulU u l).foldl min l
    let sig (l : List ℕ) : List ℕ :=
      U.map fun n => (l.map fun x => (13 - n * x % 13) % 13).sum / 13 - 1
    let S (l : List ℕ) : List ℕ := (U.map fun u => sig (mulU u l)).foldl min (sig l)
    (∀ A B : Fin 12 → ℕ,
        (∑ j, A j) = (∑ j, B j) →
          ((∀ n : Fin 12,
              (-1 : ℚ) +
                  (∑ j, (((13 - (n.val + 1) * (j.val + 1) % 13) % 13 : ℕ) : ℚ) * A j) /
                    13 =
                -1 +
                  (∑ j, (((13 - (n.val + 1) * (j.val + 1) % 13) % 13 : ℕ) : ℚ) * B j) /
                    13) ↔
            ∀ r : Fin 6,
              (A ⟨r.val, by omega⟩ : ℤ) - A ⟨11 - r.val, by omega⟩ =
                (B ⟨r.val, by omega⟩ : ℤ) - B ⟨11 - r.val, by omega⟩)) ∧
      ∃ L R : List (List ℕ),
        (∀ l,
            l ∈ L ↔
              l.length = 6 ∧
                (∀ a ∈ l, 1 ≤ a ∧ a ≤ 12) ∧ l.Pairwise (· ≤ ·) ∧ l.sum % 13 = 0) ∧
          L.Nodup ∧
            R = L.filter (fun l => decide (rep l = l)) ∧
              R.Nodup ∧
                L.length = 952 ∧
                  R.length = 86 ∧
                    (R.map S).eraseDups.length = 42 ∧
                      ((R.map S).eraseDups.filter
                              (fun s => (R.map S).count s = 1)).length =
                          34 ∧
                        ((R.map S).eraseDups.filter
                                (fun s => (R.map S).count s = 6)).length =
                            7 ∧
                          (R.map S).eraseDups.filter (fun s => (R.map S).count s = 10) =
                            [List.replicate 12 2] := by
  intro U ac re sg S; constructor
  · intro A B h; let v : Fin 12 → ℚ := fun i => A i; let w : Fin 12 → ℚ := fun i => B i
    have ht : total v = total w := by unfold total; dsimp [v, w]; exact_mod_cast h
    have h1 :
      ∀ n : Fin 12,
        ((-1 : ℚ) + mult v n / 13 = -1 + mult w n / 13) ↔ mult v n = mult w n :=
      by intro n; constructor <;> intro z <;> linarith
    change (∀ n, (-1 : ℚ) + mult v n / 13 = -1 + mult w n / 13) ↔ _; simp_rw [h1]
    rw [cmp _ _ ht]; apply forall_congr'; intro r; unfold oddPart; dsimp [v, w]; norm_cast
  · obtain ⟨distinct, k1, k2, k3, k4, k5⟩ := countBranch
    exact
      ⟨allSix, branch, allMem, (wordsNodup 6 1).filter _, rfl, distinct, sizes.1, k1, k2,
        k3, k4, k5⟩


end CyclicCoverSignatures
