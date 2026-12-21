/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Finite deviations in an interleaved sequence of even increments
-/
namespace InterleavedSlopeDeviations
open Finset
private abbrev J :=
  Fin 3

private def ds (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

private lemma digit (n b : ℕ) (hb : b < 2) : ds (2 * n + b) = b + ds n := by
  by_cases h : 2 * n + b = 0
  · have z : n = 0 := by omega
    have v : b = 0 := by omega
    simp [ds, z, v]
  · rw [ds, Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < 2 * n + b),
      List.sum_cons]
    change (2 * n + b) % 2 + ds ((2 * n + b) / 2) = _
    rw [show (2 * n + b) % 2 = b by omega, show (2 * n + b) / 2 = n by omega]

private def sign (m : Bool) : ℤ :=
  if m then 1 else -1

private def val (m : Bool) (c : J) (n : ℕ) : ℤ :=
  sign m * ((ds n : ℤ) - ds (3 * n + c.val))

private def next (c : J) (b : Fin 2) : J :=
  ⟨(3 * b.val + c.val) / 2, by have h := c.isLt; have g := b.isLt; omega⟩

private def shift (m : Bool) (c : J) (b : Fin 2) : ℤ :=
  sign m * ((b.val : ℤ) - (((3 * b.val + c.val) % 2 : ℕ) : ℤ))

private lemma step (m : Bool) (c : J) (b : Fin 2) (n : ℕ) :
    val m c (2 * n + b.val) = val m (next c b) n + shift m c b := by
  have e :
    3 * (2 * n + b.val) + c.val =
      2 * (3 * n + (next c b).val) + (3 * b.val + c.val) % 2 := by
    change
      3 * (2 * n + b.val) + c.val =
        2 * (3 * n + (3 * b.val + c.val) / 2) + (3 * b.val + c.val) % 2
    omega
  unfold val shift; rw [digit n b.val b.isLt, e, digit _ _ (Nat.mod_lt _ (by decide))]
  push_cast; ring

private def block0 : Array (Array (ℤ × ℕ)) :=
  #[#[(0, 1), (1, 1), (1, 1), (0, 1), (-1, 1), (-1, 1)],
    #[(1, 1), (1, 1), (1, 2), (0, 1), (0, 1), (-1, 2)],
    #[(1, 2), (2, 1), (1, 3), (0, 2), (0, 2), (0, 1)],
    #[(2, 1), (2, 2), (2, 1), (0, 4), (1, 1), (0, 3)],
    #[(2, 3), (3, 1), (2, 3), (1, 1), (1, 3), (1, 1)],
    #[(3, 1), (3, 3), (3, 1), (1, 4), (2, 1), (1, 4)],
    #[(3, 4), (4, 1), (3, 4), (2, 1), (2, 4), (2, 1)],
    #[(4, 1), (4, 4), (4, 1), (2, 5), (3, 1), (2, 5)],
    #[(4, 5), (5, 1), (4, 5), (3, 1), (3, 5), (3, 1)],
    #[(5, 1), (5, 5), (5, 1), (3, 6), (4, 1), (3, 6)],
    #[(5, 6), (6, 1), (5, 6), (4, 1), (4, 6), (4, 1)],
    #[(6, 1), (6, 6), (6, 1), (4, 7), (5, 1), (4, 7)]]

private def block12 : Array (Array (ℤ × ℕ)) :=
  #[#[(6, 7), (7, 1), (6, 7), (5, 1), (5, 7), (5, 1)],
    #[(7, 1), (7, 7), (7, 1), (5, 8), (6, 1), (5, 8)],
    #[(7, 8), (8, 1), (7, 8), (6, 1), (6, 8), (6, 1)],
    #[(8, 1), (8, 8), (8, 1), (6, 9), (7, 1), (6, 9)],
    #[(8, 9), (9, 1), (8, 9), (7, 1), (7, 9), (7, 1)],
    #[(9, 1), (9, 9), (9, 1), (7, 10), (8, 1), (7, 10)],
    #[(9, 10), (10, 1), (9, 10), (8, 1), (8, 10), (8, 1)],
    #[(10, 1), (10, 10), (10, 1), (8, 11), (9, 1), (8, 11)],
    #[(10, 11), (11, 1), (10, 11), (9, 1), (9, 11), (9, 1)],
    #[(11, 1), (11, 11), (11, 1), (9, 12), (10, 1), (9, 12)],
    #[(11, 12), (12, 1), (11, 12), (10, 1), (10, 12), (10, 1)],
    #[(12, 1), (12, 12), (12, 1), (10, 13), (11, 1), (10, 13)]]

private def block24 : Array (Array (ℤ × ℕ)) :=
  #[#[(12, 13), (13, 1), (12, 13), (11, 1), (11, 13), (11, 1)],
    #[(13, 1), (13, 13), (13, 1), (11, 14), (12, 1), (11, 14)],
    #[(13, 14), (14, 1), (13, 14), (12, 1), (12, 14), (12, 1)],
    #[(14, 1), (14, 14), (14, 1), (12, 15), (13, 1), (12, 15)],
    #[(14, 15), (15, 1), (14, 15), (13, 1), (13, 15), (13, 1)],
    #[(15, 1), (15, 15), (15, 1), (13, 16), (14, 1), (13, 16)],
    #[(15, 16), (16, 1), (15, 16), (14, 1), (14, 16), (14, 1)],
    #[(16, 1), (16, 16), (16, 1), (14, 17), (15, 1), (14, 17)],
    #[(16, 17), (17, 1), (16, 17), (15, 1), (15, 17), (15, 1)],
    #[(17, 1), (17, 17), (17, 1), (15, 18), (16, 1), (15, 18)],
    #[(17, 18), (18, 1), (17, 18), (16, 1), (16, 18), (16, 1)],
    #[(18, 1), (18, 18), (18, 1), (16, 19), (17, 1), (16, 19)]]

private def block36 : Array (Array (ℤ × ℕ)) :=
  #[#[(18, 19), (19, 1), (18, 19), (17, 1), (17, 19), (17, 1)],
    #[(19, 1), (19, 19), (19, 1), (17, 20), (18, 1), (17, 20)],
    #[(19, 20), (20, 1), (19, 20), (18, 1), (18, 20), (18, 1)],
    #[(20, 1), (20, 20), (20, 1), (18, 21), (19, 1), (18, 21)],
    #[(20, 21), (21, 1), (20, 21), (19, 1), (19, 21), (19, 1)],
    #[(21, 1), (21, 21), (21, 1), (19, 22), (20, 1), (19, 22)],
    #[(21, 22), (22, 1), (21, 22), (20, 1), (20, 22), (20, 1)],
    #[(22, 1), (22, 22), (22, 1), (20, 23), (21, 1), (20, 23)],
    #[(22, 23), (23, 1), (22, 23), (21, 1), (21, 23), (21, 1)],
    #[(23, 1), (23, 23), (23, 1), (21, 24), (22, 1), (21, 24)],
    #[(23, 24), (24, 1), (23, 24), (22, 1), (22, 24), (22, 1)],
    #[(24, 1), (24, 24), (24, 1), (22, 25), (23, 1), (22, 25)]]

private def block48 : Array (Array (ℤ × ℕ)) :=
  #[#[(24, 25), (25, 1), (24, 25), (23, 1), (23, 25), (23, 1)],
    #[(25, 1), (25, 25), (25, 1), (23, 26), (24, 1), (23, 26)],
    #[(25, 26), (26, 1), (25, 26), (24, 1), (24, 26), (24, 1)],
    #[(26, 1), (26, 26), (26, 1), (24, 27), (25, 1), (24, 27)],
    #[(26, 27), (27, 1), (26, 27), (25, 1), (25, 27), (25, 1)],
    #[(27, 1), (27, 27), (27, 1), (25, 28), (26, 1), (25, 28)],
    #[(27, 28), (28, 1), (27, 28), (26, 1), (26, 28), (26, 1)],
    #[(28, 1), (28, 28), (28, 1), (26, 29), (27, 1), (26, 29)],
    #[(28, 29), (29, 1), (28, 29), (27, 1), (27, 29), (27, 1)],
    #[(29, 1), (29, 29), (29, 1), (27, 30), (28, 1), (27, 30)],
    #[(29, 30), (30, 1), (29, 30), (28, 1), (28, 30), (28, 1)],
    #[(30, 1), (30, 30), (30, 1), (28, 31), (29, 1), (28, 31)]]

private def block60 : Array (Array (ℤ × ℕ)) :=
  #[#[(30, 31), (31, 1), (30, 31), (29, 1), (29, 31), (29, 1)],
    #[(31, 1), (31, 31), (31, 1), (29, 32), (30, 1), (29, 32)],
    #[(31, 32), (32, 1), (31, 32), (30, 1), (30, 32), (30, 1)],
    #[(32, 1), (32, 32), (32, 1), (30, 33), (31, 1), (30, 33)],
    #[(32, 33), (33, 1), (32, 33), (31, 1), (31, 33), (31, 1)],
    #[(33, 1), (33, 33), (33, 1), (31, 34), (32, 1), (31, 34)],
    #[(33, 34), (34, 1), (33, 34), (32, 1), (32, 34), (32, 1)],
    #[(34, 1), (34, 34), (34, 1), (32, 35), (33, 1), (32, 35)],
    #[(34, 35), (35, 1), (34, 35), (33, 1), (33, 35), (33, 1)],
    #[(35, 1), (35, 35), (35, 1), (33, 36), (34, 1), (33, 36)],
    #[(35, 36), (36, 1), (35, 36), (34, 1), (34, 36), (34, 1)],
    #[(36, 1), (36, 36), (36, 1), (34, 37), (35, 1), (34, 37)]]

private def block72 : Array (Array (ℤ × ℕ)) :=
  #[#[(36, 37), (37, 1), (36, 37), (35, 1), (35, 37), (35, 1)],
    #[(37, 1), (37, 37), (37, 1), (35, 38), (36, 1), (35, 38)],
    #[(37, 38), (38, 1), (37, 38), (36, 1), (36, 38), (36, 1)],
    #[(38, 1), (38, 38), (38, 1), (36, 39), (37, 1), (36, 39)],
    #[(38, 39), (39, 1), (38, 39), (37, 1), (37, 39), (37, 1)],
    #[(39, 1), (39, 39), (39, 1), (37, 40), (38, 1), (37, 40)],
    #[(39, 40), (40, 1), (39, 40), (38, 1), (38, 40), (38, 1)],
    #[(40, 1), (40, 40), (40, 1), (38, 41), (39, 1), (38, 41)],
    #[(40, 41), (41, 1), (40, 41), (39, 1), (39, 41), (39, 1)],
    #[(41, 1), (41, 41), (41, 1), (39, 42), (40, 1), (39, 42)],
    #[(41, 42), (42, 1), (41, 42), (40, 1), (40, 42), (40, 1)],
    #[(42, 1), (42, 42), (42, 1), (40, 43), (41, 1), (40, 43)]]

private def block84 : Array (Array (ℤ × ℕ)) :=
  #[#[(42, 43), (43, 1), (42, 43), (41, 1), (41, 43), (41, 1)],
    #[(43, 1), (43, 43), (43, 1), (41, 44), (42, 1), (41, 44)],
    #[(43, 44), (44, 1), (43, 44), (42, 1), (42, 44), (42, 1)],
    #[(44, 1), (44, 44), (44, 1), (42, 45), (43, 1), (42, 45)],
    #[(44, 45), (45, 1), (44, 45), (43, 1), (43, 45), (43, 1)],
    #[(45, 1), (45, 45), (45, 1), (43, 46), (44, 1), (43, 46)],
    #[(45, 46), (46, 1), (45, 46), (44, 1), (44, 46), (44, 1)],
    #[(46, 1), (46, 46), (46, 1), (44, 47), (45, 1), (44, 47)],
    #[(46, 47), (47, 1), (46, 47), (45, 1), (45, 47), (45, 1)],
    #[(47, 1), (47, 47), (47, 1), (45, 48), (46, 1), (45, 48)],
    #[(47, 48), (48, 1), (47, 48), (46, 1), (46, 48), (46, 1)],
    #[(48, 1), (48, 48), (48, 1), (46, 49), (47, 1), (46, 49)]]

private def block96 : Array (Array (ℤ × ℕ)) :=
  #[#[(48, 49), (49, 1), (48, 49), (47, 1), (47, 49), (47, 1)]]

private def db : Array (Array (ℤ × ℕ)) :=
  block0 ++ block12 ++ block24 ++ block36 ++ block48 ++ block60 ++ block72 ++ block84 ++
    block96

private def cell (r : ℕ) (m : Bool) (c : J) : ℤ × ℕ :=
  ((db.getD r #[]).getD ((if m then 3 else 0) + c.val) (0, 0))

private def top (r : ℕ) (m : Bool) (c : J) : ℤ :=
  (cell r m c).1

private def mult (r : ℕ) (m : Bool) (c : J) : ℕ :=
  (cell r m c).2

private def high (r : ℕ) (m : Bool) (c : J) (b : Fin 2) : ℤ :=
  top r m (next c b) + shift m c b

private lemma initial : ∀ m : Bool, ∀ c : J, top 0 m c = val m c 0 ∧ mult 0 m c = 1 := by
  decide +kernel

private def ok (r : ℕ) (m : Bool) (c : J) : Prop :=
  (∀ b : Fin 2, high r m c b ≤ top (r + 1) m c) ∧
    mult (r + 1) m c =
      (∑ b : Fin 2, if high r m c b = top (r + 1) m c then mult r m (next c b) else 0)

private instance instOk (r : ℕ) (m : Bool) (c : J) : Decidable (ok r m c) := by
  unfold ok
  infer_instance

private lemma table : ∀ r : Fin 96, ∀ m : Bool, ∀ c : J, ok r.val m c := by decide +kernel

private def wins (r : ℕ) (m : Bool) (c : J) (h : ℤ) : Finset ℕ :=
  (range (2 ^ r)).filter (fun n => val m c n = h)

private lemma freq (r : ℕ) (m : Bool) (c : J) (h : ℤ) :
    (wins (r + 1) m c h).card =
      ∑ b : Fin 2, (wins r m (next c b) (h - shift m c b)).card := by
  let T := wins (r + 1) m c h
  let bit (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
  change T.card = _
  rw [card_eq_sum_card_fiberwise (s := T) (t := univ) (f := bit) (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro b _; symm
  apply card_bij (fun n _ => 2 * n + b.val)
  · intro n hn; obtain ⟨hn, e⟩ := mem_filter.mp hn; rw [mem_range] at hn
    have hb := b.isLt; apply mem_filter.mpr
    refine
      ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩,
        Fin.ext (show (2 * n + b.val) % 2 = b.val by omega)⟩
    · rw [pow_succ]; omega
    · rw [step, e]; omega
  · intro _ _ _ _ e; omega
  · intro n hn; obtain ⟨h1, e⟩ := mem_filter.mp hn; obtain ⟨lt, eq⟩ := mem_filter.mp h1
    rw [mem_range, pow_succ] at lt; have hb : n % 2 = b.val := congrArg Fin.val e
    have en : 2 * (n / 2) + b.val = n := by omega
    refine ⟨n / 2, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, en⟩
    rw [← en, step] at eq; omega

private lemma extrema (r : ℕ) (hr : r ≤ 96) (m : Bool) (c : J) :
    (∀ n < 2 ^ r, val m c n ≤ top r m c) ∧ (wins r m c (top r m c)).card = mult r m c := by
  induction r generalizing c with
  | zero =>
    obtain ⟨e, v⟩ := initial m c
    constructor
    · intro n hn
      have z : n = 0 := by simpa using hn
      subst n; exact e.ge
    · rw [e, v]; change ((range 1).filter (fun n => val m c n = val m c 0)).card = 1
      rw [range_one, filter_singleton]; simp
  | succ r ih =>
    have cert : ok r m c := table ⟨r, by omega⟩ m c
    constructor
    · intro n hn
      let b : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩
      have e : 2 * (n / 2) + b.val = n := by change 2 * (n / 2) + n % 2 = n; omega
      have nn : n / 2 < 2 ^ r := by rw [pow_succ] at hn; omega
      have z := (ih (by omega) (next c b)).1 (n / 2) nn
      have g := cert.1 b; unfold high at g
      have eq := step m c b (n / 2); rw [e] at eq; omega
    · rw [freq, cert.2]; apply sum_congr rfl; intro b _
      by_cases e : high r m c b = top (r + 1) m c
      · rw [ite_eq_left e,
          show top (r + 1) m c - shift m c b = top r m (next c b) by
            unfold high at e
            omega]
        exact (ih (by omega) _).2
      · rw [ite_eq_right e, card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr
        intro n hn; obtain ⟨nn, v⟩ := mem_filter.mp hn
        have lo := (ih (by omega) (next c b)).1 n (mem_range.mp nn); have up := cert.1 b
        unfold high at up e; omega

private noncomputable def v (n : ℕ) : ℕ :=
  multiplicity 2 n

private lemma vm (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : v (x * y) = v x + v y :=
  Nat.multiplicity_mul hx hy

private lemma oddV (x : ℕ) (hx : x % 2 = 1) : v x = 0 :=
  multiplicity_eq_zero_of_not_dvd (by omega)

private noncomputable def gap (n : ℕ) : ℕ :=
  v (3 * n + 1) + v (3 * n + 2)

private lemma gapFour (a : ℕ) :
    gap (4 * a) = 1 ∧
      gap (4 * a + 1) = 1 + gap (2 * a) ∧
        gap (4 * a + 2) = 1 + gap (2 * a + 1) ∧ gap (4 * a + 3) = 1 := by
  have vtwo : v 2 = 1 := Nat.Prime.multiplicity_self
  have twice (x : ℕ) (h : 0 < x) : v (2 * x) = 1 + v x := by
    rw [vm _ _ (by decide) h.ne', vtwo]
  have even (x : ℕ) (h : 0 < x) : v (4 * x) = 1 + (1 + v x) := by
    rw [show 4 * x = 2 * (2 * x) by ring, twice _ (by omega), twice x h]
  unfold gap
  rw [oddV (3 * (4 * a) + 1) (by omega), show 3 * (4 * a) + 2 = 2 * (6 * a + 1) by ring,
    twice _ (by omega), oddV (6 * a + 1) (by omega)]
  rw [show 3 * (4 * a + 1) + 1 = 4 * (3 * a + 1) by ring, even _ (by omega),
    oddV (3 * (4 * a + 1) + 2) (by omega), oddV (3 * (2 * a) + 1) (by omega),
    show 3 * (2 * a) + 2 = 2 * (3 * a + 1) by ring, twice _ (by omega)]
  rw [oddV (3 * (4 * a + 2) + 1) (by omega),
    show 3 * (4 * a + 2) + 2 = 4 * (3 * a + 2) by ring, even _ (by omega),
    show 3 * (2 * a + 1) + 1 = 2 * (3 * a + 2) by ring, twice _ (by omega),
    oddV (3 * (2 * a + 1) + 2) (by omega)]
  rw [show 3 * (4 * a + 3) + 1 = 2 * (6 * a + 5) by ring, twice _ (by omega),
    oddV (6 * a + 5) (by omega), oddV (3 * (4 * a + 3) + 2) (by omega)]
  omega

private noncomputable def slope (n : ℕ) : ℕ :=
  1 + 2 * ∑ j ∈ range n, gap j

private lemma fact (n : ℕ) :
    v ((3 * n).factorial) = v n.factorial + ∑ j ∈ range n, gap j := by
  induction n with
  | zero => simp [v]
  | succ n ih =>
    rw [show 3 * (n + 1) = ((3 * n + 1) + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (3 * n + 1), Nat.factorial_succ (3 * n), Nat.factorial_succ n,
      Finset.sum_range_succ]
    rw [vm _ _ (by omega) (by positivity), vm _ _ (by omega) (by positivity),
      vm _ _ (by omega) (Nat.factorial_ne_zero _),
      vm _ _ (by omega) (Nat.factorial_ne_zero _), ih]
    rw [show 3 * n + 1 + 1 + 1 = 3 * (n + 1) by omega, vm _ _ (by decide) (by omega),
      oddV 3 (by decide)]
    rw [show gap n = v (3 * n + 1) + v (3 * n + 2) by rfl]
    rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega]; omega

private lemma quotient (n : ℕ) : slope n = 1 + 2 * v ((3 * n).factorial / n.factorial) := by
  have dvd : n.factorial ∣ (3 * n).factorial := Nat.factorial_dvd_factorial (by omega)
  have e : v ((3 * n).factorial / n.factorial) = v ((3 * n).factorial) - v n.factorial :=
    Nat.multiplicity_div_of_dvd dvd
  rw [e, fact]; simp [slope]

private lemma identity (n : ℕ) : (slope n : ℤ) - 4 * n - 1 = 2 * val true 0 n := by
  have h (k : ℕ) : v k.factorial + ds k = k := by
    have a := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := k)
    have b := Nat.digit_sum_le 2 k; change _ + (Nat.digits 2 k).sum = k; unfold v
    norm_num at a; omega
  have a := h n; have b := h (3 * n); have e := fact n
  change
    ((1 + 2 * (∑ j ∈ range n, gap j) : ℕ) : ℤ) - 4 * n - 1 =
      2 * (1 * ((ds n : ℤ) - ds (3 * n)))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, one_mul]; omega

private def width : Fin 4 → ℕ :=
  ![12, 24, 48, 96]

private lemma numeric :
    ∀ i : Fin 4,
      let r := width i
      r ≤ 96 ∧
        2 * top r false 0 = r ∧
          2 * top r true 0 = (r : ℤ) - 2 ∧
            mult r false 0 = r / 2 + 1 ∧
              mult r true 0 = 1 ∧
                val true 0 ((2 ^ (r + 1) + 1) / 3) = top r true 0 ∧
                  (2 ^ (r + 1) + 1) / 3 < 2 ^ r ∧
                    0 < (2 ^ (r + 1) + 1) / 3 ∧ 0 < top r false 0 :=
  by decide +kernel

/-- **Extremal deviation in the interleaved slope sequence.** Start with vacant positions
$n\ge1$. At stage $j\ge1$, put $2j$ in the first, fourth, fifth, eighth, ninth, and every
further position numbered $0$ or $1$ modulo four among the still vacant positions, numbered
from one. Let $S_0=1$ and add the number placed at position $n$ to $S_{n-1}$ to obtain
$S_n$. Only the prefix $n<2^{96}$ is used.

For $1\le n<2^{96}$ one has $S_n=1+2v_2((3n)!/n!)$. If $r=12,24,48,96$, the minimum of
$S_n-4n-1$ for $1\le n<2^r$ is $-r$, attained at exactly $r/2+1$ integers. Its maximum is
$r-2$, attained only at $(2^{r+1}+1)/3$. In zero-based form, with $g(n)$ the stage of position
$n+1$, the theorem states $S_{n+1}=S_n+2g(n)$, $g(4a)=g(4a+3)=1$, $g(4a+1)=1+g(2a)$ and
$g(4a+2)=1+g(2a+1)$, which encode the placement rule, and $g(n)=v_2((3n+1)(3n+2))$; so the
stage of position $n\ge1$ is $v_2((3n-2)(3n-1))$. This is a statement about the numerical
sequence defined in the project, not a proof that it gives eigenvalue slopes.

Source: Kevin Buzzard, [Project for “p-adic modular forms” lectures](https://swc-math.github.io/aws/2001/01BuzzardPD.pdf#page=2) (6 February 2001), p. 2, “Interlude: a conjecture about weight 0 slopes.” The rule defining the sequence is from the project. The finite extrema, multiplicities and maximizing indices are derived here.
-/
public theorem extremal_deviations_of_the_interleaved_cusp_slope_sequence :
    ∃ (g S : ℕ → ℕ),
      S 0 = 1 ∧
        (∀ n < 2 ^ 96, S (n + 1) = S n + 2 * g n) ∧
          (∀ a : ℕ,
              4 * a + 3 < 2 ^ 96 →
                g (4 * a) = 1 ∧
                  g (4 * a + 1) = 1 + g (2 * a) ∧
                    g (4 * a + 2) = 1 + g (2 * a + 1) ∧ g (4 * a + 3) = 1) ∧
            (∀ n < 2 ^ 96, g n = multiplicity 2 ((3 * n + 1) * (3 * n + 2))) ∧
            (∀ n < 2 ^ 96,
                S n = 1 + 2 * multiplicity 2 ((3 * n).factorial / n.factorial)) ∧
              ∀ i : Fin 4,
                let r := (![12, 24, 48, 96] : Fin 4 → ℕ) i
                let D (n : ℕ) : ℤ := S n - 4 * (n : ℤ) - 1
                (∀ n ∈ Ico 1 (2 ^ r), -(r : ℤ) ≤ D n ∧ D n ≤ (r : ℤ) - 2) ∧
                  ((Ico 1 (2 ^ r)).filter fun n => D n = -(r : ℤ)).card = r / 2 + 1 ∧
                    (∀ n ∈ Ico 1 (2 ^ r), D n = (r : ℤ) - 2 ↔ n = (2 ^ (r + 1) + 1) / 3) ∧
                      (2 ^ (r + 1) + 1) / 3 ∈ Ico 1 (2 ^ r) := by
  classical
  refine
    ⟨gap, slope, by simp [slope], fun n _ => ?_, fun a _ => gapFour a,
      fun n _ => (vm (3 * n + 1) (3 * n + 2) (by omega) (by omega)).symm, fun n _ =>
      quotient n, ?_⟩
  · simp only [slope, Finset.sum_range_succ]; ring
  · intro i r D; obtain ⟨hr, lo, hi, lc, hc, hit, lt, pos, non⟩ := numeric i
    change 2 * top r false 0 = (r : ℤ) at lo; change 2 * top r true 0 = (r : ℤ) - 2 at hi
    change mult r false 0 = r / 2 + 1 at lc; change mult r true 0 = 1 at hc
    change 0 < top r false 0 at non
    change val true 0 ((2 ^ (r + 1) + 1) / 3) = top r true 0 at hit
    have a := extrema r hr false 0; have b := extrema r hr true 0
    have l (n : ℕ) : D n = -2 * val false 0 n := by
      change (slope n : ℤ) - 4 * n - 1 = _
      rw [identity]; simp [val, sign]; ring
    have u (n : ℕ) : D n = 2 * val true 0 n := identity n
    have eq :
      (Ico 1 (2 ^ r)).filter (fun n => D n = -(r : ℤ)) = wins r false 0 (top r false 0) := by
      ext n; simp only [wins, mem_filter, mem_Ico, mem_range, l]
      have v : val false 0 0 = 0 := by decide +kernel
      constructor
      · rintro ⟨⟨_, h⟩, z⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, z⟩; refine ⟨⟨?_, h⟩, by omega⟩; by_contra! hh
        have e : n = 0 := by omega
        subst n; omega
    have h1 : (wins r true 0 (top r true 0)).card = 1 := b.2.trans hc
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    have g : (2 ^ (r + 1) + 1) / 3 = z := by
      have m : (2 ^ (r + 1) + 1) / 3 ∈ wins r true 0 (top r true 0) :=
        mem_filter.mpr ⟨mem_range.mpr lt, hit⟩
      rwa [hz, mem_singleton] at m
    refine ⟨?_, by rw [eq, a.2, lc], ?_, mem_Ico.mpr ⟨pos, lt⟩⟩
    · intro n hn; have lt := (mem_Ico.mp hn).2; have al := a.1 n lt; have bl := b.1 n lt
      have e := l n; have f := u n; omega
    · intro n hn; rw [u]; constructor
      · intro e
        have m : n ∈ wins r true 0 (top r true 0) :=
          mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hn).2, by omega⟩
        rw [hz, mem_singleton] at m; exact m.trans g.symm
      · rintro rfl; rw [hit]; exact hi


end InterleavedSlopeDeviations
