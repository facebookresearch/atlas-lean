/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.Packed
public import MathlibExt.Combinatorics.FourColor.Reducibility.Bits
import Mathlib.Tactic

/-!
# Checking the conversion networks

A bit-parallel check (`netCheck`) that a conversion network gives every packed group of a ring
size the slot structure the coverage pass relies on (`GroupOK`). It pushes through the network
the base-3 indicator sets "position `p` has colour `c`", and verifies on each packed group, with
bit-sliced counters of the non-`c1` positions, that toggling an in-slot bit swaps `c2` and `c3`
exactly on the positions with local index `s` and `k - 1`.

## Main definitions

* `MetaMathlibExt.FourColor.NetCheck.netCheck`: the check.

## Main results

* `MetaMathlibExt.FourColor.NetCheck.groupOK_of_netCheck`: a passing check gives `GroupOK` for
  every group.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace NetCheck

open Color Trace3 ConvNet Kempe

/-- The base-3 digit `p` of `t`. -/
def dig (t p : ℕ) : ℕ := t / 3 ^ p % 3

theorem dig_lt (t p : ℕ) : dig t p < 3 := Nat.mod_lt _ (by norm_num)

/-- All base-3 indices of the first `n - 1` positions: `2 ^ 3 ^ (n - 1) - 1`. -/
def allMask (n : ℕ) : ℕ := 2 ^ 3 ^ (n - 1) - 1

/-- Indices whose digit `p` is `d`. -/
def dg (n p d : ℕ) : ℕ := dmask (n - 1) p d

/-- Bit-sliced high bit of the last colour: the xor over `p < n - 1` of "digit `p` is 1 or 2". -/
def h1 (n : ℕ) : ℕ := (List.range (n - 1)).foldl (fun a p => a ^^^ (dg n p 1 ||| dg n p 2)) 0

/-- Bit-sliced low bit of the last colour: the xor over `p < n - 1` of "digit `p` is 0 or 2". -/
def h0 (n : ℕ) : ℕ := (List.range (n - 1)).foldl (fun a p => a ^^^ (dg n p 0 ||| dg n p 2)) 0

/-- Valid indices: the last colour is not `c0`. -/
def validB (n : ℕ) : ℕ := (h1 n ||| h0 n) &&& allMask n

/-- Indices of valid traces whose position `p` has colour `c2` (`d = 1`) or `c3` (`d = 2`). -/
def colB (n p d : ℕ) : ℕ :=
  if p + 1 < n then dg n p d &&& validB n
  else if d = 1 then h1 n &&& (h0 n ^^^ allMask n) else h1 n &&& h0 n &&& allMask n

theorem testBit_allMask (n t : ℕ) : (allMask n).testBit t = decide (t < 3 ^ (n - 1)) := by
  simp [allMask, Nat.testBit_two_pow_sub_one]

theorem testBit_dg {n p d : ℕ} (hp : p + 1 < n) (hd : d < 3) (t : ℕ) :
    (dg n p d).testBit t = (decide (t < 3 ^ (n - 1)) && decide (dig t p = d)) :=
  Bits.testBit_dmask (by omega) hd t

theorem testBit_xorFold (M : ℕ → ℕ) (t : ℕ) :
    ∀ (L : List ℕ) (a₀ : ℕ), (L.foldl (fun a p => a ^^^ M p) a₀).testBit t =
      (a₀.testBit t ^^ (L.map fun p => (M p).testBit t).foldr xor false) := by
  intro L
  induction L with
  | nil => intro a₀; simp
  | cons p L ih =>
    intro a₀
    simp only [List.foldl_cons, ih, Nat.testBit_xor, List.map_cons, List.foldr_cons,
      Bool.xor_assoc]

theorem cbit1_sumt (l : Colseq) : cbit1 (sumt l) = (l.map cbit1).foldr xor false := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [sumt, cbit1_add, ← ih]

theorem cbit0_sumt (l : Colseq) : cbit0 (sumt l) = (l.map cbit0).foldr xor false := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [sumt, cbit0_add, ← ih]

theorem cbit1_ofDigit {d : ℕ} (hd : d < 3) : cbit1 (ofDigit d) = decide (d = 1 ∨ d = 2) := by
  match d, hd with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem cbit0_ofDigit {d : ℕ} (hd : d < 3) : cbit0 (ofDigit d) = decide (d = 0 ∨ d = 2) := by
  match d, hd with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- The last colour of the shortened decoding of `t`. -/
def lastColor (n t : ℕ) : Color := sumt (decode (List.range (n - 1)) t)

theorem testBit_h1 {n t : ℕ} (ht : t < 3 ^ (n - 1)) :
    (h1 n).testBit t = cbit1 (lastColor n t) := by
  rw [h1, testBit_xorFold, lastColor, cbit1_sumt]
  simp only [Nat.zero_testBit, Bool.false_xor, decode, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp' : p + 1 < n := by simp at hp; omega
  change (dg n p 1 ||| dg n p 2).testBit t = cbit1 (ofDigit (t / 3 ^ p % 3))
  rw [Nat.testBit_or, testBit_dg hp' (by norm_num), testBit_dg hp' (by norm_num),
    cbit1_ofDigit (Nat.mod_lt _ (by norm_num))]
  simp only [ht, decide_true, Bool.true_and, dig, Bool.decide_or]
  rfl

theorem testBit_h0 {n t : ℕ} (ht : t < 3 ^ (n - 1)) :
    (h0 n).testBit t = cbit0 (lastColor n t) := by
  rw [h0, testBit_xorFold, lastColor, cbit0_sumt]
  simp only [Nat.zero_testBit, Bool.false_xor, decode, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hp' : p + 1 < n := by simp at hp; omega
  change (dg n p 0 ||| dg n p 2).testBit t = cbit0 (ofDigit (t / 3 ^ p % 3))
  rw [Nat.testBit_or, testBit_dg hp' (by norm_num), testBit_dg hp' (by norm_num),
    cbit0_ofDigit (Nat.mod_lt _ (by norm_num))]
  simp only [ht, decide_true, Bool.true_and, dig, Bool.decide_or]
  rfl

theorem testBit_validB (n t : ℕ) :
    (validB n).testBit t = (decide (t < 3 ^ (n - 1)) && decide (lastColor n t ≠ c0)) := by
  rw [validB, Nat.testBit_and, testBit_allMask]
  by_cases ht : t < 3 ^ (n - 1)
  · rw [Nat.testBit_or, testBit_h1 ht, testBit_h0 ht]
    cases lastColor n t <;> simp [ht, cbit0, cbit1]
  · simp [ht]

theorem testBit_h1_of_ge {n t : ℕ} (ht : 3 ^ (n - 1) ≤ t) : (h1 n).testBit t = false := by
  rw [h1, testBit_xorFold]
  simp only [Nat.zero_testBit, Bool.false_xor]
  suffices ∀ L : List ℕ, (∀ p ∈ L, p + 1 < n) →
      (L.map fun p => (dg n p 1 ||| dg n p 2).testBit t).foldr xor false = false from
    this _ (fun p hp => by simp at hp; omega)
  intro L hL
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    simp only [List.map_cons, List.foldr_cons]
    rw [ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))]
    simp [Nat.testBit_or, testBit_dg (d := 1) hp (by norm_num),
      testBit_dg (d := 2) hp (by norm_num), show ¬ t < 3 ^ (n - 1) by omega]

/-- The colour of position `p` of the shortened decoding of `t` (`p < n`). -/
def colorAt (n t p : ℕ) : Color := if p + 1 < n then ofDigit (dig t p) else lastColor n t

theorem getElem?_decodeB {n t p : ℕ} (hp : p < n) :
    (decodeB n t)[p]? = some (colorAt n t p) := by
  unfold decodeB colorAt lastColor
  split_ifs with h
  · rw [List.getElem?_append_left (by simp [decode]; omega)]
    simp only [decode, List.getElem?_map, Option.map_eq_some_iff, dig]
    exact ⟨p, by simp [show p < n - 1 by omega], rfl⟩
  · rw [List.getElem?_append_right (by simp [decode]; omega)]
    have : p - (decode (List.range (n - 1)) t).length = 0 := by simp [decode]; omega
    simp [this]

theorem length_decodeB {n t : ℕ} (hn : 0 < n) : (decodeB n t).length = n := by
  simp [decodeB, decode]; omega

/-- The colour coded by `d`: `c2` for `d = 1`, `c3` otherwise. -/
def ccode (d : ℕ) : Color := if d = 1 then c2 else c3

theorem ofDigit_eq_ccode {d e : ℕ} (he : e < 3) (hd : d = 1 ∨ d = 2) :
    ofDigit e = ccode d ↔ e = d := by
  rcases hd with rfl | rfl <;> match e, he with
    | 0, _ => simp [ccode, ofDigit]
    | 1, _ => simp [ccode, ofDigit]
    | 2, _ => simp [ccode, ofDigit]

theorem testBit_colB {n p d : ℕ} (_hp : p < n) (hd : d = 1 ∨ d = 2) (t : ℕ) :
    (colB n p d).testBit t =
      decide (t < 3 ^ (n - 1) ∧ lastColor n t ≠ c0 ∧ colorAt n t p = ccode d) := by
  unfold colB colorAt
  by_cases hp' : p + 1 < n
  · simp only [hp', ↓reduceIte, Nat.testBit_and, testBit_dg (d := d) hp' (by omega),
      testBit_validB]
    simp only [ofDigit_eq_ccode (dig_lt t p) hd]
    by_cases ht : t < 3 ^ (n - 1) <;> by_cases h2 : dig t p = d <;>
      by_cases h3 : lastColor n t = c0 <;> simp [ht, h2, h3]
  · simp only [hp', ↓reduceIte]
    by_cases ht : t < 3 ^ (n - 1)
    · rcases hd with rfl | rfl
      · simp only [↓reduceIte, Nat.testBit_and, Nat.testBit_xor, testBit_h1 ht, testBit_h0 ht,
          testBit_allMask, ht, decide_true, ccode]
        cases lastColor n t <;> simp [cbit0, cbit1]
      · simp only [show (2 = 1) = False by simp, ↓reduceIte, Nat.testBit_and, testBit_h1 ht,
          testBit_h0 ht, testBit_allMask, ht, decide_true, ccode]
        cases lastColor n t <;> simp [cbit0, cbit1]
    · rcases hd with rfl | rfl <;> simp [Nat.testBit_and, testBit_h1_of_ge (not_lt.mp ht), ht]

/-- The colour of position `p` of the packed trace at `o`. -/
theorem getElem?_packedTrace {n : ℕ} {net : List (ℕ × ℕ)} {o p : ℕ} (hp : p < n) :
    (packedTrace n net o)[p]? = some (colorAt n (pos net o) p) := getElem?_decodeB hp

theorem testBit_apply_colB {n : ℕ} {net : List (ℕ × ℕ)} (hnet : Wf net) {p d : ℕ} (hp : p < n)
    (hd : d = 1 ∨ d = 2) (o : ℕ) :
    (apply net (colB n p d)).testBit o = true ↔
      PValid n net o ∧ colorAt n (pos net o) p = ccode d := by
  rw [testBit_apply hnet, testBit_colB hp hd]
  simp only [PValid, lastColor, and_assoc]
  exact decide_eq_true_iff

theorem testBit_apply_validB {n : ℕ} {net : List (ℕ × ℕ)} (hnet : Wf net) (o : ℕ) :
    (apply net (validB n)).testBit o = true ↔ PValid n net o := by
  rw [testBit_apply hnet, testBit_validB]
  simp only [PValid, lastColor, Bool.and_eq_true]
  exact and_congr decide_eq_true_iff decide_eq_true_iff

theorem colorAt_cases {n t p : ℕ} (hv : lastColor n t ≠ c0) :
    colorAt n t p = c1 ∨ colorAt n t p = c2 ∨ colorAt n t p = c3 := by
  unfold colorAt
  split_ifs
  · have := dig_lt t p
    match dig t p, this with
    | 0, _ => simp [ofDigit]
    | 1, _ => simp [ofDigit]
    | 2, _ => simp [ofDigit]
  · revert hv; cases lastColor n t <;> simp

/-! ### Bit-sliced counters -/

/-- Add the bit vector `a` to the bit-sliced counter `sl` (slice `i` holds bit `i` of every
count), modulo `2 ^ sl.length`. -/
def add1 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | s :: sl, a => (s ^^^ a) :: add1 sl (s &&& a)

/-- The count stored at bit `j` of a bit-sliced counter. -/
def val : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: sl, j => (if s.testBit j then 1 else 0) + 2 * val sl j

theorem two_mul_add_mod {x b m : ℕ} (hb : b < 2) (hm : 0 < m) :
    (2 * x + b) % (2 * m) = 2 * (x % m) + b := by
  have h := Nat.div_add_mod x m
  have hr := Nat.mod_lt x hm
  have e : 2 * x + b = 2 * m * (x / m) + (2 * (x % m) + b) := by
    calc 2 * x + b = 2 * (m * (x / m) + x % m) + b := by rw [h]
      _ = 2 * m * (x / m) + (2 * (x % m) + b) := by ring
  rw [e, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem two_mul_add_mod' {x b m : ℕ} (hb : b < 2) (hm : 0 < m) :
    (2 * x + b) % (2 * m) = 2 * (x % m) + b := by
  have h := Nat.div_add_mod x m
  have hr := Nat.mod_lt x hm
  have e : 2 * x + b = 2 * m * (x / m) + (2 * (x % m) + b) := by
    calc 2 * x + b = 2 * (m * (x / m) + x % m) + b := by rw [h]
      _ = 2 * m * (x / m) + (2 * (x % m) + b) := by ring
  rw [e, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

theorem val_lt (sl : List ℕ) (j : ℕ) : val sl j < 2 ^ sl.length := by
  induction sl with
  | nil => simp [val]
  | cons s sl ih =>
    simp only [val, List.length_cons, Nat.pow_succ]
    split_ifs <;> omega

theorem val_add1 (sl : List ℕ) (a j : ℕ) :
    val (add1 sl a) j = (val sl j + (if a.testBit j then 1 else 0)) % 2 ^ sl.length := by
  induction sl generalizing a with
  | nil => simp [add1, val, Nat.mod_one]
  | cons s sl ih =>
    simp only [add1, val, ih, Nat.testBit_xor, Nat.testBit_and, List.length_cons]
    have hp : 0 < 2 ^ sl.length := Nat.two_pow_pos _
    have hl := val_lt sl j
    rw [Nat.pow_succ, Nat.mul_comm _ 2]
    set v := val sl j
    set M := 2 ^ sl.length
    cases hs : s.testBit j <;> cases ha : a.testBit j <;>
      simp only [Bool.xor_false, Bool.false_xor, Bool.xor_self, Bool.and_false, Bool.false_and,
        Bool.and_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add]
    · rw [show 2 * v = 2 * v + 0 from rfl, two_mul_add_mod (by norm_num) hp]
      rfl
    · rw [Nat.add_comm, two_mul_add_mod (by norm_num) hp]
    · rw [Nat.add_comm 1 (2 * v), two_mul_add_mod (by norm_num) hp]
      omega
    · rw [show 1 + 2 * v + 1 = 2 * (v + 1) + 0 by ring, two_mul_add_mod (by norm_num) hp]
      simp

/-- **Bit-sliced equality**: bit `j` of `eqv sl v R` is set iff bit `j` of `R` is set and the
count at bit `j` is `v` modulo `2 ^ sl.length`. -/
def eqv : List ℕ → ℕ → ℕ → ℕ
  | [], _, R => R
  | s :: sl, v, R => (if v % 2 = 1 then s else s ^^^ R) &&& eqv sl (v / 2) R

theorem testBit_eqv (sl : List ℕ) (v R j : ℕ) :
    (eqv sl v R).testBit j = (R.testBit j && decide (val sl j = v % 2 ^ sl.length)) := by
  induction sl generalizing v with
  | nil => simp [eqv, val, Nat.mod_one]
  | cons s sl ih =>
    simp only [eqv, Nat.testBit_and, ih, val, List.length_cons]
    have hv : v % 2 ^ (sl.length + 1) = 2 * (v / 2 % 2 ^ sl.length) + v % 2 := by
      have e : v = 2 * (v / 2) + v % 2 := (Nat.div_add_mod v 2).symm
      conv_lhs => rw [e]
      rw [Nat.pow_succ, Nat.mul_comm _ 2, two_mul_add_mod (Nat.mod_lt _ (by norm_num))
        (Nat.two_pow_pos _)]
    simp only [hv]
    have h2 := Nat.mod_lt v (show 0 < 2 by norm_num)
    have := val_lt sl j
    have := Nat.mod_lt (v / 2) (Nat.two_pow_pos sl.length)
    cases hR : R.testBit j
    · simp
    · have h22 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases h22 with hv1 | hv1 <;> cases hs : s.testBit j <;>
        simp only [hv1, Nat.testBit_xor, hs, hR, ↓reduceIte, Bool.true_and, Bool.xor_true,
          Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, decide_eq_decide,
          Bool.false_eq_true, show ¬ ((0 : ℕ) = 1) by decide, Nat.zero_add, Nat.add_zero] <;>
        first
        | omega
        | (rw [eq_comm, decide_eq_false_iff_not]; omega)

/-- The bit-sliced count, over the positions `q < p`, of the bits set in `ns q`. -/
def cntAt (ns : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0, 0, 0, 0]
  | p + 1 => add1 (cntAt ns p) (ns p)

theorem length_add1 (sl : List ℕ) (a : ℕ) : (add1 sl a).length = sl.length := by
  induction sl generalizing a with
  | nil => rfl
  | cons s sl ih => simp [add1, ih]

theorem length_cntAt (ns : ℕ → ℕ) (p : ℕ) : (cntAt ns p).length = 4 := by
  induction p with
  | zero => rfl
  | succ p ih => simp [cntAt, length_add1, ih]

theorem val_cntAt (ns : ℕ → ℕ) (j p : ℕ) :
    val (cntAt ns p) j = ((List.range p).countP fun q => (ns q).testBit j) % 16 := by
  induction p with
  | zero => simp [cntAt, val]
  | succ p ih =>
    rw [cntAt, val_add1, ih, length_cntAt, List.range_succ, List.countP_append]
    simp only [List.countP_singleton]
    cases (ns p).testBit j <;> simp [Nat.add_mod]

/-! ### Positions of flips -/

theorem getElem?_flipL (F : ℕ → Bool) :
    ∀ (c : Colseq) (l p : ℕ), (flipL F l c)[p]? = c[p]?.map
      (fun e => if e = c1 then e else if F (l + nonc1 (c.take p)) then swap23 e else e) := by
  intro c
  induction c with
  | nil => intro l p; simp [flipL]
  | cons e c ih =>
    intro l p
    by_cases he : e = c1
    · cases p with
      | zero => simp [flipL, he]
      | succ p => simp [flipL, he, ih, nonc1]
    · cases p with
      | zero => simp [flipL, he, nonc1]
      | succ p =>
        simp only [flipL, he, ↓reduceIte, List.getElem?_cons_succ, ih, List.take_succ_cons]
        congr 1
        funext e'
        simp [nonc1, he, Nat.add_assoc, Nat.add_comm 1]

theorem nonc1_take_decodeB {n t : ℕ} :
    ∀ p ≤ n, nonc1 ((decodeB n t).take p) =
      (List.range p).countP fun q => colorAt n t q ≠ c1 := by
  intro p
  induction p with
  | zero => intro; simp [nonc1]
  | succ p ih =>
    intro hp
    rw [List.take_add_one, List.range_succ, List.countP_append, getElem?_decodeB (by omega)]
    simp only [nonc1, Option.toList_some, List.filter_append, List.length_append] at ih ⊢
    rw [ih (by omega)]
    by_cases h : colorAt n t p = c1 <;> simp [h]

/-! ### The group check -/

/-- The window of group `(off, w)` of a packed set: `(z >>> off) &&& (2 ^ w - 1)`. -/
def win (off w z : ℕ) : ℕ := (z >>> off) &&& (2 ^ w - 1)

theorem testBit_win (off w z j : ℕ) :
    (win off w z).testBit j = (z.testBit (off + j) && decide (j < w)) := by
  simp [win, Bool.and_comm]

theorem win_lt (off w z : ℕ) : win off w z < 2 ^ w :=
  Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))

/-- The all-ones window mask of group `k`. -/
def gR (n k : ℕ) : ℕ := 2 ^ groupWidth n k - 1

/-- The window of group `k` of a packed set. -/
def gw (n k z : ℕ) : ℕ := win (groupOffset n k) (groupWidth n k) z

/-- Window of the positions with colour `c2` at `p`. -/
def g2f (n k : ℕ) (y : List (ℕ × ℕ)) (p : ℕ) : ℕ := gw n k (y.getD p (0, 0)).1

/-- Window of the positions with colour `c3` at `p`. -/
def g3f (n k : ℕ) (y : List (ℕ × ℕ)) (p : ℕ) : ℕ := gw n k (y.getD p (0, 0)).2

/-- Window of the positions whose colour at `p` is not `c1`. -/
def nsf (n k : ℕ) (y : List (ℕ × ℕ)) (p : ℕ) : ℕ := g2f n k y p ||| g3f n k y p

/-- Window of the valid positions whose colour at `p` is `c1`. -/
def g1f (n k yv : ℕ) (y : List (ℕ × ℕ)) (p : ℕ) : ℕ := gw n k yv &&& (nsf n k y p ^^^ gR n k)

/-- Window of the positions where toggling in-slot bit `s` must swap the colour at `p`: `p` is
not `c1` and has local index `s` or `k - 1`. -/
def flipMask (n k : ℕ) (y : List (ℕ × ℕ)) (s p : ℕ) : ℕ :=
  nsf n k y p &&&
    (eqv (cntAt (nsf n k y) p) s (gR n k) ||| eqv (cntAt (nsf n k y) p) (k - 1) (gR n k))

/-- **The check of group `k`**: from the packed valid set `yv` and the packed colour sets
`y[p] = (positions with colour c2 at p, positions with colour c3 at p)`, check on the window of
group `k` that every position is valid, has `k` non-`c1` positions, and that toggling in-slot
bit `s` (`s + 1 < k`) keeps `c1` positions and swaps `c2`/`c3` exactly at the positions with
local index `s` or `k - 1`. -/
def groupCheck (n yv : ℕ) (y : List (ℕ × ℕ)) (k : ℕ) : Bool :=
  gw n k yv == gR n k && eqv (cntAt (nsf n k y) n) k (gR n k) == gR n k &&
  (List.range (k - 1)).all fun s =>
    (List.range n).all fun p =>
      let m := lmask (groupWidth n k) s
      let F := flipMask n k y s p
      tog m (2 ^ s) (g1f n k yv y p) == g1f n k yv y p &&
      tog m (2 ^ s) (g2f n k y p) == ((g2f n k y p &&& (F ^^^ gR n k)) ||| (g3f n k y p &&& F)) &&
      tog m (2 ^ s) (g3f n k y p) == ((g3f n k y p &&& (F ^^^ gR n k)) ||| (g2f n k y p &&& F))

/-- The packed colour sets of a network: `(c2 set, c3 set)` at every position `p < n`. -/
def colSets (n : ℕ) (net : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n).map fun p => (apply net (colB n p 1), apply net (colB n p 2))

theorem colSets_getD {n : ℕ} {net : List (ℕ × ℕ)} {p : ℕ} (hp : p < n) :
    (colSets n net).getD p (0, 0) = (apply net (colB n p 1), apply net (colB n p 2)) := by
  simp [colSets, List.getD_eq_getElem?_getD, hp]

section Sound

variable {n : ℕ} {net : List (ℕ × ℕ)} {k : ℕ}

theorem testBit_gw (z j : ℕ) :
    (gw n k z).testBit j = (z.testBit (groupOffset n k + j) && decide (j < groupWidth n k)) :=
  testBit_win _ _ _ _

theorem testBit_gR (j : ℕ) : (gR n k).testBit j = decide (j < groupWidth n k) := by
  simp [gR, Nat.testBit_two_pow_sub_one]

theorem testBit_g2f (hnet : Wf net) {p : ℕ} (hp : p < n) (j : ℕ) :
    (g2f n k (colSets n net) p).testBit j = true ↔ j < groupWidth n k ∧
      PValid n net (groupOffset n k + j) ∧
      colorAt n (pos net (groupOffset n k + j)) p = c2 := by
  rw [g2f, colSets_getD hp, testBit_gw, Bool.and_eq_true, testBit_apply_colB hnet hp (Or.inl rfl)]
  simp only [ccode, ↓reduceIte, decide_eq_true_eq]
  tauto

theorem testBit_g3f (hnet : Wf net) {p : ℕ} (hp : p < n) (j : ℕ) :
    (g3f n k (colSets n net) p).testBit j = true ↔ j < groupWidth n k ∧
      PValid n net (groupOffset n k + j) ∧
      colorAt n (pos net (groupOffset n k + j)) p = c3 := by
  rw [g3f, colSets_getD hp, testBit_gw, Bool.and_eq_true, testBit_apply_colB hnet hp (Or.inr rfl)]
  simp only [ccode, show (2 = 1) = False by simp, ↓reduceIte, decide_eq_true_eq]
  tauto

theorem testBit_nsf (hnet : Wf net) {p : ℕ} (hp : p < n) {j : ℕ} (hj : j < groupWidth n k)
    (hv : PValid n net (groupOffset n k + j)) :
    (nsf n k (colSets n net) p).testBit j = true ↔
      colorAt n (pos net (groupOffset n k + j)) p ≠ c1 := by
  rw [nsf, Nat.testBit_or, Bool.or_eq_true, testBit_g2f hnet hp, testBit_g3f hnet hp]
  rcases colorAt_cases (n := n) (p := p) hv.2 with h | h | h <;> simp [h, hj, hv]

theorem val_cnt (hnet : Wf net) {p : ℕ} (hp : p ≤ n) {j : ℕ} (hj : j < groupWidth n k)
    (hv : PValid n net (groupOffset n k + j)) :
    val (cntAt (nsf n k (colSets n net)) p) j =
      nonc1 ((packedTrace n net (groupOffset n k + j)).take p) % 16 := by
  rw [val_cntAt, packedTrace, nonc1_take_decodeB p hp]
  congr 1
  apply List.countP_congr
  intro q hq
  rw [List.mem_range] at hq
  rw [testBit_nsf hnet (by omega) hj hv]
  simp

theorem length_flipL (F : ℕ → Bool) :
    ∀ (l : ℕ) (c : Colseq), (flipL F l c).length = c.length := by
  intro l c
  induction c generalizing l with
  | nil => rfl
  | cons e c ih => by_cases he : e = c1 <;> simp [flipL, he, ih]

theorem nonc1_le_length (c : Colseq) : nonc1 c ≤ c.length := List.length_filter_le _ _

/-- **Soundness of the group check**: a passing check of group `k` (even, `2 ≤ k ≤ n < 16`) on
the packed sets of a well-formed network gives the slot structure `GroupOK n net k`. -/
theorem groupOK_of_groupCheck (hnet : Wf net) (hn : n < 16) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hke : k % 2 = 0) (h : groupCheck n (apply net (validB n)) (colSets n net) k = true) :
    GroupOK n net k := by
  simp only [groupCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hgv, hcnt⟩, htg⟩ := h
  have hwd : 2 ^ (k - 1) ∣ groupWidth n k := by
    unfold groupWidth
    have h1 : k ≠ 0 := by omega
    have h2 : ¬ k % 2 = 1 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact Dvd.intro_left _ rfl
  have hvalid : ∀ j < groupWidth n k, PValid n net (groupOffset n k + j) := by
    intro j hj
    have := congrArg (fun z => z.testBit j) hgv
    simp only [testBit_gw, testBit_gR, hj, decide_true, Bool.and_true] at this
    exact (testBit_apply_validB hnet _).mp this
  have hlen : ∀ o, (packedTrace n net o).length = n := fun o => length_decodeB (by omega)
  have hcount : ∀ j < groupWidth n k, nonc1 (packedTrace n net (groupOffset n k + j)) = k := by
    intro j hj
    have := congrArg (fun z => z.testBit j) hcnt
    simp only [testBit_eqv, testBit_gR, hj, decide_true, Bool.true_and, length_cntAt,
      decide_eq_true_eq] at this
    rw [val_cnt hnet le_rfl hj (hvalid j hj), List.take_of_length_le (hlen _).le] at this
    have h1 := nonc1_le_length (packedTrace n net (groupOffset n k + j))
    rw [hlen] at h1
    omega
  refine ⟨hvalid, hcount, ?_⟩
  intro j hj s hs
  have hds : 2 ^ (s + 1) ∣ groupWidth n k := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hwd
  have hj' := xor_two_pow_lt hds hj
  have hv := hvalid j hj
  have hv' := hvalid _ hj'
  apply List.ext_getElem?
  intro p
  by_cases hp : p < n
  swap
  · rw [List.getElem?_eq_none (by rw [hlen]; omega), List.getElem?_eq_none (by
      rw [length_flipL, hlen]; omega)]
  rw [getElem?_packedTrace hp, getElem?_flipL, getElem?_packedTrace hp]
  simp only [Option.map_some, Option.some.injEq, Nat.zero_add]
  obtain ⟨⟨e1, e2⟩, e3⟩ := htg s (by omega) p hp
  have hLp := val_cnt hnet hp.le hj hv
  have hLlt : nonc1 ((packedTrace n net (groupOffset n k + j)).take p) ≤ p :=
    (nonc1_le_length _).trans (by simp)
  set Lp := nonc1 ((packedTrace n net (groupOffset n k + j)).take p) with hLp_def
  set c := colorAt n (pos net (groupOffset n k + j)) p with hc
  set c' := colorAt n (pos net (groupOffset n k + (j ^^^ 2 ^ s))) p with hc'
  have hR : (gR n k).testBit j = true := by simp [testBit_gR, hj]
  have hF : (flipMask n k (colSets n net) s p).testBit j = true ↔
      c ≠ c1 ∧ (Lp = s ∨ Lp = k - 1) := by
    rw [flipMask, Nat.testBit_and, Nat.testBit_or, testBit_eqv, testBit_eqv, length_cntAt, hLp,
      hR, Bool.and_eq_true, testBit_nsf hnet hp hj hv]
    simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
    have : Lp % 16 = Lp := Nat.mod_eq_of_lt (by omega)
    rw [this, show 2 ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (show s < 16 by omega),
      Nat.mod_eq_of_lt (show k - 1 < 16 by omega)]
  have hg1lt : ∀ z, g1f n k z (colSets n net) p < 2 ^ groupWidth n k := fun z =>
    Nat.lt_of_le_of_lt Nat.and_le_left (win_lt _ _ _)
  have t1 := congrArg (fun z => z.testBit j) e1
  have t2 := congrArg (fun z => z.testBit j) e2
  have t3 := congrArg (fun z => z.testBit j) e3
  rw [testBit_tog hds (hg1lt _)] at t1
  rw [testBit_tog hds (show g2f n k (colSets n net) p < 2 ^ groupWidth n k from win_lt _ _ _)]
    at t2
  rw [testBit_tog hds (show g3f n k (colSets n net) p < 2 ^ groupWidth n k from win_lt _ _ _)]
    at t3
  have hRx : ∀ x < groupWidth n k, (gR n k).testBit x = true := fun x hx => by
    simp [testBit_gR, hx]
  have hg1 : ∀ x < groupWidth n k, (g1f n k (apply net (validB n)) (colSets n net) p).testBit x =
      !(nsf n k (colSets n net) p).testBit x := by
    intro x hx
    simp only [g1f, Nat.testBit_and, Nat.testBit_xor, testBit_gw, hRx x hx, hx, decide_true,
      Bool.and_true, (testBit_apply_validB hnet _).mpr (hvalid x hx), Bool.true_and,
      Bool.xor_true]
  have hns : ∀ x < groupWidth n k, (nsf n k (colSets n net) p).testBit x =
      decide (colorAt n (pos net (groupOffset n k + x)) p ≠ c1) := by
    intro x hx
    rw [Bool.eq_iff_iff, testBit_nsf hnet hp hx (hvalid x hx)]
    simp
  have hc2 : ∀ x < groupWidth n k, (g2f n k (colSets n net) p).testBit x =
      decide (colorAt n (pos net (groupOffset n k + x)) p = c2) := by
    intro x hx
    rw [Bool.eq_iff_iff, testBit_g2f hnet hp]
    simp [hx, hvalid x hx]
  have hc3 : ∀ x < groupWidth n k, (g3f n k (colSets n net) p).testBit x =
      decide (colorAt n (pos net (groupOffset n k + x)) p = c3) := by
    intro x hx
    rw [Bool.eq_iff_iff, testBit_g3f hnet hp]
    simp [hx, hvalid x hx]
  have hFb : (flipMask n k (colSets n net) s p).testBit j =
      decide (c ≠ c1 ∧ (Lp = s ∨ Lp = k - 1)) := by
    rw [Bool.eq_iff_iff, hF]; simp
  rw [hg1 _ hj', hg1 _ hj, hns _ hj', hns _ hj] at t1
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hc2 _ hj', hc3 _ hj', hc2 _ hj,
    hc3 _ hj, hFb, hRx j hj] at t2 t3
  rw [← hc] at t1 t2 t3
  rw [← hc'] at t1 t2 t3
  have htf : togFlip k s Lp = decide (Lp = s ∨ Lp = k - 1) := by
    unfold togFlip
    by_cases h1 : Lp = s <;> by_cases h2 : Lp = k - 1 <;> simp [h1, h2] <;> omega
  rw [htf]
  have hcc : c = c1 ∨ c = c2 ∨ c = c3 := by rw [hc]; exact colorAt_cases hv.2
  have hcc' : c' = c1 ∨ c' = c2 ∨ c' = c3 := by rw [hc']; exact colorAt_cases hv'.2
  clear_value c c' Lp
  clear hc hc' hLp_def hLp hF hFb hc2 hc3 hns hg1 e1 e2 e3 htg
  rcases hcc with h | h | h <;> rcases hcc' with h' | h' | h' <;> subst h h' <;>
    by_cases hL : Lp = s ∨ Lp = k - 1 <;> simp_all [swap23]

/-- Bit test that every delta swap of a network is well formed. -/
def wfB (net : List (ℕ × ℕ)) : Bool := net.all fun q => q.1 &&& (q.1 <<< q.2) == 0

theorem wf_of_wfB {net : List (ℕ × ℕ)} (h : wfB net = true) : Wf net := by
  intro q hq
  have := List.all_eq_true.mp h q hq
  simpa [WfSwap] using this

/-- **The network check** for ring size `n`: `2 ≤ n < 16`, the delta swaps are well formed, and
every group `2 (i + 1)` (`i < n / 2`) passes `groupCheck`. -/
def netCheck (n : ℕ) (net : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ n) && decide (n < 16) && wfB net &&
    (List.range (n / 2)).all fun i =>
      groupCheck n (apply net (validB n)) (colSets n net) (2 * (i + 1))

/-- **Soundness of the network check.** -/
theorem groupOK_of_netCheck (h : netCheck n net = true) :
    2 ≤ n ∧ Wf net ∧ ∀ i < n / 2, GroupOK n net (2 * (i + 1)) := by
  simp only [netCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨h2, h16⟩, hwf⟩, hg⟩ := h
  have hnet := wf_of_wfB hwf
  exact ⟨h2, hnet, fun i hi =>
    groupOK_of_groupCheck hnet h16 (by omega) (by omega) (by omega) (hg i hi)⟩

end Sound

end NetCheck

end MetaMathlibExt.FourColor
