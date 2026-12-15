/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership.Machine
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.CookLevin

/-!
# Decoding a 0-1 matrix input

A bit string decodes to a pair of a natural number `n` and a list of natural numbers exactly when
it is a self-delimited block followed by self-delimited blocks (`decode_pair`); entries `0` and `1`
are the blocks `[]` and `[true]` (`decodeNat_le_one`). The finite automaton `syntaxOk` recognizes
these inputs (`syntaxOk_iff`). Binary numerals are normalized by `canon` (`decodeNat_eq_val`) and
decremented by `dec` (`dec_spec`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership

open MetaMathlibExt BitstringEncoding BinaryNatEncoding Computability

/-! ### Decoding the matrix input -/

-- A bit string parses into the self-delimited payloads `bs` exactly when it is the concatenation of
-- their self-delimited forms.
theorem undelimitBlocks_eq_some (r : List Bool) (bs : List (List Bool)) :
    undelimitBlocks r = some bs ↔ r = (bs.map delimit).flatten := by
  constructor
  · exact Cslib.Complexity.PolynomialEncoding.blocks_decode_sound
  · rintro rfl
    exact undelimitBlocks_flatten_delimit bs

-- The canonical decoding of a pair on a self-delimited block $p$ followed by $r$ decodes $p$ as the
-- first component and $r$ as the second, and fails when either fails.
theorem decode_delimit_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) : bitDecode (α := α × β) (delimit p ++ r) =
      match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  rfl

/-- **Decoding a matrix input.** A bit string $x$ decodes, in the canonical bit-string encoding of
pairs of a natural number and a finite list of natural numbers, to the pair $(n, e)$ exactly
when there are bit strings $d$ and $b_0, \dots, b_{k-1}$ such that $x$ is the self-delimited form
of $d$ followed by the self-delimited forms of $b_0, \dots, b_{k-1}$, $n$ is the number that $d$
encodes in binary, and $e$ is the list of the numbers that $b_0, \dots, b_{k-1}$ encode in
binary. -/
theorem decode_pair (x : List Bool) (n : ℕ) (es : List ℕ) :
    bitDecode (α := ℕ × List ℕ) x = some (n, es) ↔
      ∃ (nb : List Bool) (bs : List (List Bool)), x = delimit nb ++ (bs.map delimit).flatten ∧
        n = decodeNat nb ∧
        es = bs.map decodeNat := by
  constructor
  · intro h
    obtain ⟨p, r, hx, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hr
    obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
    refine ⟨p, bs, by rw [hx, (undelimitBlocks_eq_some _ _).mp hb], ?_, rfl⟩
    exact (Option.some.inj hp).symm
  · rintro ⟨nb, bs, rfl, rfl, rfl⟩
    rw [decode_delimit_append, Cslib.Complexity.PolynomialEncoding.decode_list_nat,
      undelimitBlocks_flatten_delimit]
    rfl

theorem decodePosNum_ne_one_of {l : List Bool} (h : l ≠ [] ∧ l ≠ [true]) :
    decodePosNum l ≠ PosNum.one := by
  match l, h with
  | false :: l, _ => simp [decodePosNum]
  | true :: [], h => simp at h
  | true :: b :: l, _ => simp [decodePosNum]

/-- **Binary numerals of value at most one.** The natural number that a bit string $b$ encodes in
binary is at most $1$ exactly when $b$ is the empty string or the one-bit string
$(\mathrm{true})$. -/
theorem decodeNat_le_one (b : List Bool) : decodeNat b ≤ 1 ↔ b = [] ∨ b = [true] := by
  constructor
  · intro h
    by_contra hb
    push Not at hb
    have h1 : decodeNat b = (decodePosNum b : ℕ) := by
      simp [decodeNat, decodeNum, hb.1]
    have h2 := decodePosNum_ne_one_of hb
    have h3 : (1 : ℕ) < (decodePosNum b : ℕ) := by
      rcases hp : decodePosNum b with _ | p | p
      · exact absurd hp h2
      · simp only [PosNum.cast_bit1]
        have := PosNum.cast_pos (α := ℕ) p
        omega
      · simp only [PosNum.cast_bit0]
        have := PosNum.cast_pos (α := ℕ) p
        omega
    omega
  · rintro (rfl | rfl) <;> decide

/-! ### Binary numerals -/

-- Value of a binary numeral. The value of a little-endian bit string: $\mathrm{val}([]) = 0$
-- and $\mathrm{val}(b :: l) = b + 2\,\mathrm{val}(l)$.
def val : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * val l

-- Canonical binary numerals. A bit string is canonical when its last bit, if any, is `true`.
def Canon (c : List Bool) : Prop := c.getLast? ≠ some false

theorem decodePosNum_val (l : List Bool) :
    (decodePosNum l : ℕ) = val (l ++ if l.getLast? = some true then [] else [true]) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases l with
    | nil => cases b <;> rfl
    | cons a l =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (show (a :: l).getLast?.isSome by simp)
      rw [hd] at ih
      cases b <;> simp [decodePosNum, val, hd, ih, PosNum.cast_bit0, PosNum.cast_bit1] <;> omega

-- The binary decoding of a bit string is the value of its canonical form.
theorem decodeNat_eq_val (nb : List Bool) : decodeNat nb = val (canon nb) := by
  cases nb with
  | nil => rfl
  | cons a l =>
    have h1 : decodeNat (a :: l) = (decodePosNum (a :: l) : ℕ) := by
      simp [decodeNat, decodeNum]
    rw [h1, decodePosNum_val, canon]
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (show (a :: l).getLast?.isSome by simp)
    rw [hd]
    cases d <;> rfl

theorem canon_canon (nb : List Bool) : Canon (canon nb) := by
  unfold Canon canon
  cases h : nb.getLast? with
  | none => simp_all [fix]
  | some d => cases d <;> simp [fix, h, List.getLast?_append]

theorem val_eq_zero {c : List Bool} (hc : Canon c) : val c = 0 ↔ c = [] := by
  induction c with
  | nil => simp [val]
  | cons b l ih =>
    simp only [val, reduceCtorEq, iff_false]
    cases l with
    | nil => cases b <;> simp_all [Canon]
    | cons a l =>
      have hl : Canon (a :: l) := by simpa [Canon, List.getLast?_cons_cons] using hc
      have := (ih hl).not.mpr (by simp)
      omega

-- The decrement of a nonempty canonical numeral is canonical and has value one less.
theorem dec_spec {c : List Bool} (hc : Canon c) (hne : c ≠ []) :
    Canon (dec c) ∧ val (dec c) + 1 = val c := by
  induction c with
  | nil => exact absurd rfl hne
  | cons b l ih =>
    match b, l with
    | false, [] => simp [Canon] at hc
    | false, a :: l =>
      have hl : Canon (a :: l) := by simpa [Canon, List.getLast?_cons_cons] using hc
      obtain ⟨h1, h2⟩ := ih hl (by simp)
      have hv := (val_eq_zero hl).not.mpr (by simp)
      refine ⟨?_, ?_⟩
      · unfold Canon at h1 ⊢
        cases hd : dec (a :: l) with
        | nil => simp [dec, hd]
        | cons d ds => simpa [dec, hd, List.getLast?_cons_cons] using h1
      · simp only [dec, val, Bool.toNat_true, Bool.toNat_false] at h2 ⊢
        omega
    | true, [] => simp [dec, Canon, val]
    | true, a :: l =>
      have hl : Canon (a :: l) := by simpa [Canon, List.getLast?_cons_cons] using hc
      refine ⟨by simpa [dec, Canon, List.getLast?_cons_cons] using hl, ?_⟩
      simp [dec, val]
      omega

/-! ### The syntax check -/

-- States of the syntax check. The six states `a`, `b`, `e0`, `e1`, `e2` and `dead` of the
-- automaton `stepV`.
inductive QV
  | a | b | e0 | e1 | e2 | dead
  deriving DecidableEq

instance : Fintype QV where
  elems := ⟨↑[QV.a, .b, .e0, .e1, .e2, .dead], by decide⟩
  complete x := by cases x <;> decide

-- Transitions of the syntax check. In `a`, `true` moves to `b` and `false` to `e0`; `b` moves
-- to `a` on every bit. In `e0`, `false` stays in `e0` and `true` moves to `e1`; in `e1`, `true`
-- moves to `e2`; in `e2`, `false` moves to `e0`. Every other transition moves to `dead`.
def stepV : QV → Bool → QV
  | .a, true => .b
  | .a, false => .e0
  | .b, _ => .a
  | .e0, false => .e0
  | .e0, true => .e1
  | .e1, true => .e2
  | .e2, false => .e0
  | _, _ => .dead

theorem foldl_dead (x : List Bool) : x.foldl stepV .dead = .dead := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [stepV] using ih

theorem foldl_e0 (x : List Bool) :
    x.foldl stepV .e0 = .e0 ↔
      ∃ bs : List (List Bool), (∀ b ∈ bs, b = [] ∨ b = [true]) ∧ x = (bs.map delimit).flatten := by
  constructor
  · intro h
    induction hn : x.length using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      match x with
      | [] => exact ⟨[], by simp, rfl⟩
      | false :: r =>
        obtain ⟨bs, hbs, rfl⟩ := ih r.length (by simp only [← hn, List.length_cons]; omega) r
          (by simpa [stepV] using h) rfl
        exact ⟨[] :: bs, by simpa using hbs, rfl⟩
      | true :: true :: false :: r =>
        obtain ⟨bs, hbs, rfl⟩ :=
          ih r.length (by simp only [← hn, List.length_cons]; omega) r
            (by simpa [stepV] using h) rfl
        exact ⟨[true] :: bs, by simpa using hbs, rfl⟩
      | [true] => simp [stepV] at h
      | [true, true] => simp [stepV] at h
      | true :: false :: r => simp [stepV, foldl_dead] at h
      | true :: true :: true :: r => simp [stepV, foldl_dead] at h
  · rintro ⟨bs, hbs, rfl⟩
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rcases hbs b (by simp) with rfl | rfl <;>
        simpa [delimit, stepV] using ih (fun b hb => hbs b (by simp [hb]))

theorem foldl_a (x : List Bool) :
    x.foldl stepV .a = .e0 ↔ ∃ nb r, x = delimit nb ++ r ∧ r.foldl stepV .e0 = .e0 := by
  constructor
  · intro h
    induction hn : x.length using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      match x with
      | [] => simp at h
      | false :: r => exact ⟨[], r, rfl, by simpa [stepV] using h⟩
      | true :: b :: r =>
        obtain ⟨nb, r', rfl, h'⟩ :=
          ih r.length (by simp only [← hn, List.length_cons]; omega) r
            (by simpa [stepV] using h) rfl
        exact ⟨b :: nb, r', rfl, h'⟩
      | [true] => simp [stepV] at h
  · rintro ⟨nb, r, rfl, h⟩
    induction nb with
    | nil => simpa [delimit, stepV] using h
    | cons b nb ih => simpa [delimit, stepV] using ih

/-- **Syntax check of 0-1 matrix inputs.** Write $1$ for true and $0$ for false. The Boolean test
on bit strings that runs on $x$, from the start state $a$, the deterministic finite automaton with
states $a$, $b$, $e_0$, $e_1$, $e_2$ and a dead state and transitions
$a \xrightarrow{1} b$, $a \xrightarrow{0} e_0$, $b \xrightarrow{0} a$, $b \xrightarrow{1} a$,
$e_0 \xrightarrow{0} e_0$, $e_0 \xrightarrow{1} e_1$, $e_1 \xrightarrow{1} e_2$,
$e_2 \xrightarrow{0} e_0$, every other transition (those from the dead state included) going to
the dead state, and is true exactly when the run ends in $e_0$. -/
def syntaxOk (x : List Bool) : Bool := decide (x.foldl stepV .a = .e0)

/-- **The syntax check recognizes 0-1 matrix inputs.** A bit string $x$ passes the syntax check
of 0-1 matrix inputs exactly when there are bit strings $d$ and $b_0, \dots, b_{k-1}$, each $b_j$
the empty string or the one-bit string $(\mathrm{true})$, such that $x$ is the self-delimited
form of $d$ followed by the self-delimited forms of $b_0, \dots, b_{k-1}$. -/
theorem syntaxOk_iff (x : List Bool) :
    syntaxOk x = true ↔ ∃ (nb : List Bool) (bs : List (List Bool)),
      x = delimit nb ++ (bs.map delimit).flatten ∧
      ∀ b ∈ bs, b = [] ∨ b = [true] := by
  simp only [syntaxOk, decide_eq_true_eq, foldl_a, foldl_e0]
  constructor
  · rintro ⟨nb, r, rfl, bs, hbs, rfl⟩
    exact ⟨nb, bs, rfl, hbs⟩
  · rintro ⟨nb, bs, rfl, hbs⟩
    exact ⟨nb, _, rfl, bs, hbs, rfl⟩

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Membership
