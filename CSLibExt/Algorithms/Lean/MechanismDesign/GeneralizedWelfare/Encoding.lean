/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost

@[expose] public section

/-!
# Self-delimiting binary codes for the generalized-welfare inputs

The serial algorithm reads the following binary frames and sequences of frames:

* a bit list `x` is coded as `0 x₀ 0 x₁ … 0 xₖ₋₁ 1 1` (`encBits`, length `2|x| + 2`);
* a binary rational `((p, n), d)`, denoting `(p - n) / d`, as three frames in this order: the
  positive part `p`, the negative part `n`, then the denominator `d`, each coded by `encBits`
  (`encQ`, length `2 · bitsQ q + 4`);
* a list of rationals as their codes in turn (`encQs`), a table of rows as its rows in turn
  (`encRows`); the number of entries and the shape of a table are not in these codes, and must
  be supplied (in practice by a header);
* a natural number `k` in unary, `1ᵏ 0` (`encUnary`).

The decoders (`decBitsT`, `decDenT`, `decQT`, `decQsT`, `decRowsT`, `decUnaryT`) are counted in
`TimeM ℕ`:

* `decBitsT` charges one tick per symbol pair it reads, `0 b` or the terminator `1 1`; a failing
  probe also costs one tick: on empty input, on a single remaining bit, or on the invalid pair
  `1 0`, it charges one tick and fails;
* `decUnaryT` charges one tick per unary symbol read, and one tick when it finds the input empty
  and fails;
* the positivity check of a denominator (`anyTrueT`) charges one tick per bit examined and stops
  at the first `true`, so a denominator whose lowest set bit comes early costs few ticks.

Each decoder is proved

* complete: it decodes the code of a valid value followed by any suffix (`decQT_enc`, …);
* sound: whatever it accepts is the code of a valid value followed by the remaining suffix
  (`decQT_sound`, …), so invalid inputs, including zero denominators, are rejected. The codes of
  bit lists and rationals are prefix-free (`encQ_prefix_free`). The codes of lists and tables are
  prefix-free only once the number of entries, or the table shape, is supplied to the decoder:
  `encQs [q]` is a proper prefix of `encQs [q, q]`;
* linear: its ticks never exceed the input length plus one (the extra tick pays for a failing
  probe at the end of the input), and on success the ticks plus the length of the remaining
  suffix never exceed the input length (`Consumes`).
-/

namespace CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding

open Cslib.Algorithms.Lean
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost

/-! ### Codes -/

/-- Code of a bit list: each bit `b` as `0 b`, then the terminator `1 1`. -/
def encBits : Bits → List Bool
  | [] => [true, true]
  | b :: bs => false :: b :: encBits bs

@[simp] theorem encBits_length : ∀ x : Bits, (encBits x).length = 2 * x.length + 2
  | [] => rfl
  | _ :: bs => by simp [encBits, encBits_length bs]; ring

/-- Code of a binary rational `((p, n), d)`, which denotes `(p - n) / d`: the frame of the
positive part `p`, then the frame of the negative part `n`, then the frame of the denominator `d`,
each coded by `encBits`. -/
def encQ (q : BQ) : List Bool := encBits q.1.1 ++ encBits q.1.2 ++ encBits q.2

theorem encQ_length (q : BQ) : (encQ q).length = 2 * bitsQ q + 4 := by
  simp [encQ, bitsQ]; ring

/-- Code of a list of binary rationals: the codes in turn, with no length field. The number of
entries must be supplied to the decoder (`decQsT`): `encQs [q]` is a proper prefix of
`encQs [q, q]`. -/
def encQs : List BQ → List Bool
  | [] => []
  | q :: l => encQ q ++ encQs l

/-- Code of a table: the rows in turn, with no shape field. The number of rows and the row
length must be supplied to the decoder (`decRowsT`). -/
def encRows : List (List BQ) → List Bool
  | [] => []
  | r :: t => encQs r ++ encRows t

/-- Unary code `1ᵏ 0`. -/
def encUnary (k : ℕ) : List Bool := List.replicate k true ++ [false]

@[simp] theorem encUnary_length (k : ℕ) : (encUnary k).length = k + 1 := by simp [encUnary]

/-! ### Counted decoders and their combinators -/

/-- A counted decoder: on success, the value and the unread suffix. -/
abbrev Dec (α : Type) := List Bool → TimeM ℕ (Option (α × List Bool))

/-- Run `d1`, then `d2` on its value and the unread suffix. -/
def seqT {α β : Type} (d1 : Dec α) (d2 : α → Dec β) : Dec β := fun w => do
  let r ← d1 w
  match r with
  | none => pure none
  | some p => d2 p.1 p.2

/-- Return a value without reading. -/
def retD {α : Type} (a : α) : Dec α := fun w => pure (some (a, w))

/-- **Linear cost.** On every input `w` the decoder takes at most `w.length + 1` ticks (the extra
tick pays for a failing probe at the end of the input), and when it succeeds with unread suffix
`rest`, its ticks plus `rest.length` are at most `w.length`. -/
def Consumes {α : Type} (d : Dec α) : Prop :=
  ∀ w, (d w).time ≤ w.length + 1 ∧ ∀ a rest, (d w).ret = some (a, rest) →
    (d w).time + rest.length ≤ w.length

theorem retD_consumes {α : Type} (a : α) : Consumes (retD a) := by
  intro w; simp [retD]

theorem seqT_consumes {α β : Type} {d1 : Dec α} {d2 : α → Dec β} (h1 : Consumes d1)
    (h2 : ∀ a, Consumes (d2 a)) : Consumes (seqT d1 d2) := by
  intro w
  obtain ⟨t1, s1⟩ := h1 w
  cases hr : (d1 w).ret with
  | none =>
    simp only [seqT, TimeM.time_bind, TimeM.ret_bind, hr, TimeM.time_pure, add_zero]
    exact ⟨t1, fun a rest h => by simp [TimeM.ret_pure] at h⟩
  | some p =>
    obtain ⟨t2, s2⟩ := h2 p.1 p.2
    have hs := s1 p.1 p.2 hr
    simp only [seqT, TimeM.time_bind, TimeM.ret_bind, hr]
    refine ⟨by omega, fun a rest h => ?_⟩
    have := s2 a rest h
    omega

theorem seqT_ret_of {α β : Type} {d1 : Dec α} {d2 : α → Dec β} {w : List Bool} {a : α}
    {w' : List Bool} (h : (d1 w).ret = some (a, w')) : (seqT d1 d2 w).ret = (d2 a w').ret := by
  simp [seqT, h]

theorem seqT_ret_some {α β : Type} {d1 : Dec α} {d2 : α → Dec β} {w : List Bool} {b : β × List Bool}
    (h : (seqT d1 d2 w).ret = some b) :
    ∃ a w', (d1 w).ret = some (a, w') ∧ (d2 a w').ret = some b := by
  simp only [seqT, TimeM.ret_bind] at h
  cases hr : (d1 w).ret with
  | none => rw [hr] at h; simp at h
  | some p => rw [hr] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem retD_ret_some {α : Type} {a : α} {w : List Bool} {b : α × List Bool}
    (h : (retD a w).ret = some b) : b = (a, w) := by
  simp [retD] at h; exact h.symm

/-! ### Bit lists -/

/-- Decode the code of a bit list. Each step reads one symbol pair and charges one tick: `0 b`
appends `b`, and `1 1` ends the code. A failing probe also charges one tick: on empty input, on a
single remaining bit, or on the pair `1 0`, the decoder fails. -/
def decBitsT : List Bool → TimeM ℕ (Option (Bits × List Bool))
  | false :: b :: rest => do
    TimeM.tick 1
    let r ← decBitsT rest
    pure (r.map fun p => (b :: p.1, p.2))
  | true :: true :: rest => do
    TimeM.tick 1
    pure (some ([], rest))
  | [] => do
    TimeM.tick 1
    pure none
  | [_] => do
    TimeM.tick 1
    pure none
  | true :: false :: _ => do
    TimeM.tick 1
    pure none

theorem decBitsT_enc : ∀ (x : Bits) (rest : List Bool),
    (decBitsT (encBits x ++ rest)).ret = some (x, rest) ∧
      (decBitsT (encBits x ++ rest)).time = x.length + 1
  | [], rest => by simp [encBits, decBitsT]
  | b :: bs, rest => by
    obtain ⟨h1, h2⟩ := decBitsT_enc bs rest
    simp only [encBits, List.cons_append, decBitsT, TimeM.ret_bind, TimeM.ret_pure, h1,
      TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, h2, List.length_cons]
    exact ⟨rfl, by omega⟩

theorem decBitsT_sound : ∀ (w : List Bool) (x : Bits) (rest : List Bool),
    (decBitsT w).ret = some (x, rest) →
      w = encBits x ++ rest ∧ (decBitsT w).time = x.length + 1
  | false :: b :: w', x, rest, h => by
    simp only [decBitsT, TimeM.ret_bind, TimeM.ret_pure] at h
    cases hr : (decBitsT w').ret with
    | none => simp [hr] at h
    | some p =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hw, ht⟩ := decBitsT_sound w' p.1 p.2 hr
      refine ⟨by rw [hw]; rfl, ?_⟩
      simp only [decBitsT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ht,
        List.length_cons]
      omega
  | true :: true :: w', x, rest, h => by
    simp only [decBitsT, TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [decBitsT, encBits]
  | [], _, _, h => by simp [decBitsT] at h
  | [_], _, _, h => by simp [decBitsT] at h
  | true :: false :: _, _, _, h => by simp [decBitsT] at h

theorem decBitsT_time_le : ∀ w : List Bool, (decBitsT w).time ≤ w.length + 1
  | false :: b :: w' => by
    have := decBitsT_time_le w'
    simp only [decBitsT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    omega
  | true :: true :: _ => by simp [decBitsT]
  | [] => by simp [decBitsT]
  | [_] => by simp [decBitsT]
  | true :: false :: _ => by simp [decBitsT]

theorem decBitsT_consumes : Consumes decBitsT := by
  intro w
  refine ⟨decBitsT_time_le w, fun x rest h => ?_⟩
  obtain ⟨hw, ht⟩ := decBitsT_sound w x rest h
  rw [ht, hw, List.length_append, encBits_length]; omega

/-! ### Positive denominators -/

/-- Whether a bit list has a set bit: one tick per bit examined, stopping at the first `true`. -/
def anyTrueT : Bits → TimeM ℕ Bool
  | [] => pure false
  | b :: bs => do
    TimeM.tick 1
    if b then pure true else anyTrueT bs

theorem anyTrueT_ret : ∀ x : Bits, (anyTrueT x).ret = decide (0 < val x)
  | [] => by simp [anyTrueT]
  | b :: bs => by
    cases b
    · simp [anyTrueT, anyTrueT_ret bs]
    · simp [anyTrueT]

theorem anyTrueT_time_le : ∀ x : Bits, (anyTrueT x).time ≤ x.length
  | [] => by simp [anyTrueT]
  | b :: bs => by
    have := anyTrueT_time_le bs
    cases b
    · simp [anyTrueT]; omega
    · simp [anyTrueT]

/-- Decode a denominator: decode a bit list, then scan it for a set bit, charging one tick per
bit examined up to and including the first `true` (every bit if there is none); reject unless
its value is positive. -/
def decDenT : Dec Bits := fun w => do
  let r ← decBitsT w
  match r with
  | none => pure none
  | some p => do
    let ok ← anyTrueT p.1
    pure (if ok then some p else none)

theorem decDenT_enc (x : Bits) (hx : 0 < val x) (rest : List Bool) :
    (decDenT (encBits x ++ rest)).ret = some (x, rest) := by
  simp [decDenT, (decBitsT_enc x rest).1, anyTrueT_ret, hx]

theorem decDenT_sound {w : List Bool} {x : Bits} {rest : List Bool}
    (h : (decDenT w).ret = some (x, rest)) : w = encBits x ++ rest ∧ 0 < val x := by
  simp only [decDenT, TimeM.ret_bind] at h
  cases hr : (decBitsT w).ret with
  | none => simp [hr] at h
  | some p =>
    simp only [hr, TimeM.ret_bind, TimeM.ret_pure, anyTrueT_ret] at h
    by_cases hp : 0 < val p.1
    · simp only [hp, decide_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨(decBitsT_sound w _ _ hr).1, hp⟩
    · simp [hp] at h

theorem decDenT_consumes : Consumes decDenT := by
  intro w
  cases hr : (decBitsT w).ret with
  | none =>
    have := decBitsT_time_le w
    simp only [decDenT, TimeM.time_bind, TimeM.ret_bind, hr, TimeM.time_pure, add_zero]
    exact ⟨this, fun a rest h => by simp at h⟩
  | some p =>
    obtain ⟨hw, ht⟩ := decBitsT_sound w p.1 p.2 hr
    have ha := anyTrueT_time_le p.1
    have hl : w.length = 2 * p.1.length + 2 + p.2.length := by
      rw [hw, List.length_append, encBits_length]
    simp only [decDenT, TimeM.time_bind, TimeM.ret_bind, hr, TimeM.time_pure, add_zero, ht]
    refine ⟨by omega, fun a rest h => ?_⟩
    simp only [TimeM.ret_pure] at h
    split_ifs at h with hok
    · simp only [Option.some.injEq] at h
      subst h
      dsimp only at *
      omega

/-! ### Rationals, lists, tables, unary numbers -/

/-- Decode a binary rational with a positive denominator: the positive-part frame, then the
negative-part frame, then the denominator frame. -/
def decQT : Dec BQ :=
  seqT decBitsT fun p => seqT decBitsT fun n => seqT decDenT fun d => retD ((p, n), d)

theorem decQT_consumes : Consumes decQT :=
  seqT_consumes decBitsT_consumes fun _ => seqT_consumes decBitsT_consumes fun _ =>
    seqT_consumes decDenT_consumes fun _ => retD_consumes _

theorem decQT_enc (q : BQ) (hq : Pos q) (rest : List Bool) :
    (decQT (encQ q ++ rest)).ret = some (q, rest) := by
  have e : encQ q ++ rest = encBits q.1.1 ++ (encBits q.1.2 ++ (encBits q.2 ++ rest)) := by
    simp [encQ]
  rw [e, decQT, seqT_ret_of (decBitsT_enc _ _).1, seqT_ret_of (decBitsT_enc _ _).1,
    seqT_ret_of (decDenT_enc _ hq _)]
  simp [retD]

theorem decQT_sound {w : List Bool} {q : BQ} {rest : List Bool}
    (h : (decQT w).ret = some (q, rest)) : w = encQ q ++ rest ∧ Pos q := by
  obtain ⟨p, w1, h1, h⟩ := seqT_ret_some h
  obtain ⟨n, w2, h2, h⟩ := seqT_ret_some h
  obtain ⟨d, w3, h3, h⟩ := seqT_ret_some h
  have := retD_ret_some h
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  obtain ⟨e1, -⟩ := decBitsT_sound _ _ _ h1
  obtain ⟨e2, -⟩ := decBitsT_sound _ _ _ h2
  obtain ⟨e3, hd⟩ := decDenT_sound h3
  exact ⟨by rw [e1, e2, e3]; simp [encQ], hd⟩

/-- The code of rationals with positive denominators is prefix-free. Lists and tables of codes
are prefix-free only for a supplied length or shape (see `decQsT_sound`, `decRowsT_sound`). -/
theorem encQ_prefix_free {x y : BQ} (hx : Pos x) (hy : Pos y) {r r' : List Bool}
    (h : encQ x ++ r = encQ y ++ r') : x = y ∧ r = r' := by
  have hd := decQT_enc x hx r
  rw [h, decQT_enc y hy r'] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  exact ⟨hd.1.symm, hd.2.symm⟩

/-- Decode exactly `k` rationals; the number of entries is supplied, not read. -/
def decQsT : ℕ → Dec (List BQ)
  | 0 => retD []
  | k + 1 => seqT decQT fun q => seqT (decQsT k) fun l => retD (q :: l)

theorem decQsT_consumes : ∀ k, Consumes (decQsT k)
  | 0 => retD_consumes _
  | k + 1 => seqT_consumes decQT_consumes fun _ =>
      seqT_consumes (decQsT_consumes k) fun _ => retD_consumes _

theorem decQsT_enc : ∀ (l : List BQ), (∀ q ∈ l, Pos q) → ∀ rest : List Bool,
    (decQsT l.length (encQs l ++ rest)).ret = some (l, rest)
  | [], _, rest => by simp [decQsT, encQs, retD]
  | q :: l, hl, rest => by
    have e : encQs (q :: l) ++ rest = encQ q ++ (encQs l ++ rest) := by simp [encQs]
    rw [e, List.length_cons, decQsT, seqT_ret_of (decQT_enc q (hl q (by simp)) _),
      seqT_ret_of (decQsT_enc l (fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')) rest)]
    simp [retD]

theorem decQsT_sound : ∀ (k : ℕ) {w : List Bool} {l : List BQ} {rest : List Bool},
    (decQsT k w).ret = some (l, rest) →
      w = encQs l ++ rest ∧ l.length = k ∧ ∀ q ∈ l, Pos q
  | 0, w, l, rest, h => by
    have := retD_ret_some h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    simp [encQs]
  | k + 1, w, l, rest, h => by
    obtain ⟨q, w1, h1, h⟩ := seqT_ret_some h
    obtain ⟨l', w2, h2, h⟩ := seqT_ret_some h
    have := retD_ret_some h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨e1, hq⟩ := decQT_sound h1
    obtain ⟨e2, hl, hp⟩ := decQsT_sound k h2
    refine ⟨by rw [e1, e2]; simp [encQs], by simp [hl], ?_⟩
    intro q' hq'
    rcases List.mem_cons.mp hq' with rfl | hq'
    · exact hq
    · exact hp q' hq'

/-- Decode exactly `k` rows of exactly `c` rationals each; the shape is supplied, not read. -/
def decRowsT : ℕ → ℕ → Dec (List (List BQ))
  | 0, _ => retD []
  | k + 1, c => seqT (decQsT c) fun r => seqT (decRowsT k c) fun t => retD (r :: t)

theorem decRowsT_consumes : ∀ k c, Consumes (decRowsT k c)
  | 0, _ => retD_consumes _
  | k + 1, c => seqT_consumes (decQsT_consumes c) fun _ =>
      seqT_consumes (decRowsT_consumes k c) fun _ => retD_consumes _

theorem decRowsT_enc (c : ℕ) : ∀ (t : List (List BQ)), (∀ r ∈ t, r.length = c) →
    (∀ r ∈ t, ∀ q ∈ r, Pos q) → ∀ rest : List Bool,
    (decRowsT t.length c (encRows t ++ rest)).ret = some (t, rest)
  | [], _, _, rest => by simp [decRowsT, encRows, retD]
  | r :: t, hc, hp, rest => by
    have e : encRows (r :: t) ++ rest = encQs r ++ (encRows t ++ rest) := by simp [encRows]
    have hr := decQsT_enc r (hp r (by simp)) (encRows t ++ rest)
    rw [hc r (by simp)] at hr
    rw [e, List.length_cons, decRowsT, seqT_ret_of hr,
      seqT_ret_of (decRowsT_enc c t (fun r' h' => hc r' (List.mem_cons_of_mem _ h'))
        (fun r' h' => hp r' (List.mem_cons_of_mem _ h')) rest)]
    simp [retD]

theorem decRowsT_sound (c : ℕ) : ∀ (k : ℕ) {w : List Bool} {t : List (List BQ)}
    {rest : List Bool}, (decRowsT k c w).ret = some (t, rest) →
      w = encRows t ++ rest ∧ t.length = k ∧ (∀ r ∈ t, r.length = c) ∧
        ∀ r ∈ t, ∀ q ∈ r, Pos q
  | 0, w, t, rest, h => by
    have := retD_ret_some h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    simp [encRows]
  | k + 1, w, t, rest, h => by
    obtain ⟨r, w1, h1, h⟩ := seqT_ret_some h
    obtain ⟨t', w2, h2, h⟩ := seqT_ret_some h
    have := retD_ret_some h
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨e1, hl1, hp1⟩ := decQsT_sound c h1
    obtain ⟨e2, hl2, hc2, hp2⟩ := decRowsT_sound c k h2
    refine ⟨by rw [e1, e2]; simp [encRows], by simp [hl2], ?_, ?_⟩
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hl1
      · exact hc2 r' hr'
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact hp1
      · exact hp2 r' hr'

/-- Decode a unary number. Each symbol read charges one tick: `1` increments, `0` ends the
code. On empty input the decoder charges one tick and fails. -/
def decUnaryT : Dec ℕ
  | true :: rest => do
    TimeM.tick 1
    let r ← decUnaryT rest
    pure (r.map fun p => (p.1 + 1, p.2))
  | false :: rest => do
    TimeM.tick 1
    pure (some (0, rest))
  | [] => do
    TimeM.tick 1
    pure none

theorem decUnaryT_enc : ∀ (k : ℕ) (rest : List Bool),
    (decUnaryT (encUnary k ++ rest)).ret = some (k, rest)
  | 0, rest => by simp [encUnary, decUnaryT]
  | k + 1, rest => by
    have h := decUnaryT_enc k rest
    simp only [encUnary, List.replicate_succ, List.cons_append, List.append_assoc,
      List.nil_append] at h ⊢
    simp [decUnaryT, h]

theorem decUnaryT_sound : ∀ (w : List Bool) (k : ℕ) (rest : List Bool),
    (decUnaryT w).ret = some (k, rest) →
      w = encUnary k ++ rest ∧ (decUnaryT w).time = k + 1
  | true :: w', k, rest, h => by
    simp only [decUnaryT, TimeM.ret_bind, TimeM.ret_pure] at h
    cases hr : (decUnaryT w').ret with
    | none => simp [hr] at h
    | some p =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hw, ht⟩ := decUnaryT_sound w' p.1 p.2 hr
      refine ⟨by rw [hw]; simp [encUnary, List.replicate_succ], ?_⟩
      simp only [decUnaryT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ht]
      omega
  | false :: w', k, rest, h => by
    simp only [decUnaryT, TimeM.ret_bind, TimeM.ret_pure, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [decUnaryT, encUnary]
  | [], _, _, h => by simp [decUnaryT] at h

theorem decUnaryT_time_le : ∀ w : List Bool, (decUnaryT w).time ≤ w.length + 1
  | true :: w' => by
    have := decUnaryT_time_le w'
    simp only [decUnaryT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    omega
  | false :: _ => by simp [decUnaryT]
  | [] => by simp [decUnaryT]

theorem decUnaryT_consumes : Consumes decUnaryT := by
  intro w
  refine ⟨decUnaryT_time_le w, fun k rest h => ?_⟩
  obtain ⟨hw, ht⟩ := decUnaryT_sound w k rest h
  rw [ht, hw, List.length_append, encUnary_length]

/-! ### Sizes -/

/-- Size of a list of binary rationals: the sum of `bitsQ`. This is a structural size, not the
length of the code; `encQs_length` relates the two. -/
def listBits (l : List BQ) : ℕ := (l.map bitsQ).sum

@[simp] theorem listBits_nil : listBits [] = 0 := rfl
@[simp] theorem listBits_cons (q : BQ) (l : List BQ) :
    listBits (q :: l) = bitsQ q + listBits l := by
  simp [listBits]

/-- Size of a table: the sizes of its rows plus one per row, so an empty row counts `1`. This is a
structural size, not the length of the code; `tableBits_le_encRows` and `encRows_le` relate the
two. -/
def tableBits (t : List (List BQ)) : ℕ := (t.map fun r => listBits r + 1).sum

@[simp] theorem tableBits_nil : tableBits [] = 0 := rfl
@[simp] theorem tableBits_cons (r : List BQ) (t : List (List BQ)) :
    tableBits (r :: t) = listBits r + 1 + tableBits t := by
  simp [tableBits]

theorem length_le_listBits : ∀ l : List BQ, l.length ≤ listBits l
  | [] => by simp
  | q :: l => by have := length_le_listBits l; simp [bitsQ]; omega

theorem encQs_length : ∀ l : List BQ, (encQs l).length = 2 * listBits l + 4 * l.length
  | [] => by simp [encQs]
  | q :: l => by simp [encQs, encQ_length, encQs_length l]; ring

theorem listBits_le_encQs (l : List BQ) : listBits l ≤ (encQs l).length := by
  rw [encQs_length]; omega

theorem encQs_le (l : List BQ) : (encQs l).length ≤ 6 * listBits l := by
  rw [encQs_length]; have := length_le_listBits l; omega

theorem tableBits_le_encRows : ∀ t : List (List BQ), (∀ r ∈ t, 1 ≤ r.length) →
    tableBits t ≤ (encRows t).length
  | [], _ => by simp [encRows]
  | r :: t, h => by
    have := tableBits_le_encRows t fun r' h' => h r' (List.mem_cons_of_mem _ h')
    have := h r (by simp)
    simp only [encRows, List.length_append, tableBits_cons, encQs_length]
    omega

theorem encRows_le : ∀ t : List (List BQ), (encRows t).length ≤ 6 * tableBits t
  | [] => by simp [encRows]
  | r :: t => by
    have := encRows_le t
    have := encQs_le r
    simp only [encRows, List.length_append, tableBits_cons]
    omega

end CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.Encoding
