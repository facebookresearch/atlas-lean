/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClosestString.Rulers
public import CSLibExt.Computability.Complexity.PolynomialEncoding.NatSucc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The machine for the strings with ones at one pair

A step machine that emits, for each pair index of the instance, the string with ones at the pair
and, at odd pair indices, the string with a one at the first bit of the pair, while counting the
pairs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- The state of the machine.

Source: derived here. -/
structure St2 where
  /-- The bits of the counter not consumed yet: one per pair of the instance. -/
  todo : List Bool
  /-- The zeros before the current pair. -/
  pre : List Bool
  /-- The zeros after the current pair. -/
  suf : List Bool
  /-- Whether the number of pairs emitted so far is odd. -/
  odd : Bool
  /-- The number of pairs emitted so far. -/
  cnt : ℕ
  /-- The strings with ones at one pair emitted so far. -/
  outE : List (List Bool)
  /-- The strings with a one at the first bit of an odd pair emitted so far. -/
  outU : List (List Bool)
  /-- The input bit string, carried along. -/
  w : List Bool
  /-- Four zeros for each input bit, carried along. -/
  z4 : List Bool
  /-- Four ones for each input bit, carried along. -/
  o4 : List Bool

/-- The state as nested pairs.

Source: derived here. -/
abbrev St2.T :=
  List Bool × List Bool × List Bool × Bool × ℕ × List (List Bool) × List (List Bool) ×
    List Bool × List Bool × List Bool

/-- The state as nested pairs.

Source: derived here. -/
def St2.toT (s : St2) : St2.T :=
  (s.todo, s.pre, s.suf, s.odd, s.cnt, s.outE, s.outU, s.w, s.z4,
    s.o4)

/-- The state from nested pairs.

Source: derived here. -/
def St2.ofT (t : St2.T) : St2 :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2⟩

theorem St2.ofT_toT (s : St2) : St2.ofT s.toT = s := rfl

theorem St2.toT_ofT (t : St2.T) : (St2.ofT t).toT = t := rfl

instance : BitstringEncoding St2 :=
  ⟨{ encode := fun s => bitEncode s.toT
     decode := fun l => (bitDecode (α := St2.T) l).map St2.ofT
     decode_encode := fun s => by simp [St2.ofT_toT] }⟩

theorem St2.bitEncode_eq (s : St2) : bitEncode s = bitEncode s.toT := rfl

theorem St2.rep_toT : Rep St2.toT :=
  ⟨_root_.id, isPolyTime_id, fun s => by simp [St2.bitEncode_eq]⟩

theorem St2.rep_ofT : Rep St2.ofT :=
  ⟨_root_.id, isPolyTime_id, fun t => by simp [St2.bitEncode_eq, St2.toT_ofT]⟩

theorem St2.rep_tail1 : Rep (fun t : St2.T => t.2) := Rep.snd

theorem St2.rep_tail2 : Rep (fun t : St2.T => t.2.2) :=
  Rep.comp (f := fun t : St2.T => t.2) (g := Prod.snd) St2.rep_tail1 Rep.snd

theorem St2.rep_tail3 : Rep (fun t : St2.T => t.2.2.2) :=
  Rep.comp (f := fun t : St2.T => t.2.2) (g := Prod.snd) St2.rep_tail2 Rep.snd

theorem St2.rep_tail4 : Rep (fun t : St2.T => t.2.2.2.2) :=
  Rep.comp (f := fun t : St2.T => t.2.2.2) (g := Prod.snd) St2.rep_tail3 Rep.snd

theorem St2.rep_tail5 : Rep (fun t : St2.T => t.2.2.2.2.2) :=
  Rep.comp (f := fun t : St2.T => t.2.2.2.2) (g := Prod.snd) St2.rep_tail4 Rep.snd

theorem St2.rep_tail6 : Rep (fun t : St2.T => t.2.2.2.2.2.2) :=
  Rep.comp (f := fun t : St2.T => t.2.2.2.2.2) (g := Prod.snd) St2.rep_tail5 Rep.snd

theorem St2.rep_tail7 : Rep (fun t : St2.T => t.2.2.2.2.2.2.2) :=
  Rep.comp (f := fun t : St2.T => t.2.2.2.2.2.2) (g := Prod.snd) St2.rep_tail6 Rep.snd

theorem St2.rep_tail8 : Rep (fun t : St2.T => t.2.2.2.2.2.2.2.2) :=
  Rep.comp (f := fun t : St2.T => t.2.2.2.2.2.2.2) (g := Prod.snd) St2.rep_tail7 Rep.snd

theorem St2.rep_tail9 : Rep (fun t : St2.T => t.2.2.2.2.2.2.2.2.2) :=
  Rep.comp (f := fun t : St2.T => t.2.2.2.2.2.2.2.2) (g := Prod.snd) St2.rep_tail8 Rep.snd

theorem St2.rep_todo : Rep (fun s : St2 => s.todo) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.1) St2.rep_toT Rep.fst

theorem St2.rep_pre : Rep (fun s : St2 => s.pre) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.1) St2.rep_toT
    (Rep.comp (f := fun t : St2.T => t.2) (g := Prod.fst) St2.rep_tail1 Rep.fst)

theorem St2.rep_suf : Rep (fun s : St2 => s.suf) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.2.1) St2.rep_toT
    (Rep.comp (f := fun t : St2.T => t.2.2) (g := Prod.fst) St2.rep_tail2 Rep.fst)

theorem St2.rep_odd : Rep (fun s : St2 => s.odd) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.2.2.1) St2.rep_toT
    (Rep.comp (f := fun t : St2.T => t.2.2.2) (g := Prod.fst) St2.rep_tail3 Rep.fst)

theorem St2.rep_cnt : Rep (fun s : St2 => s.cnt) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.2.2.2.1) St2.rep_toT
    (Rep.comp (f := fun t : St2.T => t.2.2.2.2) (g := Prod.fst) St2.rep_tail4 Rep.fst)

theorem St2.rep_outE : Rep (fun s : St2 => s.outE) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.2.2.2.2.1) St2.rep_toT
    (Rep.comp (f := fun t : St2.T => t.2.2.2.2.2) (g := Prod.fst) St2.rep_tail5 Rep.fst)

theorem St2.rep_outU : Rep (fun s : St2 => s.outU) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.2.2.2.2.2.1) St2.rep_toT
    (Rep.comp (f := fun t : St2.T => t.2.2.2.2.2.2) (g := Prod.fst) St2.rep_tail6 Rep.fst)

theorem St2.rep_w : Rep (fun s : St2 => s.w) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.2.2.2.2.2.2.1) St2.rep_toT
    (Rep.comp (f := fun t : St2.T => t.2.2.2.2.2.2.2) (g := Prod.fst) St2.rep_tail7 Rep.fst)

theorem St2.rep_z4 : Rep (fun s : St2 => s.z4) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.2.2.2.2.2.2.2.1) St2.rep_toT
    (Rep.comp (f := fun t : St2.T => t.2.2.2.2.2.2.2.2) (g := Prod.fst) St2.rep_tail8 Rep.fst)

theorem St2.rep_o4 : Rep (fun s : St2 => s.o4) :=
  Rep.comp (f := St2.toT) (g := fun t : St2.T => t.2.2.2.2.2.2.2.2.2) St2.rep_toT St2.rep_tail9

theorem St2.rep_mk {α : Type} [BitstringEncoding α]
    {g1 : α → List Bool} {g2 : α → List Bool}
    {g3 : α → List Bool} {g4 : α → Bool} {g5 : α → ℕ} {g6 : α → List (List Bool)}
    {g7 : α → List (List Bool)} {g8 : α → List Bool} {g9 : α → List Bool} {g10 : α → List Bool}
    (h1 : Rep g1) (h2 : Rep g2) (h3 : Rep g3) (h4 : Rep g4) (h5 : Rep g5) (h6 : Rep g6)
    (h7 : Rep g7) (h8 : Rep g8) (h9 : Rep g9) (h10 : Rep g10) :
    Rep (fun a : α =>
      St2.ofT (g1 a, g2 a, g3 a, g4 a, g5 a, g6 a, g7 a, g8 a, g9 a, g10 a)) :=
  Rep.comp (f := fun a : α =>
      (g1 a, g2 a, g3 a, g4 a, g5 a, g6 a, g7 a, g8 a, g9 a, g10 a)) (g := St2.ofT)
    (Rep.pair h1
      (Rep.pair h2
        (Rep.pair h3
          (Rep.pair h4
            (Rep.pair h5
              (Rep.pair h6
                (Rep.pair h7
                  (Rep.pair h8
                    (Rep.pair h9
                      h10))))))))) St2.rep_ofT

theorem St2.length_enc (s : St2) :
    (bitEncode s).length =
      2 * (bitEncode s.todo).length + 1 +
      2 * (bitEncode s.pre).length + 1 + 2 * (bitEncode s.suf).length + 1 +
      2 * (bitEncode s.odd).length + 1 + 2 * (bitEncode s.cnt).length + 1 +
      2 * (bitEncode s.outE).length + 1 + 2 * (bitEncode s.outU).length + 1 +
      2 * (bitEncode s.w).length + 1 + 2 * (bitEncode s.z4).length + 1 +
      (bitEncode s.o4).length := by
  simp [St2.bitEncode_eq, St2.toT, bitEncode_pair]
  omega

theorem Rep.bnot : Rep (fun b : Bool => !b) := Rep.ofBounded _ 1 (by intro b; cases b <;> decide)

/-- One step: the row with the ones at the current pair, and, at odd pairs, the row with a one at
the first bit of the current pair; then move the pair marker on.

Source: derived here. -/
def tick2 (s : St2) : St2 :=
  match s.todo with
  | [] => s
  | _ :: t =>
    ⟨t, s.pre ++ [false, false], s.suf.tail.tail, !s.odd, s.cnt + 1,
      s.outE ++ [s.pre ++ [true, true] ++ s.suf],
      if s.odd then s.outU ++ [s.pre ++ [true, false] ++ s.suf] else s.outU, s.w, s.z4, s.o4⟩

theorem rep_tick2 : Rep tick2 := by
  have hrow : ∀ c : List Bool,
      Rep (fun a : Bool × List Bool × St2 => a.2.2.pre ++ c ++ a.2.2.suf) :=
    fun c => Rep.comp (f := fun a : Bool × List Bool × St2 => (a.2.2.pre ++ c, a.2.2.suf))
      (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (Rep.pair (Rep.comp (f := fun a : Bool × List Bool × St2 => a.2.2.pre)
        (g := fun l : List Bool => l ++ c) (Rep.ctx St2.rep_pre) (Rep.append_const c))
        (Rep.ctx St2.rep_suf)) Rep.append
  have hsnoc : ∀ (c : List Bool) (o : St2 → List (List Bool)), Rep o →
      Rep (fun a : Bool × List Bool × St2 => o a.2.2 ++ [a.2.2.pre ++ c ++ a.2.2.suf]) := by
    intro c o ho
    exact Rep.comp (f := fun a : Bool × List Bool × St2 => (a.2.2.pre ++ c ++ a.2.2.suf, o a.2.2))
      (g := fun p : List Bool × List (List Bool) => p.2 ++ [p.1])
      (Rep.pair (hrow c) (Rep.ctx ho)) Rep.snoc
  have hg : Rep (fun a : Bool × List Bool × St2 =>
      (St2.ofT (a.2.1, a.2.2.pre ++ [false, false], a.2.2.suf.tail.tail, !a.2.2.odd,
        a.2.2.cnt + 1, a.2.2.outE ++ [a.2.2.pre ++ [true, true] ++ a.2.2.suf],
        if a.2.2.odd then a.2.2.outU ++ [a.2.2.pre ++ [true, false] ++ a.2.2.suf]
          else a.2.2.outU, a.2.2.w, a.2.2.z4, a.2.2.o4) : St2)) :=
    St2.rep_mk (g1 := fun a : Bool × List Bool × St2 => a.2.1)
      (g2 := fun a : Bool × List Bool × St2 => a.2.2.pre ++ [false, false])
      (g3 := fun a : Bool × List Bool × St2 => a.2.2.suf.tail.tail)
      (g4 := fun a : Bool × List Bool × St2 => !a.2.2.odd)
      (g5 := fun a : Bool × List Bool × St2 => a.2.2.cnt + 1)
      (g6 := fun a : Bool × List Bool × St2 =>
        a.2.2.outE ++ [a.2.2.pre ++ [true, true] ++ a.2.2.suf])
      (g7 := fun a : Bool × List Bool × St2 =>
        if a.2.2.odd then a.2.2.outU ++ [a.2.2.pre ++ [true, false] ++ a.2.2.suf] else a.2.2.outU)
      (g8 := fun a : Bool × List Bool × St2 => a.2.2.w)
      (g9 := fun a : Bool × List Bool × St2 => a.2.2.z4)
      (g10 := fun a : Bool × List Bool × St2 => a.2.2.o4)
      Rep.second
      (Rep.comp (f := fun a : Bool × List Bool × St2 => a.2.2.pre)
        (g := fun l : List Bool => l ++ [false, false]) (Rep.ctx St2.rep_pre)
        (Rep.append_const _))
      (Rep.comp (f := fun a : Bool × List Bool × St2 => a.2.2.suf)
        (g := fun l : List Bool => l.tail.tail) (Rep.ctx St2.rep_suf)
        (Rep.comp (f := fun l : List Bool => l.tail) (g := fun l : List Bool => l.tail)
          Rep.tail Rep.tail))
      (Rep.comp (f := fun a : Bool × List Bool × St2 => a.2.2.odd) (g := fun b : Bool => !b)
        (Rep.ctx St2.rep_odd) Rep.bnot)
      (Rep.comp (f := fun a : Bool × List Bool × St2 => a.2.2.cnt) (g := fun n : ℕ => n + 1)
        (Rep.ctx St2.rep_cnt) Rep.succ)
      (hsnoc [true, true] (fun s => s.outE) St2.rep_outE)
      (Rep.cond (Rep.ctx St2.rep_odd) (hsnoc [true, false] (fun s => s.outU) St2.rep_outU)
        (Rep.ctx St2.rep_outU))
      (Rep.ctx St2.rep_w) (Rep.ctx St2.rep_z4) (Rep.ctx St2.rep_o4)
  have h := Rep.listCase' (δ := St2) (l := fun s => s.todo) (g0 := fun s => s)
    (g1 := fun a : Bool × List Bool × St2 =>
      (St2.ofT (a.2.1, a.2.2.pre ++ [false, false], a.2.2.suf.tail.tail, !a.2.2.odd,
        a.2.2.cnt + 1, a.2.2.outE ++ [a.2.2.pre ++ [true, true] ++ a.2.2.suf],
        if a.2.2.odd then a.2.2.outU ++ [a.2.2.pre ++ [true, false] ++ a.2.2.suf]
          else a.2.2.outU, a.2.2.w, a.2.2.z4, a.2.2.o4) : St2)) St2.rep_todo Rep.id hg
  convert h using 1
  funext s
  rcases s with ⟨_ | ⟨a, t⟩, pre, suf, odd, cnt, oE, oU, w, z, o⟩ <;> rfl

/-- The start of the machine, from the finished ruler machine.

Source: derived here. -/
def init2 (s : St1) : St2 :=
  ⟨s.w ++ s.w ++ [false, false], [], s.z4 ++ [false, false], false, 0, [], [], s.w, s.z4, s.o4⟩

theorem rep_init2 : Rep init2 := by
  have hww : Rep (fun s : St1 => s.w ++ s.w) :=
    Rep.comp (f := fun s : St1 => (s.w, s.w)) (g := fun p : List Bool × List Bool => p.1 ++ p.2)
      (Rep.pair St1.rep_w St1.rep_w) Rep.append
  exact St2.rep_mk (g1 := fun s : St1 => s.w ++ s.w ++ [false, false])
    (g2 := fun _ : St1 => ([] : List Bool))
    (g3 := fun s : St1 => s.z4 ++ [false, false]) (g4 := fun _ : St1 => false)
    (g5 := fun _ : St1 => (0 : ℕ)) (g6 := fun _ : St1 => ([] : List (List Bool)))
    (g7 := fun _ : St1 => ([] : List (List Bool))) (g8 := fun s : St1 => s.w)
    (g9 := fun s : St1 => s.z4) (g10 := fun s : St1 => s.o4)
    (Rep.comp (f := fun s : St1 => s.w ++ s.w) (g := fun l : List Bool => l ++ [false, false])
      hww (Rep.append_const _))
    (Rep.const [])
    (Rep.comp (f := fun s : St1 => s.z4) (g := fun l : List Bool => l ++ [false, false])
      St1.rep_z4 (Rep.append_const _))
    (Rep.const false) (Rep.const 0) (Rep.const []) (Rep.const []) St1.rep_w St1.rep_z4 St1.rep_o4

/-- The string with ones at pair `τ` of the machine's rows.

Source: derived here. -/
def rowE (L τ : ℕ) : List Bool := List.replicate (2 * τ) false ++ [true, true] ++
  List.replicate (L - 2 * τ) false

/-- The string with a one at the first bit of pair `τ`.

Source: derived here. -/
def rowU (L τ : ℕ) : List Bool := List.replicate (2 * τ) false ++ [true, false] ++
  List.replicate (L - 2 * τ) false

theorem tick2_nil (pre suf odd cnt oE oU w z o) :
    tick2 ⟨[], pre, suf, odd, cnt, oE, oU, w, z, o⟩ = ⟨[], pre, suf, odd, cnt, oE, oU, w, z, o⟩ :=
  rfl

theorem tick2_cons (a : Bool) (t pre suf odd cnt oE oU w z o) :
    tick2 ⟨a :: t, pre, suf, odd, cnt, oE, oU, w, z, o⟩ =
      ⟨t, pre ++ [false, false], suf.tail.tail, !odd, cnt + 1, oE ++ [pre ++ [true, true] ++ suf],
        if odd then oU ++ [pre ++ [true, false] ++ suf] else oU, w, z, o⟩ := rfl

theorem tail_tail_replicate (n : ℕ) :
    (List.replicate n false).tail.tail = List.replicate (n - 2) false := by
  rcases n with _ | _ | n <;> simp

/-- The state after `k` steps from the start.

Source: derived here. -/
theorem run2 (B : ℕ) (w : List Bool) (hw : w.length = B) (k : ℕ) (hk : k ≤ 2 * B + 2) :
    tick2^[k] (init2 ⟨[], w, List.replicate (4 * B) false, List.replicate (4 * B) true⟩) =
      ⟨(w ++ w ++ [false, false]).drop k, List.replicate (2 * k) false,
        List.replicate (4 * B + 2 - 2 * k) false, decide (k % 2 = 1), k,
        (List.range k).map (rowE (4 * B + 2)),
        ((List.range k).filter (fun τ => τ % 2 = 1)).map (rowU (4 * B + 2)), w,
        List.replicate (4 * B) false, List.replicate (4 * B) true⟩ := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, init2, List.drop_zero, Nat.mul_zero,
      List.replicate_zero, Nat.sub_zero, Nat.zero_mod, List.range_zero, List.map_nil,
      List.filter_nil]
    have : List.replicate (4 * B) false ++ [false, false] = List.replicate (4 * B + 2) false := by
      rw [List.replicate_add]; rfl
    simp [this]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hl : (w ++ w ++ [false, false]).length = 2 * B + 2 := by simp [hw]; omega
    obtain ⟨a, hda⟩ : ∃ a, (w ++ w ++ [false, false]).drop k =
        a :: (w ++ w ++ [false, false]).drop (k + 1) :=
      ⟨_, List.drop_eq_getElem_cons (by omega)⟩
    rw [hda, tick2_cons]
    simp only [St2.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, List.replicate_add]
      simp
    · rw [tail_tail_replicate]
      congr 1
    · by_cases h : k % 2 = 1
      · have : (k + 1) % 2 ≠ 1 := by omega
        simp [h, this]
      · have : (k + 1) % 2 = 1 := by omega
        simp [h, this]
    · rw [List.range_succ, List.map_append]
      simp only [rowE, List.map_cons, List.map_nil]
    · rw [List.range_succ, List.filter_append]
      by_cases h : k % 2 = 1
      · have hd : decide (k % 2 = 1) = true := by simp [h]
        rw [hd]
        simp [h, rowU]
      · have hd : decide (k % 2 = 1) = false := by simp [h]
        rw [hd]
        simp [h]

theorem length_row (pre suf c : List Bool) :
    (bitEncode (pre ++ c ++ suf)).length = 3 * pre.length + 3 * c.length + 3 * suf.length := by
  simp [length_bitEncode_listBool]; ring

theorem tick2_orbit : ∃ q : Polynomial ℕ, ∀ b i, i ≤ (bitEncode b).length + 1 →
    (bitEncode (tick2^[i] b)).length ≤ q.eval (bitEncode b).length := by
  refine orbit_bound tick2
    (fun s => (2 * (bitEncode s.todo).length + 1) + (2 * (bitEncode s.pre).length + 1) +
      (2 * (bitEncode s.suf).length + 1) + (2 * (bitEncode s.odd).length + 1) +
      (2 * (bitEncode s.cnt).length + 1) + (2 * (bitEncode s.w).length + 1) +
      (2 * (bitEncode s.z4).length + 1) + (bitEncode s.o4).length)
    (fun s => (2 * (bitEncode s.outE).length + 1) + (2 * (bitEncode s.outU).length + 1))
    4 14 52 0 ?_ ?_ ?_ ?_ ?_
  · intro s
    rcases s with ⟨_ | ⟨a, t⟩, pre, suf, odd, cnt, oE, oU, w, z, o⟩
    · simp [tick2]
    · simp only [tick2_cons, length_bitEncode_listBool, List.length_append, List.length_tail,
        List.length_cons, List.length_nil, bitEncode_bool]
      have := size_succ_le cnt
      simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      omega
  · intro s
    rcases s with ⟨_ | ⟨a, t⟩, pre, suf, odd, cnt, oE, oU, w, z, o⟩
    · simp only [tick2, bitEncode_nil, length_bitEncode_listBool, List.length_nil]
      omega
    · simp only [tick2_cons]
      split_ifs <;>
      simp only [length_bitEncode_append, Rep.bitEncode_singleton, length_delimit, 
        length_bitEncode_listBool, List.length_cons,
        List.length_nil, bitEncode_bool] <;> omega
  · intro s
    rw [St2.length_enc]
    omega
  · intro s
    rw [St2.length_enc]
    omega
  · intro s
    rw [St2.length_enc]
    omega

theorem length_init2_ge (s : St1) : 3 * (s.w.length + s.w.length + 2) ≤
    (bitEncode (init2 s)).length := by
  rw [St2.length_enc]
  simp only [init2, length_bitEncode_listBool, List.length_append, List.length_cons,
    List.length_nil]
  omega


theorem final2_eq (B : ℕ) (w : List Bool) (hw : w.length = B) (n : ℕ) (hn : 2 * B + 2 ≤ n) :
    tick2^[n] (init2 ⟨[], w, List.replicate (4 * B) false, List.replicate (4 * B) true⟩) =
      ⟨[], List.replicate (2 * (2 * B + 2)) false, [], false, 2 * B + 2,
        (List.range (2 * B + 2)).map (rowE (4 * B + 2)),
        ((List.range (2 * B + 2)).filter (fun τ => τ % 2 = 1)).map (rowU (4 * B + 2)), w,
        List.replicate (4 * B) false, List.replicate (4 * B) true⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply, run2 B w hw _ le_rfl]
  have hd : (w ++ w ++ [false, false]).drop (2 * B + 2) = [] := by
    apply List.drop_eq_nil_of_le
    simp [hw]; omega
  rw [hd]
  have h0 : 4 * B + 2 - 2 * (2 * B + 2) = 0 := by omega
  have h1 : decide ((2 * B + 2) % 2 = 1) = false := by simp []
  rw [h0, h1]
  exact Function.iterate_fixed rfl k

/-- The strings with ones at one pair, and the counter, computed in polynomial time.

Source: derived here. -/
theorem isPolyTime_stage2 : IsPolyTime (fun w : List Bool =>
    (⟨[], List.replicate (2 * (2 * w.length + 2)) false, [], false, 2 * w.length + 2,
      (List.range (2 * w.length + 2)).map (rowE (4 * w.length + 2)),
      ((List.range (2 * w.length + 2)).filter (fun τ => τ % 2 = 1)).map
        (rowU (4 * w.length + 2)), w, List.replicate (4 * w.length) false,
      List.replicate (4 * w.length) true⟩ : St2)) := by
  obtain ⟨q, hq⟩ := tick2_orbit
  have h := isPolyTime_fueled (init := init2) rep_init2.isPolyTime rep_tick2.isPolyTime q hq
    (out := fun s : St2 => s) Rep.id.isPolyTime
  have h2 := isPolyTime_rulers.comp h
  convert h2 using 1
  funext w
  simp only [Function.comp]
  have hlen := length_init2_ge ⟨[], w, List.replicate (4 * w.length) false,
    List.replicate (4 * w.length) true⟩
  dsimp only at hlen
  rw [final2_eq w.length w rfl _ (by omega)]

end MetaMathlibExt.Complexity.NPComplete.ClosestString
