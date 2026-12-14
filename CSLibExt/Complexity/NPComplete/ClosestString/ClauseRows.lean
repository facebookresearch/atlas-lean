/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClosestString.StaticRows
public import CSLibExt.Computability.Complexity.DenseSAT
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The machine for the strings of the clauses

A step machine that reads the dense encoding of a formula two bits at a time and builds, for every
clause, the string whose pairs are the pairs of its slots, padded to the number of slots.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- The state of the machine.

Source: derived here. -/
structure St3 where
  /-- The bits of the dense formula not read yet. -/
  bits : List Bool
  /-- The padding that the slots of the current clause have used. -/
  pad1 : List Bool
  /-- The padding that the current clause has not used. -/
  pad2 : List Bool
  /-- The bits of the slots of the current clause. -/
  cur : List Bool
  /-- The strings of the clauses finished so far. -/
  outC : List (List Bool)
  /-- The strings with ones at one pair, carried along. -/
  outE : List (List Bool)
  /-- The strings with a one at the first bit of an odd pair, carried along. -/
  outU : List (List Bool)
  /-- The number of pairs, carried along. -/
  cnt : ℕ
  /-- Four zeros for each bit of the formula, carried along. -/
  z4 : List Bool
  /-- Four ones for each bit of the formula, carried along. -/
  o4 : List Bool

/-- The state as nested pairs.

Source: derived here. -/
abbrev St3.T :=
  List Bool × List Bool × List Bool × List Bool × List (List Bool) ×
    List (List Bool) × List (List Bool) × ℕ × List Bool × List Bool

/-- The state as nested pairs.

Source: derived here. -/
def St3.toT (s : St3) : St3.T :=
  (s.bits, s.pad1, s.pad2, s.cur, s.outC, s.outE, s.outU, s.cnt,
    s.z4, s.o4)

/-- The state from nested pairs.

Source: derived here. -/
def St3.ofT (t : St3.T) : St3 :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2⟩

theorem St3.ofT_toT (s : St3) : St3.ofT s.toT = s := rfl

theorem St3.toT_ofT (t : St3.T) : (St3.ofT t).toT = t := rfl

instance : BitstringEncoding St3 :=
  ⟨{ encode := fun s => bitEncode s.toT
     decode := fun l => (bitDecode (α := St3.T) l).map St3.ofT
     decode_encode := fun s => by simp [St3.ofT_toT] }⟩

theorem St3.bitEncode_eq (s : St3) : bitEncode s = bitEncode s.toT := rfl

theorem St3.rep_toT : Rep St3.toT :=
  ⟨_root_.id, isPolyTime_id, fun s => by simp [St3.bitEncode_eq]⟩

theorem St3.rep_ofT : Rep St3.ofT :=
  ⟨_root_.id, isPolyTime_id, fun t => by simp [St3.bitEncode_eq, St3.toT_ofT]⟩

theorem St3.rep_tail1 : Rep (fun t : St3.T => t.2) := Rep.snd

theorem St3.rep_tail2 : Rep (fun t : St3.T => t.2.2) :=
  Rep.comp (f := fun t : St3.T => t.2) (g := Prod.snd) St3.rep_tail1 Rep.snd

theorem St3.rep_tail3 : Rep (fun t : St3.T => t.2.2.2) :=
  Rep.comp (f := fun t : St3.T => t.2.2) (g := Prod.snd) St3.rep_tail2 Rep.snd

theorem St3.rep_tail4 : Rep (fun t : St3.T => t.2.2.2.2) :=
  Rep.comp (f := fun t : St3.T => t.2.2.2) (g := Prod.snd) St3.rep_tail3 Rep.snd

theorem St3.rep_tail5 : Rep (fun t : St3.T => t.2.2.2.2.2) :=
  Rep.comp (f := fun t : St3.T => t.2.2.2.2) (g := Prod.snd) St3.rep_tail4 Rep.snd

theorem St3.rep_tail6 : Rep (fun t : St3.T => t.2.2.2.2.2.2) :=
  Rep.comp (f := fun t : St3.T => t.2.2.2.2.2) (g := Prod.snd) St3.rep_tail5 Rep.snd

theorem St3.rep_tail7 : Rep (fun t : St3.T => t.2.2.2.2.2.2.2) :=
  Rep.comp (f := fun t : St3.T => t.2.2.2.2.2.2) (g := Prod.snd) St3.rep_tail6 Rep.snd

theorem St3.rep_tail8 : Rep (fun t : St3.T => t.2.2.2.2.2.2.2.2) :=
  Rep.comp (f := fun t : St3.T => t.2.2.2.2.2.2.2) (g := Prod.snd) St3.rep_tail7 Rep.snd

theorem St3.rep_tail9 : Rep (fun t : St3.T => t.2.2.2.2.2.2.2.2.2) :=
  Rep.comp (f := fun t : St3.T => t.2.2.2.2.2.2.2.2) (g := Prod.snd) St3.rep_tail8 Rep.snd

theorem St3.rep_bits : Rep (fun s : St3 => s.bits) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.1) St3.rep_toT Rep.fst

theorem St3.rep_pad1 : Rep (fun s : St3 => s.pad1) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.1) St3.rep_toT
    (Rep.comp (f := fun t : St3.T => t.2) (g := Prod.fst) St3.rep_tail1 Rep.fst)

theorem St3.rep_pad2 : Rep (fun s : St3 => s.pad2) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.2.1) St3.rep_toT
    (Rep.comp (f := fun t : St3.T => t.2.2) (g := Prod.fst) St3.rep_tail2 Rep.fst)

theorem St3.rep_cur : Rep (fun s : St3 => s.cur) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.2.2.1) St3.rep_toT
    (Rep.comp (f := fun t : St3.T => t.2.2.2) (g := Prod.fst) St3.rep_tail3 Rep.fst)

theorem St3.rep_outC : Rep (fun s : St3 => s.outC) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.2.2.2.1) St3.rep_toT
    (Rep.comp (f := fun t : St3.T => t.2.2.2.2) (g := Prod.fst) St3.rep_tail4 Rep.fst)

theorem St3.rep_outE : Rep (fun s : St3 => s.outE) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.2.2.2.2.1) St3.rep_toT
    (Rep.comp (f := fun t : St3.T => t.2.2.2.2.2) (g := Prod.fst) St3.rep_tail5 Rep.fst)

theorem St3.rep_outU : Rep (fun s : St3 => s.outU) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.2.2.2.2.2.1) St3.rep_toT
    (Rep.comp (f := fun t : St3.T => t.2.2.2.2.2.2) (g := Prod.fst) St3.rep_tail6 Rep.fst)

theorem St3.rep_cnt : Rep (fun s : St3 => s.cnt) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.2.2.2.2.2.2.1) St3.rep_toT
    (Rep.comp (f := fun t : St3.T => t.2.2.2.2.2.2.2) (g := Prod.fst) St3.rep_tail7 Rep.fst)

theorem St3.rep_z4 : Rep (fun s : St3 => s.z4) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.2.2.2.2.2.2.2.1) St3.rep_toT
    (Rep.comp (f := fun t : St3.T => t.2.2.2.2.2.2.2.2) (g := Prod.fst) St3.rep_tail8 Rep.fst)

theorem St3.rep_o4 : Rep (fun s : St3 => s.o4) :=
  Rep.comp (f := St3.toT) (g := fun t : St3.T => t.2.2.2.2.2.2.2.2.2) St3.rep_toT St3.rep_tail9

theorem St3.rep_mk {α : Type} [BitstringEncoding α]
    {g1 : α → List Bool} {g2 : α → List Bool}
    {g3 : α → List Bool} {g4 : α → List Bool} {g5 : α → List (List Bool)}
    {g6 : α → List (List Bool)} {g7 : α → List (List Bool)} {g8 : α → ℕ} {g9 : α → List Bool}
    {g10 : α → List Bool}
    (h1 : Rep g1) (h2 : Rep g2) (h3 : Rep g3) (h4 : Rep g4) (h5 : Rep g5) (h6 : Rep g6)
    (h7 : Rep g7) (h8 : Rep g8) (h9 : Rep g9) (h10 : Rep g10) :
    Rep (fun a : α =>
      St3.ofT (g1 a, g2 a, g3 a, g4 a, g5 a, g6 a, g7 a, g8 a, g9 a, g10 a)) :=
  Rep.comp (f := fun a : α =>
      (g1 a, g2 a, g3 a, g4 a, g5 a, g6 a, g7 a, g8 a, g9 a, g10 a)) (g := St3.ofT)
    (Rep.pair h1
      (Rep.pair h2
        (Rep.pair h3
          (Rep.pair h4
            (Rep.pair h5
              (Rep.pair h6
                (Rep.pair h7
                  (Rep.pair h8
                    (Rep.pair h9
                      h10))))))))) St3.rep_ofT

theorem St3.length_enc (s : St3) :
    (bitEncode s).length =
      2 * (bitEncode s.bits).length + 1 +
      2 * (bitEncode s.pad1).length + 1 + 2 * (bitEncode s.pad2).length + 1 +
      2 * (bitEncode s.cur).length + 1 + 2 * (bitEncode s.outC).length + 1 +
      2 * (bitEncode s.outE).length + 1 + 2 * (bitEncode s.outU).length + 1 +
      2 * (bitEncode s.cnt).length + 1 + 2 * (bitEncode s.z4).length + 1 +
      (bitEncode s.o4).length := by
  simp [St3.bitEncode_eq, St3.toT, bitEncode_pair]
  omega

/-- The four bits of the pair of strings of a slot: the variable pair and the forced pair.

Source: derived here. -/
def slotBits : Option Bool → List Bool
  | none => [false, false, false, false]
  | some true => [true, false, true, false]
  | some false => [false, true, true, false]

/-- Read a slot: the extra bits go to the current clause string, and four padding bits move from
the unused padding to the used padding.

Source: derived here. -/
def slot (add : List Bool) (s : St3) (r : List Bool) : St3 :=
  ⟨r, s.pad1 ++ [false, false, false, false], s.pad2.tail.tail.tail.tail, s.cur ++ add, s.outC,
    s.outE, s.outU, s.cnt, s.z4, s.o4⟩

/-- End a clause: its string is the bits of its slots, the unused padding and the bits of the
last slot; the padding is restored.

Source: derived here. -/
def endC (s : St3) (r : List Bool) : St3 :=
  ⟨r, [], s.pad1 ++ s.pad2, [], s.outC ++ [s.cur ++ s.pad2 ++ [false, false, false, true]],
    s.outE, s.outU, s.cnt, s.z4, s.o4⟩

/-- The action on the next two bits `a b` of the dense encoding.

Source: derived here. -/
def act (a b : Bool) (s : St3) (r : List Bool) : St3 :=
  if a then (if b then slot [false, true, true, false] s r else slot [true, false, true, false] s r)
  else (if b then slot [false, false, false, false] s r else endC s r)

/-- One step: read two bits.

Source: derived here. -/
def tick3 (s : St3) : St3 :=
  match s.bits with
  | [] => s
  | a :: r =>
    match r with
    | [] => s
    | b :: r' => act a b s r'

theorem rep_slot (add : List Bool) :
    Rep (fun p : St3 × List Bool => slot add p.1 p.2) := by
  have hp : ∀ {γ : Type} [BitstringEncoding γ] (f : St3 → γ), Rep f →
      Rep (fun p : St3 × List Bool => f p.1) :=
    fun f hf => Rep.comp (f := fun p : St3 × List Bool => p.1) (g := f) Rep.fst hf
  exact St3.rep_mk (g1 := fun p : St3 × List Bool => p.2)
    (g2 := fun p : St3 × List Bool => p.1.pad1 ++ [false, false, false, false])
    (g3 := fun p : St3 × List Bool => p.1.pad2.tail.tail.tail.tail)
    (g4 := fun p : St3 × List Bool => p.1.cur ++ add)
    (g5 := fun p : St3 × List Bool => p.1.outC) (g6 := fun p : St3 × List Bool => p.1.outE)
    (g7 := fun p : St3 × List Bool => p.1.outU) (g8 := fun p : St3 × List Bool => p.1.cnt)
    (g9 := fun p : St3 × List Bool => p.1.z4) (g10 := fun p : St3 × List Bool => p.1.o4)
    Rep.snd
    (Rep.comp (f := fun p : St3 × List Bool => p.1.pad1)
      (g := fun l : List Bool => l ++ [false, false, false, false]) (hp _ St3.rep_pad1)
      (Rep.append_const _))
    (Rep.comp (f := fun p : St3 × List Bool => p.1.pad2)
      (g := fun l : List Bool => l.tail.tail.tail.tail) (hp _ St3.rep_pad2)
      (Rep.comp (f := fun l : List Bool => l.tail.tail.tail) (g := fun l : List Bool => l.tail)
        (Rep.comp (f := fun l : List Bool => l.tail.tail) (g := fun l : List Bool => l.tail)
          (Rep.comp (f := fun l : List Bool => l.tail) (g := fun l : List Bool => l.tail)
            Rep.tail Rep.tail) Rep.tail) Rep.tail))
    (Rep.comp (f := fun p : St3 × List Bool => p.1.cur) (g := fun l : List Bool => l ++ add)
      (hp _ St3.rep_cur) (Rep.append_const _))
    (hp _ St3.rep_outC) (hp _ St3.rep_outE) (hp _ St3.rep_outU) (hp _ St3.rep_cnt)
    (hp _ St3.rep_z4) (hp _ St3.rep_o4)

theorem rep_endC : Rep (fun p : St3 × List Bool => endC p.1 p.2) := by
  have hp : ∀ {γ : Type} [BitstringEncoding γ] (f : St3 → γ), Rep f →
      Rep (fun p : St3 × List Bool => f p.1) :=
    fun f hf => Rep.comp (f := fun p : St3 × List Bool => p.1) (g := f) Rep.fst hf
  have hrow : Rep (fun p : St3 × List Bool => p.1.cur ++ p.1.pad2 ++ [false, false, false, true]) :=
    Rep.comp (f := fun p : St3 × List Bool => p.1.cur ++ p.1.pad2)
      (g := fun l : List Bool => l ++ [false, false, false, true])
      (Rep.comp (f := fun p : St3 × List Bool => (p.1.cur, p.1.pad2))
        (g := fun q : List Bool × List Bool => q.1 ++ q.2)
        (Rep.pair (hp _ St3.rep_cur) (hp _ St3.rep_pad2)) Rep.append) (Rep.append_const _)
  exact St3.rep_mk (g1 := fun p : St3 × List Bool => p.2)
    (g2 := fun _ : St3 × List Bool => ([] : List Bool))
    (g3 := fun p : St3 × List Bool => p.1.pad1 ++ p.1.pad2)
    (g4 := fun _ : St3 × List Bool => ([] : List Bool))
    (g5 := fun p : St3 × List Bool =>
      p.1.outC ++ [p.1.cur ++ p.1.pad2 ++ [false, false, false, true]])
    (g6 := fun p : St3 × List Bool => p.1.outE) (g7 := fun p : St3 × List Bool => p.1.outU)
    (g8 := fun p : St3 × List Bool => p.1.cnt) (g9 := fun p : St3 × List Bool => p.1.z4)
    (g10 := fun p : St3 × List Bool => p.1.o4)
    Rep.snd (Rep.const [])
    (Rep.comp (f := fun p : St3 × List Bool => (p.1.pad1, p.1.pad2))
      (g := fun q : List Bool × List Bool => q.1 ++ q.2)
      (Rep.pair (hp _ St3.rep_pad1) (hp _ St3.rep_pad2)) Rep.append)
    (Rep.const [])
    (Rep.comp (f := fun p : St3 × List Bool =>
        (p.1.cur ++ p.1.pad2 ++ [false, false, false, true], p.1.outC))
      (g := fun q : List Bool × List (List Bool) => q.2 ++ [q.1])
      (Rep.pair hrow (hp _ St3.rep_outC)) Rep.snoc)
    (hp _ St3.rep_outE) (hp _ St3.rep_outU) (hp _ St3.rep_cnt) (hp _ St3.rep_z4)
    (hp _ St3.rep_o4)

theorem rep_act :
    Rep (fun x : Bool × Bool × St3 × List Bool => act x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hs : ∀ add : List Bool,
      Rep (fun x : Bool × Bool × St3 × List Bool => slot add x.2.2.1 x.2.2.2) := fun add =>
    Rep.ctx (f := fun p : St3 × List Bool => slot add p.1 p.2) (rep_slot add)
  have he : Rep (fun x : Bool × Bool × St3 × List Bool => endC x.2.2.1 x.2.2.2) :=
    Rep.ctx (f := fun p : St3 × List Bool => endC p.1 p.2) rep_endC
  have hb : Rep (fun x : Bool × Bool × St3 × List Bool => x.2.1) := Rep.second
  exact Rep.cond (c := fun x : Bool × Bool × St3 × List Bool => x.1) Rep.fst
    (Rep.cond (c := fun x : Bool × Bool × St3 × List Bool => x.2.1) hb
      (hs [false, true, true, false]) (hs [true, false, true, false]))
    (Rep.cond (c := fun x : Bool × Bool × St3 × List Bool => x.2.1) hb
      (hs [false, false, false, false]) he)

theorem rep_tick3 : Rep tick3 := by
  -- the second bit is read in a context holding the first bit, the rest and the state
  have hinner : Rep (fun d : Bool × List Bool × St3 =>
      match d.2.1 with | [] => d.2.2 | b :: r' => act d.1 b d.2.2 r') := by
    have hs : Rep (fun d : Bool × List Bool × St3 => d.2.2) :=
      Rep.ctx (f := fun s : St3 => s) Rep.id
    have hA : Rep (fun x : Bool × List Bool × Bool × List Bool × St3 => x.2.2.1) :=
      Rep.ctx (f := fun d : Bool × List Bool × St3 => d.1) Rep.fst
    have hS : Rep (fun x : Bool × List Bool × Bool × List Bool × St3 => x.2.2.2.2) :=
      Rep.ctx (f := fun d : Bool × List Bool × St3 => d.2.2) hs
    have h := Rep.listCase' (δ := Bool × List Bool × St3) (l := fun d => d.2.1)
      (g0 := fun d => d.2.2)
      (g1 := fun x : Bool × List Bool × Bool × List Bool × St3 =>
        act x.2.2.1 x.1 x.2.2.2.2 x.2.1)
      Rep.second hs
      (Rep.comp (f := fun x : Bool × List Bool × Bool × List Bool × St3 =>
          (x.2.2.1, x.1, x.2.2.2.2, x.2.1))
        (g := fun y : Bool × Bool × St3 × List Bool => act y.1 y.2.1 y.2.2.1 y.2.2.2)
        (Rep.pair hA (Rep.pair Rep.fst (Rep.pair hS Rep.second))) rep_act)
    convert h using 1
    funext d
    rcases d with ⟨a, _ | ⟨b, r'⟩, s⟩ <;> rfl
  have h := Rep.listCase' (δ := St3) (l := fun s => s.bits) (g0 := fun s => s)
    (g1 := fun a : Bool × List Bool × St3 =>
      match a.2.1 with | [] => a.2.2 | b :: r' => act a.1 b a.2.2 r')
    St3.rep_bits Rep.id hinner
  convert h using 1
  funext s
  rcases s with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, pad1, pad2, cur, oC, oE, oU, cnt, z, o⟩ <;> rfl

/-- The start of the machine, from the finished machine of the strings with ones at one pair.

Source: derived here. -/
def init3 (s : St2) : St3 :=
  ⟨s.w, [], s.z4, [], [], s.outE, s.outU, s.cnt, s.z4, s.o4⟩

theorem rep_init3 : Rep init3 :=
  St3.rep_mk (g1 := fun s : St2 => s.w) (g2 := fun _ : St2 => ([] : List Bool))
    (g3 := fun s : St2 => s.z4) (g4 := fun _ : St2 => ([] : List Bool))
    (g5 := fun _ : St2 => ([] : List (List Bool))) (g6 := fun s : St2 => s.outE)
    (g7 := fun s : St2 => s.outU) (g8 := fun s : St2 => s.cnt) (g9 := fun s : St2 => s.z4)
    (g10 := fun s : St2 => s.o4)
    St2.rep_w (Rep.const []) St2.rep_z4 (Rep.const []) (Rep.const []) St2.rep_outE St2.rep_outU
    St2.rep_cnt St2.rep_z4 St2.rep_o4

/-- The bits of the slots of a clause.

Source: derived here. -/
def flatBits (C : List (Option Bool)) : List Bool := C.flatMap slotBits

/-- The string of a clause among `B` slots: its slots, the padding and the last slot.

Source: derived here. -/
def rowOf (B : ℕ) (C : List (Option Bool)) : List Bool :=
  flatBits C ++ List.replicate (4 * (B - C.length)) false ++ [false, false, false, true]

theorem tick3_short (s : St3) (h : s.bits.length ≤ 1) : tick3 s = s := by
  rcases s with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, _⟩ <;> simp at h <;> rfl

theorem iterate_tick3_short (s : St3) (h : s.bits.length ≤ 1) (n : ℕ) : tick3^[n] s = s :=
  Function.iterate_fixed (tick3_short s h) n

theorem tail4_replicate (n : ℕ) :
    (List.replicate n false).tail.tail.tail.tail = List.replicate (n - 4) false := by
  rcases n with _ | _ | _ | _ | n <;> simp

theorem slot_step (B : ℕ) (C0 : List (Option Bool)) (sl : Option Bool)
    (x r : List Bool) (oC oE oU : List (List Bool)) (cnt : ℕ) (z o : List Bool) :
    slot (slotBits sl) ⟨x, List.replicate (4 * C0.length) false,
        List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ r =
      ⟨r, List.replicate (4 * (C0 ++ [sl]).length) false,
        List.replicate (4 * (B - (C0 ++ [sl]).length)) false, flatBits (C0 ++ [sl]),
        oC, oE, oU, cnt, z, o⟩ := by
  have e1 : 4 * (C0.length + 1) = 4 * C0.length + 4 := by ring
  simp only [slot, flatBits, List.flatMap_append, List.length_append, List.length_singleton, e1,
    List.replicate_add, tail4_replicate, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have e2 : 4 * (B - C0.length) - 4 = 4 * (B - (C0.length + 1)) := by omega
  rw [e2]
  rfl

/-- The run of the machine on the remaining bits `bits`, with the clause `C0` read so far.

Source: derived here. -/
theorem run3 (B : ℕ) : ∀ (N : ℕ) (bits : List Bool), bits.length ≤ N →
    ∀ (C0 : List (Option Bool)) (oC oE oU : List (List Bool)) (cnt : ℕ) (z o : List Bool),
    C0.length + bits.length ≤ B → ∀ n, bits.length ≤ n →
    ∃ b' p1 p2 c', tick3^[n] ⟨bits, List.replicate (4 * C0.length) false,
        List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ =
      ⟨b', p1, p2, c', oC ++ (Cslib.Complexity.DenseSAT.decodeAux bits C0.reverse).map (rowOf B),
        oE, oU, cnt, z, o⟩ := by
  intro N
  induction N with
  | zero =>
    intro bits hb C0 oC oE oU cnt z o _ n _
    have : bits = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], List.replicate (4 * C0.length) false, List.replicate (4 * (B - C0.length)) false,
      flatBits C0, by
        rw [iterate_tick3_short _ (by simp)]
        simp [Cslib.Complexity.DenseSAT.decodeAux]⟩
  | succ N ih =>
    intro bits hb C0 oC oE oU cnt z o hC n hn
    rcases bits with _ | ⟨a, _ | ⟨b, r⟩⟩
    · exact ⟨[], List.replicate (4 * C0.length) false, List.replicate (4 * (B - C0.length)) false,
        flatBits C0, by
        rw [iterate_tick3_short _ (by simp)]; simp [Cslib.Complexity.DenseSAT.decodeAux]⟩
    · exact ⟨[a], List.replicate (4 * C0.length) false, List.replicate (4 * (B - C0.length)) false,
        flatBits C0, by
        rw [iterate_tick3_short _ (by simp)]; simp [Cslib.Complexity.DenseSAT.decodeAux]⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
      have hr : r.length ≤ N := by simp at hb; omega
      have hr' : r.length ≤ n' := by simp at hn; omega
      have hj : C0.length ≤ B := by simp at hC; omega
      rw [Function.iterate_succ_apply]
      cases a <;> cases b
      · -- end of a clause
        have hs : tick3 ⟨false :: false :: r, List.replicate (4 * C0.length) false,
            List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ =
            ⟨r, List.replicate (4 * ([] : List (Option Bool)).length) false,
              List.replicate (4 * (B - ([] : List (Option Bool)).length)) false,
              flatBits [], oC ++ [rowOf B C0], oE, oU, cnt, z, o⟩ := by
          have hp : List.replicate (4 * C0.length) false ++
              List.replicate (4 * (B - C0.length)) false = List.replicate (4 * B) false := by
            rw [← List.replicate_add]; congr 1; omega
          simp [tick3, act, endC, hp, rowOf, flatBits]
        rw [hs]
        obtain ⟨b', p1, p2, c', h⟩ := ih r hr [] (oC ++ [rowOf B C0]) oE oU cnt z o
          (by simp at hC ⊢; omega) n' hr'
        refine ⟨b', p1, p2, c', ?_⟩
        rw [h]
        simp [Cslib.Complexity.DenseSAT.decodeAux]
      · -- an empty slot
        have hs : tick3 ⟨false :: true :: r, List.replicate (4 * C0.length) false,
            List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ =
            slot (slotBits none) ⟨false :: true :: r, List.replicate (4 * C0.length) false,
            List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ r := rfl
        rw [hs, slot_step B C0 none]
        obtain ⟨b', p1, p2, c', h⟩ := ih r hr (C0 ++ [none]) oC oE oU cnt z o
          (by simp at hC ⊢; omega) n' hr'
        refine ⟨b', p1, p2, c', ?_⟩
        rw [h]
        simp [Cslib.Complexity.DenseSAT.decodeAux]
      · -- a positive literal
        have hs : tick3 ⟨true :: false :: r, List.replicate (4 * C0.length) false,
            List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ =
            slot (slotBits (some true)) ⟨true :: false :: r, List.replicate (4 * C0.length) false,
            List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ r := rfl
        rw [hs, slot_step B C0 (some true)]
        obtain ⟨b', p1, p2, c', h⟩ := ih r hr (C0 ++ [(some true)]) oC oE oU cnt z o
          (by simp at hC ⊢; omega) n' hr'
        refine ⟨b', p1, p2, c', ?_⟩
        rw [h]
        simp [Cslib.Complexity.DenseSAT.decodeAux]
      · -- a negative literal
        have hs : tick3 ⟨true :: true :: r, List.replicate (4 * C0.length) false,
            List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ =
            slot (slotBits (some false)) ⟨true :: true :: r, List.replicate (4 * C0.length) false,
            List.replicate (4 * (B - C0.length)) false, flatBits C0, oC, oE, oU, cnt, z, o⟩ r := rfl
        rw [hs, slot_step B C0 (some false)]
        obtain ⟨b', p1, p2, c', h⟩ := ih r hr (C0 ++ [(some false)]) oC oE oU cnt z o
          (by simp at hC ⊢; omega) n' hr'
        refine ⟨b', p1, p2, c', ?_⟩
        rw [h]
        simp [Cslib.Complexity.DenseSAT.decodeAux]

theorem tick3_orbit : ∃ q : Polynomial ℕ, ∀ b i, i ≤ (bitEncode b).length + 1 →
    (bitEncode (tick3^[i] b)).length ≤ q.eval (bitEncode b).length := by
  refine orbit_bound tick3
    (fun s => (2 * (bitEncode s.bits).length + 1) + (2 * (bitEncode s.pad1).length + 1) +
      (2 * (bitEncode s.pad2).length + 1) + (2 * (bitEncode s.cur).length + 1) +
      (2 * (bitEncode s.outE).length + 1) + (2 * (bitEncode s.outU).length + 1) +
      (2 * (bitEncode s.cnt).length + 1) + (2 * (bitEncode s.z4).length + 1) +
      (bitEncode s.o4).length)
    (fun s => 2 * (bitEncode s.outC).length + 1) 2 48 50 0 ?_ ?_ ?_ ?_ ?_
  · intro s
    rcases s with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, pad1, pad2, cur, oC, oE, oU, cnt, z, o⟩
    · simp [tick3]
    · simp [tick3]
    · cases a <;> cases b <;>
      simp only [tick3, act, slot, endC, length_bitEncode_listBool, List.length_append,
        List.length_tail, List.length_cons, List.length_nil, ite_true, ite_false,
        Bool.false_eq_true, bitEncode_nil] <;> omega
  · intro s
    rcases s with ⟨_ | ⟨a, _ | ⟨b, r⟩⟩, pad1, pad2, cur, oC, oE, oU, cnt, z, o⟩
    · simp only [tick3]; omega
    · simp only [tick3]; omega
    · cases a <;> cases b <;>
      simp only [tick3, act, slot, endC, length_bitEncode_listBool, 
        List.length_cons, List.length_nil, ite_true, ite_false, Bool.false_eq_true,
        length_bitEncode_append, Rep.bitEncode_singleton, length_delimit] <;> omega
  · intro s
    rw [St3.length_enc]
    omega
  · intro s
    rw [St3.length_enc]
    omega
  · intro s
    rw [St3.length_enc]
    omega

/-- The instance of the machine: the all-zero and all-one strings, the strings with ones at one
pair, and the strings of the clauses.

Source: derived here. -/
def out3 (s : St3) : List (List Bool) × ℕ :=
  ([s.z4 ++ [false, false, false, false], s.o4 ++ [true, true, true, true]] ++ s.outE ++ s.outU ++
    s.outC, s.cnt)

theorem rep_out3 : Rep out3 := by
  have hZ : Rep (fun s : St3 => s.z4 ++ [false, false, false, false]) :=
    Rep.comp (f := fun s : St3 => s.z4)
      (g := fun l : List Bool => l ++ [false, false, false, false]) St3.rep_z4
      (Rep.append_const _)
  have hO : Rep (fun s : St3 => s.o4 ++ [true, true, true, true]) :=
    Rep.comp (f := fun s : St3 => s.o4) (g := fun l : List Bool => l ++ [true, true, true, true])
      St3.rep_o4 (Rep.append_const _)
  have hO' : Rep (fun s : St3 => [s.o4 ++ [true, true, true, true]]) :=
    Rep.comp (f := fun s : St3 => (s.o4 ++ [true, true, true, true], ([] : List (List Bool))))
      (g := fun p : List Bool × List (List Bool) => p.1 :: p.2)
      (Rep.pair hO (Rep.const [])) Rep.cons
  have h2 : Rep (fun s : St3 =>
      [s.z4 ++ [false, false, false, false], s.o4 ++ [true, true, true, true]]) :=
    Rep.comp (f := fun s : St3 => (s.z4 ++ [false, false, false, false],
        [s.o4 ++ [true, true, true, true]]))
      (g := fun p : List Bool × List (List Bool) => p.1 :: p.2) (Rep.pair hZ hO') Rep.cons
  have happ : ∀ (f g : St3 → List (List Bool)), Rep f → Rep g → Rep (fun s => f s ++ g s) :=
    fun f g hf hg => Rep.comp (f := fun s => (f s, g s))
      (g := fun p : List (List Bool) × List (List Bool) => p.1 ++ p.2) (Rep.pair hf hg) Rep.append
  exact Rep.pair (happ _ _ (happ _ _ (happ _ _ h2 St3.rep_outE) St3.rep_outU) St3.rep_outC)
    St3.rep_cnt

theorem length_init3_ge (s : St2) : 3 * s.w.length ≤ (bitEncode (init3 s)).length := by
  rw [St3.length_enc]
  simp only [init3, length_bitEncode_listBool]
  omega

end MetaMathlibExt.Complexity.NPComplete.ClosestString
