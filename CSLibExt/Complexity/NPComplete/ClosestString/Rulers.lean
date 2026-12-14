/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FueledFun
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The ruler machine

A step machine that reads a bit string and builds the strings of four times as many zeros and of
four times as many ones.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClosestString

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- The state of the machine.

Source: derived here. -/
structure St1 where
  /-- The bits of the input not read yet. -/
  todo : List Bool
  /-- The input bit string. -/
  w : List Bool
  /-- Four zeros for each bit read. -/
  z4 : List Bool
  /-- Four ones for each bit read. -/
  o4 : List Bool

/-- The state as nested pairs.

Source: derived here. -/
abbrev St1.T :=
  List Bool × List Bool × List Bool × List Bool

/-- The state as nested pairs.

Source: derived here. -/
def St1.toT (s : St1) : St1.T :=
  (s.todo, s.w, s.z4, s.o4)

/-- The state from nested pairs.

Source: derived here. -/
def St1.ofT (t : St1.T) : St1 :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

theorem St1.ofT_toT (s : St1) : St1.ofT s.toT = s := rfl

theorem St1.toT_ofT (t : St1.T) : (St1.ofT t).toT = t := rfl

instance : BitstringEncoding St1 :=
  ⟨{ encode := fun s => bitEncode s.toT
     decode := fun l => (bitDecode (α := St1.T) l).map St1.ofT
     decode_encode := fun s => by simp [St1.ofT_toT] }⟩

theorem St1.bitEncode_eq (s : St1) : bitEncode s = bitEncode s.toT := rfl

theorem St1.rep_toT : Rep St1.toT :=
  ⟨_root_.id, isPolyTime_id, fun s => by simp [St1.bitEncode_eq]⟩

theorem St1.rep_ofT : Rep St1.ofT :=
  ⟨_root_.id, isPolyTime_id, fun t => by simp [St1.bitEncode_eq, St1.toT_ofT]⟩

theorem St1.rep_tail1 : Rep (fun t : St1.T => t.2) := Rep.snd

theorem St1.rep_tail2 : Rep (fun t : St1.T => t.2.2) :=
  Rep.comp (f := fun t : St1.T => t.2) (g := Prod.snd) St1.rep_tail1 Rep.snd

theorem St1.rep_tail3 : Rep (fun t : St1.T => t.2.2.2) :=
  Rep.comp (f := fun t : St1.T => t.2.2) (g := Prod.snd) St1.rep_tail2 Rep.snd

theorem St1.rep_todo : Rep (fun s : St1 => s.todo) :=
  Rep.comp (f := St1.toT) (g := fun t : St1.T => t.1) St1.rep_toT Rep.fst

theorem St1.rep_w : Rep (fun s : St1 => s.w) :=
  Rep.comp (f := St1.toT) (g := fun t : St1.T => t.2.1) St1.rep_toT
    (Rep.comp (f := fun t : St1.T => t.2) (g := Prod.fst) St1.rep_tail1 Rep.fst)

theorem St1.rep_z4 : Rep (fun s : St1 => s.z4) :=
  Rep.comp (f := St1.toT) (g := fun t : St1.T => t.2.2.1) St1.rep_toT
    (Rep.comp (f := fun t : St1.T => t.2.2) (g := Prod.fst) St1.rep_tail2 Rep.fst)

theorem St1.rep_o4 : Rep (fun s : St1 => s.o4) :=
  Rep.comp (f := St1.toT) (g := fun t : St1.T => t.2.2.2) St1.rep_toT St1.rep_tail3

theorem St1.rep_mk {α : Type} [BitstringEncoding α]
    {g1 : α → List Bool} {g2 : α → List Bool}
    {g3 : α → List Bool} {g4 : α → List Bool}
    (h1 : Rep g1) (h2 : Rep g2) (h3 : Rep g3) (h4 : Rep g4) :
    Rep (fun a : α =>
      St1.ofT (g1 a, g2 a, g3 a, g4 a)) :=
  Rep.comp (f := fun a : α =>
      (g1 a, g2 a, g3 a, g4 a)) (g := St1.ofT)
    (Rep.pair h1
      (Rep.pair h2
        (Rep.pair h3
          h4))) St1.rep_ofT

theorem St1.length_enc (s : St1) :
    (bitEncode s).length =
      2 * (bitEncode s.todo).length + 1 + 2 * (bitEncode s.w).length + 1 +
      2 * (bitEncode s.z4).length + 1 + (bitEncode s.o4).length := by
  simp [St1.bitEncode_eq, St1.toT, bitEncode_pair]
  omega

/-- One step: take one bit off the todo list and add four zeros and four ones.

Source: derived here. -/
def tick1 (s : St1) : St1 :=
  match s.todo with
  | [] => s
  | _ :: t => ⟨t, s.w, s.z4 ++ [false, false, false, false], s.o4 ++ [true, true, true, true]⟩

theorem rep_tick1 : Rep tick1 := by
  have hg : Rep (fun a : Bool × List Bool × St1 =>
      (⟨a.2.1, a.2.2.w, a.2.2.z4 ++ [false, false, false, false],
        a.2.2.o4 ++ [true, true, true, true]⟩ : St1)) :=
    St1.rep_mk (g1 := fun a : Bool × List Bool × St1 => a.2.1)
      (g2 := fun a : Bool × List Bool × St1 => a.2.2.w)
      (g3 := fun a : Bool × List Bool × St1 => a.2.2.z4 ++ [false, false, false, false])
      (g4 := fun a : Bool × List Bool × St1 => a.2.2.o4 ++ [true, true, true, true])
      Rep.second (Rep.ctx St1.rep_w)
      (Rep.comp (f := fun a : Bool × List Bool × St1 => a.2.2.z4)
        (g := fun l : List Bool => l ++ [false, false, false, false])
        (Rep.ctx St1.rep_z4) (Rep.append_const _))
      (Rep.comp (f := fun a : Bool × List Bool × St1 => a.2.2.o4)
        (g := fun l : List Bool => l ++ [true, true, true, true])
        (Rep.ctx St1.rep_o4) (Rep.append_const _))
  have h := Rep.listCase' (δ := St1) (l := fun s => s.todo) (g0 := fun s => s)
    (g1 := fun a : Bool × List Bool × St1 =>
      (⟨a.2.1, a.2.2.w, a.2.2.z4 ++ [false, false, false, false],
        a.2.2.o4 ++ [true, true, true, true]⟩ : St1)) St1.rep_todo Rep.id hg
  convert h using 1
  funext s
  rcases s with ⟨_ | ⟨a, t⟩, w, z, o⟩ <;> rfl

/-- The start of the ruler machine: the whole bit string is still to do.

Source: derived here. -/
def init1 (w : List Bool) : St1 := ⟨w, w, [], []⟩

theorem rep_init1 : Rep init1 :=
  St1.rep_mk (g1 := fun w : List Bool => w) (g2 := fun w : List Bool => w)
    (g3 := fun _ : List Bool => ([] : List Bool)) (g4 := fun _ : List Bool => ([] : List Bool))
    Rep.id Rep.id (Rep.const []) (Rep.const [])

theorem tick1_nil (w z o : List Bool) : tick1 ⟨[], w, z, o⟩ = ⟨[], w, z, o⟩ := rfl

theorem tick1_cons (a : Bool) (t w z o : List Bool) :
    tick1 ⟨a :: t, w, z, o⟩ =
      ⟨t, w, z ++ [false, false, false, false], o ++ [true, true, true, true]⟩ := rfl

theorem run1 (todo w z o : List Bool) :
    tick1^[todo.length] ⟨todo, w, z, o⟩ =
      ⟨[], w, z ++ List.replicate (4 * todo.length) false,
        o ++ List.replicate (4 * todo.length) true⟩ := by
  induction todo generalizing z o with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Function.iterate_succ_apply, tick1_cons, ih]
    have e : 4 * (t.length + 1) = 4 + 4 * t.length := by ring
    simp [e, List.replicate_add]

theorem length_init1 (w : List Bool) : 3 * w.length ≤ (bitEncode (init1 w)).length := by
  rw [St1.length_enc]
  simp only [init1, length_bitEncode_listBool]
  omega

theorem rulers_eq (w : List Bool) (n : ℕ) (hn : w.length ≤ n) :
    tick1^[n] (init1 w) =
      ⟨[], w, List.replicate (4 * w.length) false, List.replicate (4 * w.length) true⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply, init1, run1]
  simp only [List.nil_append]
  exact Function.iterate_fixed rfl k

theorem tick1_orbit : ∃ q : Polynomial ℕ, ∀ b i, i ≤ (bitEncode b).length + 1 →
    (bitEncode (tick1^[i] b)).length ≤ q.eval (bitEncode b).length := by
  refine orbit_bound tick1
    (fun s => 2 * (bitEncode s.todo).length + 1 + 2 * (bitEncode s.w).length + 1)
    (fun s => 2 * (bitEncode s.z4).length + 1 + (bitEncode s.o4).length) 1 0 36 0 ?_ ?_ ?_ ?_ ?_
  · intro s
    rcases s with ⟨_ | ⟨a, t⟩, w, z, o⟩ <;> simp [tick1, length_bitEncode_listBool]
  · intro s
    rcases s with ⟨_ | ⟨a, t⟩, w, z, o⟩ <;> simp [tick1, length_bitEncode_listBool] <;> omega
  · intro s
    rw [St1.length_enc]
    omega
  · intro s
    rw [St1.length_enc]
    omega
  · intro s
    rw [St1.length_enc]
    omega

/-- The rulers of four times as many zeros and ones as bits, computed in polynomial time.

Source: derived here. -/
theorem isPolyTime_rulers : IsPolyTime (fun w : List Bool =>
    (⟨[], w, List.replicate (4 * w.length) false, List.replicate (4 * w.length) true⟩ : St1)) := by
  obtain ⟨q, hq⟩ := tick1_orbit
  have h := isPolyTime_fueled (init := init1) rep_init1.isPolyTime rep_tick1.isPolyTime q hq
    (out := fun s : St1 => s) Rep.id.isPolyTime
  convert h using 1
  funext w
  rw [rulers_eq w _ (by have := length_init1 w; omega)]

end MetaMathlibExt.Complexity.NPComplete.ClosestString
