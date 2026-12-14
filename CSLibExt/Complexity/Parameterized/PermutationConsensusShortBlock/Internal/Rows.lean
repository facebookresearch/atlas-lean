/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.NatSucc
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FueledFun
public import CSLibExt.Complexity.Parameterized.PermutationConsensusShortBlock.Internal.Semantics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The machine for the permutation rows

A step machine that, for a list of bit strings, builds the list of permutations of the letters
`1, 2, …` that sends a bit string to its list of pairs of letters, one pair per bit, swapped for
a one bit.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ShortBlock

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- The state of the machine.

Source: derived here. -/
structure St4 where
  /-- The bit strings not read yet, followed by an empty one. -/
  rows : List (List Bool)
  /-- The bits of the current bit string not read yet. -/
  cur : List Bool
  /-- The number of letters used by the finished pairs of the current bit string. -/
  k : ℕ
  /-- The pairs of letters of the current bit string read so far. -/
  curOut : List ℕ
  /-- The finished permutations, after an empty first entry. -/
  out : List (List ℕ)
  /-- The distance bound, carried along. -/
  dd : ℕ

/-- The state as nested pairs.

Source: derived here. -/
abbrev St4.T :=
  List (List Bool) × List Bool × ℕ × List ℕ × List (List ℕ) × ℕ

/-- The state as nested pairs.

Source: derived here. -/
def St4.toT (s : St4) : St4.T :=
  (s.rows, s.cur, s.k, s.curOut, s.out, s.dd)

/-- The state from nested pairs.

Source: derived here. -/
def St4.ofT (t : St4.T) : St4 :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

theorem St4.ofT_toT (s : St4) : St4.ofT s.toT = s := rfl

theorem St4.toT_ofT (t : St4.T) : (St4.ofT t).toT = t := rfl

instance : BitstringEncoding St4 :=
  ⟨{ encode := fun s => bitEncode s.toT
     decode := fun l => (bitDecode (α := St4.T) l).map St4.ofT
     decode_encode := fun s => by simp [St4.ofT_toT] }⟩

theorem St4.bitEncode_eq (s : St4) : bitEncode s = bitEncode s.toT := rfl

theorem St4.rep_toT : Rep St4.toT :=
  ⟨_root_.id, isPolyTime_id, fun s => by simp [St4.bitEncode_eq]⟩

theorem St4.rep_ofT : Rep St4.ofT :=
  ⟨_root_.id, isPolyTime_id, fun t => by simp [St4.bitEncode_eq, St4.toT_ofT]⟩

theorem St4.rep_tail1 : Rep (fun t : St4.T => t.2) := Rep.snd

theorem St4.rep_tail2 : Rep (fun t : St4.T => t.2.2) :=
  Rep.comp (f := fun t : St4.T => t.2) (g := Prod.snd) St4.rep_tail1 Rep.snd

theorem St4.rep_tail3 : Rep (fun t : St4.T => t.2.2.2) :=
  Rep.comp (f := fun t : St4.T => t.2.2) (g := Prod.snd) St4.rep_tail2 Rep.snd

theorem St4.rep_tail4 : Rep (fun t : St4.T => t.2.2.2.2) :=
  Rep.comp (f := fun t : St4.T => t.2.2.2) (g := Prod.snd) St4.rep_tail3 Rep.snd

theorem St4.rep_tail5 : Rep (fun t : St4.T => t.2.2.2.2.2) :=
  Rep.comp (f := fun t : St4.T => t.2.2.2.2) (g := Prod.snd) St4.rep_tail4 Rep.snd

theorem St4.rep_rows : Rep (fun s : St4 => s.rows) :=
  Rep.comp (f := St4.toT) (g := fun t : St4.T => t.1) St4.rep_toT Rep.fst

theorem St4.rep_cur : Rep (fun s : St4 => s.cur) :=
  Rep.comp (f := St4.toT) (g := fun t : St4.T => t.2.1) St4.rep_toT
    (Rep.comp (f := fun t : St4.T => t.2) (g := Prod.fst) St4.rep_tail1 Rep.fst)

theorem St4.rep_k : Rep (fun s : St4 => s.k) :=
  Rep.comp (f := St4.toT) (g := fun t : St4.T => t.2.2.1) St4.rep_toT
    (Rep.comp (f := fun t : St4.T => t.2.2) (g := Prod.fst) St4.rep_tail2 Rep.fst)

theorem St4.rep_curOut : Rep (fun s : St4 => s.curOut) :=
  Rep.comp (f := St4.toT) (g := fun t : St4.T => t.2.2.2.1) St4.rep_toT
    (Rep.comp (f := fun t : St4.T => t.2.2.2) (g := Prod.fst) St4.rep_tail3 Rep.fst)

theorem St4.rep_out : Rep (fun s : St4 => s.out) :=
  Rep.comp (f := St4.toT) (g := fun t : St4.T => t.2.2.2.2.1) St4.rep_toT
    (Rep.comp (f := fun t : St4.T => t.2.2.2.2) (g := Prod.fst) St4.rep_tail4 Rep.fst)

theorem St4.rep_dd : Rep (fun s : St4 => s.dd) :=
  Rep.comp (f := St4.toT) (g := fun t : St4.T => t.2.2.2.2.2) St4.rep_toT St4.rep_tail5

theorem St4.rep_mk {α : Type} [BitstringEncoding α]
    {g1 : α → List (List Bool)}
    {g2 : α → List Bool} {g3 : α → ℕ} {g4 : α → List ℕ} {g5 : α → List (List ℕ)} {g6 : α → ℕ}
    (h1 : Rep g1) (h2 : Rep g2) (h3 : Rep g3) (h4 : Rep g4) (h5 : Rep g5) (h6 : Rep g6) :
    Rep (fun a : α =>
      St4.ofT (g1 a, g2 a, g3 a, g4 a, g5 a, g6 a)) :=
  Rep.comp (f := fun a : α =>
      (g1 a, g2 a, g3 a, g4 a, g5 a, g6 a)) (g := St4.ofT)
    (Rep.pair h1
      (Rep.pair h2
        (Rep.pair h3
          (Rep.pair h4
            (Rep.pair h5
              h6))))) St4.rep_ofT

theorem St4.length_enc (s : St4) :
    (bitEncode s).length =
      2 * (bitEncode s.rows).length + 1 +
      2 * (bitEncode s.cur).length + 1 + 2 * (bitEncode s.k).length + 1 +
      2 * (bitEncode s.curOut).length + 1 + 2 * (bitEncode s.out).length + 1 +
      (bitEncode s.dd).length := by
  simp [St4.bitEncode_eq, St4.toT, bitEncode_pair]
  omega

/-- The two numerals, in the order of a bit: `k+2, k+1` for a one bit, `k+1, k+2` for a zero bit.

Source: derived here. -/
def pairNums (b : Bool) (k : ℕ) : List ℕ := if b then [k + 1 + 1, k + 1] else [k + 1, k + 1 + 1]

/-- Read one bit of the current row.

Source: derived here. -/
def bitStep (b : Bool) (t : List Bool) (s : St4) : St4 :=
  ⟨s.rows, t, s.k + 1 + 1, s.curOut ++ pairNums b s.k, s.out, s.dd⟩

/-- Finish the current row and load the next one.

Source: derived here. -/
def loadStep (r : List Bool) (rs : List (List Bool)) (s : St4) : St4 :=
  ⟨rs, r, 0, [], s.out ++ [s.curOut], s.dd⟩

/-- One step.

Source: derived here. -/
def tick4 (s : St4) : St4 :=
  match s.cur with
  | b :: t => bitStep b t s
  | [] =>
    match s.rows with
    | r :: rs => loadStep r rs s
    | [] => s

theorem rep_list2 {α : Type} [BitstringEncoding α] : Rep (fun q : α × α => [q.1, q.2]) :=
  Rep.comp (f := fun q : α × α => (q.1, [q.2])) (g := fun p : α × List α => p.1 :: p.2)
    (Rep.pair Rep.fst (Rep.comp (f := fun q : α × α => (q.2, ([] : List α)))
      (g := fun p : α × List α => p.1 :: p.2) (Rep.pair Rep.snd (Rep.const [])) Rep.cons))
    Rep.cons

theorem rep_pairNums : Rep (fun p : Bool × ℕ => pairNums p.1 p.2) := by
  have h1 : Rep (fun p : Bool × ℕ => p.2 + 1) :=
    Rep.comp (f := fun p : Bool × ℕ => p.2) (g := fun n : ℕ => n + 1) Rep.snd Rep.succ
  have h2 : Rep (fun p : Bool × ℕ => p.2 + 1 + 1) :=
    Rep.comp (f := fun p : Bool × ℕ => p.2 + 1) (g := fun n : ℕ => n + 1) h1 Rep.succ
  exact Rep.cond (c := fun p : Bool × ℕ => p.1) Rep.fst
    (Rep.comp (f := fun p : Bool × ℕ => (p.2 + 1 + 1, p.2 + 1))
      (g := fun q : ℕ × ℕ => [q.1, q.2]) (Rep.pair h2 h1) rep_list2)
    (Rep.comp (f := fun p : Bool × ℕ => (p.2 + 1, p.2 + 1 + 1))
      (g := fun q : ℕ × ℕ => [q.1, q.2]) (Rep.pair h1 h2) rep_list2)

theorem rep_bitStep :
    Rep (fun x : Bool × List Bool × St4 => bitStep x.1 x.2.1 x.2.2) := by
  have hs : ∀ {γ : Type} [BitstringEncoding γ] (f : St4 → γ), Rep f →
      Rep (fun x : Bool × List Bool × St4 => f x.2.2) := fun f hf =>
    Rep.comp (f := fun x : Bool × List Bool × St4 => x.2.2) (g := f)
      (Rep.comp (f := fun x : Bool × List Bool × St4 => x.2) (g := fun u : List Bool × St4 => u.2)
        Rep.snd Rep.snd) hf
  exact St4.rep_mk (g1 := fun x : Bool × List Bool × St4 => x.2.2.rows)
    (g2 := fun x : Bool × List Bool × St4 => x.2.1)
    (g3 := fun x : Bool × List Bool × St4 => x.2.2.k + 1 + 1)
    (g4 := fun x : Bool × List Bool × St4 => x.2.2.curOut ++ pairNums x.1 x.2.2.k)
    (g5 := fun x : Bool × List Bool × St4 => x.2.2.out)
    (g6 := fun x : Bool × List Bool × St4 => x.2.2.dd)
    (hs _ St4.rep_rows) Rep.second
    (Rep.comp (f := fun x : Bool × List Bool × St4 => x.2.2.k + 1) (g := fun n : ℕ => n + 1)
      (Rep.comp (f := fun x : Bool × List Bool × St4 => x.2.2.k) (g := fun n : ℕ => n + 1)
        (hs _ St4.rep_k) Rep.succ) Rep.succ)
    (Rep.comp (f := fun x : Bool × List Bool × St4 => (x.2.2.curOut, pairNums x.1 x.2.2.k))
      (g := fun q : List ℕ × List ℕ => q.1 ++ q.2)
      (Rep.pair (hs _ St4.rep_curOut)
        (Rep.comp (f := fun x : Bool × List Bool × St4 => (x.1, x.2.2.k))
          (g := fun p : Bool × ℕ => pairNums p.1 p.2)
          (Rep.pair Rep.fst (hs _ St4.rep_k)) rep_pairNums)) Rep.append)
    (hs _ St4.rep_out) (hs _ St4.rep_dd)

theorem rep_loadStep :
    Rep (fun x : List Bool × List (List Bool) × St4 => loadStep x.1 x.2.1 x.2.2) := by
  have hs : ∀ {γ : Type} [BitstringEncoding γ] (f : St4 → γ), Rep f →
      Rep (fun x : List Bool × List (List Bool) × St4 => f x.2.2) := fun f hf =>
    Rep.comp (f := fun x : List Bool × List (List Bool) × St4 => x.2.2) (g := f)
      (Rep.comp (f := fun x : List Bool × List (List Bool) × St4 => x.2)
        (g := fun u : List (List Bool) × St4 => u.2) Rep.snd Rep.snd) hf
  exact St4.rep_mk (g1 := fun x : List Bool × List (List Bool) × St4 => x.2.1)
    (g2 := fun x : List Bool × List (List Bool) × St4 => x.1)
    (g3 := fun _ : List Bool × List (List Bool) × St4 => (0 : ℕ))
    (g4 := fun _ : List Bool × List (List Bool) × St4 => ([] : List ℕ))
    (g5 := fun x : List Bool × List (List Bool) × St4 => x.2.2.out ++ [x.2.2.curOut])
    (g6 := fun x : List Bool × List (List Bool) × St4 => x.2.2.dd)
    Rep.second Rep.fst (Rep.const 0) (Rep.const [])
    (Rep.comp (f := fun x : List Bool × List (List Bool) × St4 => (x.2.2.curOut, x.2.2.out))
      (g := fun q : List ℕ × List (List ℕ) => q.2 ++ [q.1])
      (Rep.pair (hs _ St4.rep_curOut) (hs _ St4.rep_out)) Rep.snoc)
    (hs _ St4.rep_dd)

theorem rep_tick4 : Rep tick4 := by
  have hinner : Rep (fun s : St4 => match s.rows with | [] => s | r :: rs => loadStep r rs s) := by
    have h := Rep.listCase' (δ := St4) (l := fun s => s.rows) (g0 := fun s => s)
      (g1 := fun x : List Bool × List (List Bool) × St4 => loadStep x.1 x.2.1 x.2.2)
      St4.rep_rows Rep.id rep_loadStep
    convert h using 1
    funext s
    rcases s with ⟨_ | ⟨r, rs⟩, cur, k, co, out, dd⟩ <;> rfl
  have h := Rep.listCase' (δ := St4) (l := fun s => s.cur)
    (g0 := fun s => match s.rows with | [] => s | r :: rs => loadStep r rs s)
    (g1 := fun x : Bool × List Bool × St4 => bitStep x.1 x.2.1 x.2.2)
    St4.rep_cur hinner rep_bitStep
  convert h using 1
  funext s
  rcases s with ⟨_ | ⟨r, rs⟩, _ | ⟨b, t⟩, k, co, out, dd⟩ <;> rfl

theorem iter_row (s : List Bool) : ∀ (rows : List (List Bool)) (k : ℕ) (acc : List ℕ)
    (out : List (List ℕ)) (dd : ℕ), tick4^[s.length] ⟨rows, s, k, acc, out, dd⟩ =
      ⟨rows, [], k + 2 * s.length, acc ++ lamFrom k s, out, dd⟩ := by
  induction s with
  | nil => intro rows k acc out dd; simp [lamFrom]
  | cons b t ih =>
    intro rows k acc out dd
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : tick4 ⟨rows, b :: t, k, acc, out, dd⟩ =
        ⟨rows, t, k + 1 + 1, acc ++ pairNums b k, out, dd⟩ := rfl
    rw [h, ih]
    simp only [St4.mk.injEq, true_and, and_true]
    refine ⟨by ring, ?_⟩
    simp only [lamFrom, pairNums, List.append_assoc]

/-- The number of steps to read all the rows and the final empty row.

Source: derived here. -/
def ticks (rs : List (List Bool)) : ℕ := (rs.map fun r => r.length + 1).sum + 1

theorem tick4_done (k acc out dd) :
    tick4 ⟨[], [], k, acc, out, dd⟩ = ⟨[], [], k, acc, out, dd⟩ := rfl

theorem run4_exact : ∀ (rs : List (List Bool)) (k : ℕ) (acc : List ℕ) (out : List (List ℕ))
    (dd : ℕ), tick4^[ticks rs] ⟨rs ++ [[]], [], k, acc, out, dd⟩ =
      ⟨[], [], 0, [], out ++ [acc] ++ rs.map (lamFrom 0), dd⟩ := by
  intro rs
  induction rs with
  | nil =>
    intro k acc out dd
    simp only [ticks, List.map_nil, List.sum_nil, List.nil_append, Nat.zero_add,
      Function.iterate_one, List.append_nil]
    rfl
  | cons r rs ih =>
    intro k acc out dd
    have ht : ticks (r :: rs) = ticks rs + (r.length + 1) := by
      simp only [ticks, List.map_cons, List.sum_cons]; omega
    rw [ht, Function.iterate_add_apply, Function.iterate_succ_apply]
    have h : tick4 ⟨(r :: rs) ++ [[]], [], k, acc, out, dd⟩ =
        ⟨rs ++ [[]], r, 0, [], out ++ [acc], dd⟩ := rfl
    rw [h, iter_row, ih]
    simp []

/-- The row machine, run for at least `ticks rs` steps from the rows `rs`, leaves the permutations
of the rows, after one empty row.

Source: derived here. -/
theorem run4 (rs : List (List Bool)) (k : ℕ) (acc : List ℕ) (out : List (List ℕ)) (dd n : ℕ)
    (hn : ticks rs ≤ n) : tick4^[n] ⟨rs ++ [[]], [], k, acc, out, dd⟩ =
      ⟨[], [], 0, [], out ++ [acc] ++ rs.map (lamFrom 0), dd⟩ := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply, run4_exact]
  exact Function.iterate_fixed rfl e

theorem tick4_orbit : ∃ q : Polynomial ℕ, ∀ b i, i ≤ (bitEncode b).length + 1 →
    (bitEncode (tick4^[i] b)).length ≤ q.eval (bitEncode b).length := by
  refine orbit_bound_weighted tick4
    (fun s => (2 * (bitEncode s.rows).length + 1) + (2 * (bitEncode s.cur).length + 1) +
      (2 * (bitEncode s.k).length + 1) + (bitEncode s.dd).length)
    (fun s => 2 * (2 * (bitEncode s.curOut).length + 1) + (2 * (bitEncode s.out).length + 1))
    2 8 4 60 0 ?_ ?_ ?_ ?_ ?_
  · intro s
    rcases s with ⟨_ | ⟨r, rs⟩, _ | ⟨b, t⟩, k, co, out, dd⟩
    · simp only [tick4, le_add_iff_nonneg_right, Nat.zero_le]
    · simp only [tick4, bitStep, length_bitEncode_cons,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      have := size_succ_le (k + 1)
      have := size_succ_le k
      omega
    · simp only [tick4, loadStep, length_bitEncode_cons, bitEncode_nil, List.length_nil,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      have : (0 : ℕ).size = 0 := rfl
      omega
    · simp only [tick4, bitStep, length_bitEncode_cons,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      have := size_succ_le (k + 1)
      have := size_succ_le k
      omega
  · intro s
    rcases s with ⟨_ | ⟨r, rs⟩, _ | ⟨b, t⟩, k, co, out, dd⟩
    · simp only [tick4]; omega
    · cases b <;>
      simp only [tick4, bitStep, pairNums, length_bitEncode_append, length_bitEncode_cons,
        bitEncode_nil, List.length_nil, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
        Bool.false_eq_true, ite_true, ite_false] <;>
      have := size_succ_le (k + 1) <;> have := size_succ_le k <;> omega
    · simp only [tick4, loadStep, length_bitEncode_append, Rep.bitEncode_singleton, length_delimit,
        bitEncode_nil, List.length_nil]
      omega
    · cases b <;>
      simp only [tick4, bitStep, pairNums, length_bitEncode_append, length_bitEncode_cons,
        bitEncode_nil, List.length_nil, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
        Bool.false_eq_true, ite_true, ite_false] <;>
      have := size_succ_le (k + 1) <;> have := size_succ_le k <;> omega
  · intro s
    rw [St4.length_enc]
    omega
  · intro s
    rw [St4.length_enc]
    omega
  · intro s
    rw [St4.length_enc]
    omega

/-- The start of the machine: the rows and a final empty row.

Source: derived here. -/
def init4 (i : List (List Bool) × ℕ) : St4 := ⟨i.1 ++ [[]], [], 0, [], [], i.2⟩

/-- The permutations, without the first empty row, and the bound.

Source: derived here. -/
def out4 (s : St4) : List (List ℕ) × ℕ := (s.out.tail, s.dd)

/-- The rows of the instance of the short-block-move problem for a closest-string instance.

Source: derived here. -/
def rowsOfInst (i : List (List Bool) × ℕ) : List (List ℕ) × ℕ := (i.1.map (lamFrom 0), i.2)

theorem rep_init4 : Rep init4 :=
  St4.rep_mk (g1 := fun i : List (List Bool) × ℕ => i.1 ++ [[]])
    (g2 := fun _ : List (List Bool) × ℕ => ([] : List Bool))
    (g3 := fun _ : List (List Bool) × ℕ => (0 : ℕ))
    (g4 := fun _ : List (List Bool) × ℕ => ([] : List ℕ))
    (g5 := fun _ : List (List Bool) × ℕ => ([] : List (List ℕ)))
    (g6 := fun i : List (List Bool) × ℕ => i.2)
    (Rep.comp (f := fun i : List (List Bool) × ℕ => i.1)
      (g := fun l : List (List Bool) => l ++ [[]]) Rep.fst (Rep.append_const _))
    (Rep.const []) (Rep.const 0) (Rep.const []) (Rep.const []) Rep.snd

theorem rep_out4 : Rep out4 :=
  Rep.pair (Rep.comp (f := fun s : St4 => s.out) (g := fun l : List (List ℕ) => l.tail)
    St4.rep_out Rep.tail) St4.rep_dd

theorem ticks_le (rs : List (List Bool)) : ticks rs ≤ (bitEncode rs).length + 1 := by
  induction rs with
  | nil => simp [ticks]
  | cons r rs ih =>
    have ht : ticks (r :: rs) = ticks rs + (r.length + 1) := by
      simp only [ticks, List.map_cons, List.sum_cons]; omega
    rw [ht, length_bitEncode_cons, length_bitEncode_listBool]
    omega

/-- The rows of the short-block-move instance are computable in polynomial time.

Source: derived here. -/
theorem isPolyTime_rowsOfInst : IsPolyTime rowsOfInst := by
  obtain ⟨q, hq⟩ := tick4_orbit
  have h := isPolyTime_fueled (init := init4) rep_init4.isPolyTime rep_tick4.isPolyTime q hq
    (out := out4) rep_out4.isPolyTime
  convert h using 1
  funext i
  show rowsOfInst i = out4 (tick4^[(bitEncode (init4 i)).length + 1] (init4 i))
  have hn : ticks i.1 ≤ (bitEncode (init4 i)).length + 1 := by
    have h1 := ticks_le i.1
    rw [St4.length_enc]
    simp only [init4, length_bitEncode_append]
    omega
  generalize (bitEncode (init4 i)).length + 1 = n at hn ⊢
  rw [show init4 i = ⟨i.1 ++ [[]], [], 0, [], [], i.2⟩ from rfl, run4 i.1 0 [] [] i.2 n hn]
  simp [out4, rowsOfInst]

end Cslib.Complexity.PermutationConsensus.ShortBlock
