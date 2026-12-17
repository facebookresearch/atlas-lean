/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Databases.PositivePartitionedCNF
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring

/-!
# Two encodings of positive partitioned 2-CNF

The unary format declares both dimensions and then lists the edges in row-major order.
The framed format declares just the column count and records the rows as separate blocks.
Translate in either direction without changing the count, including on malformed inputs.
The size estimates concern bit lengths, not the running time of a machine.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

/-- **Satisfying-assignment count for positive partitioned 2-CNF.**
Return the number of satisfying assignments of the encoded formula. The input is
`n₁` true bits, a false bit, `n₂` true bits, a false bit, and exactly `n₁ * n₂` adjacency
bits in row-major order. Entry `(i, j)` is true precisely when the clause `Xᵢ ∨ Yⱼ` occurs.
Assignments include all `n₁ + n₂` variables, including isolated vertices. Malformed inputs
have count zero. -/
noncomputable def positivePartitionedTwoCNFCount (input : List Bool) : ℕ :=
  match Cslib.CookLevin.readUnaryLength input with
  | none => 0
  | some (n₁, rest) =>
    match Cslib.CookLevin.readUnaryLength rest with
    | none => 0
    | some (n₂, edges) =>
      if edges.length = n₁ * n₂ then
        Set.ncard {a : (Fin n₁ → Bool) × (Fin n₂ → Bool) |
          ∀ (i : Fin n₁) (j : Fin n₂),
            edges.getD (i.val * n₂ + j.val) false = true →
              a.1 i = true ∨ a.2 j = true}
      else 0

end Cslib.Complexity.Classes

namespace Cslib.Databases.PositivePartitionedCNF

open Cslib.Complexity.Classes Cslib.CookLevin MetaMathlibExt.BitstringEncoding

variable {m n : ℕ}

/-- Write both part sizes in unary and enumerate all `m * n` entries in row-major order. -/
def encodeUnaryTable (E : Fin m → Fin n → Bool) : List Bool :=
  List.replicate m true ++ false :: (List.replicate n true ++ false ::
    List.ofFn fun k : Fin (m * n) => E (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- Convert a table with two unary dimensions to a framed count query. Send invalid
inputs to the empty string, which cannot contain the mandatory header block. -/
def unaryToFramed (x : List Bool) : List Bool :=
  match readUnaryLength x with
  | none => []
  | some (m, rest) =>
    match readUnaryLength rest with
    | none => []
    | some (n, bits) =>
      if bits.length = m * n then
        encode fun (i : Fin m) (j : Fin n) => bits.getD (i.val * n + j.val) false
      else []

/-- Convert framed rows to one flat table. A bad header or a ragged row invalidates the
whole query, just as in `countEncoded`. -/
def framedToUnary (x : List Bool) : List Bool :=
  match bitDecode (α := List Bool × List (List Bool)) x with
  | none => []
  | some (header, rows) =>
    if header.all id && rows.all (fun row => row.length == header.length) then
      encodeUnaryTable (m := rows.length) (n := header.length) fun i j => rows[i][j.val]?.getD false
    else []

private theorem table_count (E : Fin m → Fin n → Bool) :
    Set.ncard {a : (Fin m → Bool) × (Fin n → Bool) |
      ∀ i j, E i j = true → a.1 i = true ∨ a.2 j = true} = count E := by
  let e := Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Bool
  have h : count E = Set.ncard {a | Satisfies E a} := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (Satisfies E)).symm
  rw [h]
  exact Set.ncard_congr (fun a _ => e.symm a) (fun _ ha => ha)
    (fun _ _ _ _ he => e.symm.injective he) (fun a ha => ⟨e a, ha, e.symm_apply_apply a⟩)

/-- On every input, including incomplete headers and incorrect payload lengths, the framed
query has exactly the original number of satisfying assignments. -/
theorem countEncoded_unaryToFramed (x : List Bool) :
    countEncoded (unaryToFramed x) = positivePartitionedTwoCNFCount x := by
  have bad : countEncoded [] = 0 := by rfl
  unfold unaryToFramed positivePartitionedTwoCNFCount
  split
  · exact bad
  · split
    · exact bad
    · split
      · rw [countEncoded_encode]
        exact (table_count _).symm
      · exact bad

/-- Reframing a row-major table recovers the canonical encoding of the very same graph,
even when one part is empty. -/
theorem unaryToFramed_encodeUnaryTable (E : Fin m → Fin n → Bool) :
    unaryToFramed (encodeUnaryTable E) = encode E := by
  simp only [unaryToFramed, encodeUnaryTable, readUnaryLength_replicate, List.length_ofFn,
    ↓reduceIte]
  apply congrArg (encode (m := m) (n := n))
  funext i j
  have pos : i.val * n + j.val = (finProdFinEquiv (i, j)).val := by
    change i.val * n + j.val = j.val + n * i.val
    rw [Nat.mul_comm, Nat.add_comm]
  rw [pos, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact Fin.isLt _),
    List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

/-- The table count agrees with the finite graph count, including every isolated variable. -/
theorem count_encodeUnaryTable (E : Fin m → Fin n → Bool) :
    positivePartitionedTwoCNFCount (encodeUnaryTable E) = count E := by
  rw [← countEncoded_unaryToFramed, unaryToFramed_encodeUnaryTable, countEncoded_encode]

/-- Flattening preserves counts for all bitstrings, not only encodings of valid graphs. -/
theorem count_framedToUnary (x : List Bool) :
    positivePartitionedTwoCNFCount (framedToUnary x) = countEncoded x := by
  unfold framedToUnary countEncoded
  cases h : bitDecode (α := List Bool × List (List Bool)) x with
  | none => rfl
  | some p =>
    rcases p with ⟨header, rows⟩
    dsimp only
    split
    · exact count_encodeUnaryTable _
    · rfl

/-- The exact length of a flat table includes the two header terminators. -/
theorem length_encodeUnaryTable (E : Fin m → Fin n → Bool) :
    (encodeUnaryTable E).length = m + n + m * n + 2 := by
  simp only [encodeUnaryTable, List.length_append, List.length_replicate, List.length_cons,
    List.length_ofFn]
  omega

private theorem bit_length (xs : List Bool) : (bitEncode xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change (delimit [b] ++ bitEncode xs).length = _
    rw [List.length_append, length_delimit, ih, List.length_cons]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Every adjacency bit uses six bits after the two layers of framing. Each row has one
additional terminator; the unary column count also uses six bits per entry. -/
theorem length_encode_framed (E : Fin m → Fin n → Bool) :
    (encode E).length = 6 * (m * n) + m + 6 * n + 1 := by
  let rows := List.ofFn fun i => List.ofFn (E i)
  change (delimit (bitEncode (List.replicate n true)) ++
    ((rows.map bitEncode).map delimit).flatten).length = _
  rw [List.length_append, length_delimit, bit_length, List.length_replicate, List.length_flatten]
  have lengths : (((rows.map bitEncode).map delimit).map List.length) =
      List.replicate m (2 * (3 * n) + 1) := by
    simp only [rows, List.map_ofFn, Function.comp_def, length_delimit, bit_length,
      List.length_ofFn, List.ofFn_const]
  rw [lengths, List.sum_replicate, smul_eq_mul]
  ring

/-- Reframing increases the length by at most a factor of six, including on invalid input. -/
theorem length_unaryToFramed_le (x : List Bool) : (unaryToFramed x).length ≤ 6 * x.length := by
  unfold unaryToFramed
  split
  · exact Nat.zero_le _
  · rename_i m rest hm
    split
    · exact Nat.zero_le _
    · rename_i n bits hn
      split
      · rename_i h
        rw [length_encode_framed, (readUnaryLength_eq_some_iff _ _ _).mp hm,
          (readUnaryLength_eq_some_iff _ _ _).mp hn]
        simp only [List.length_append, List.length_replicate, List.length_cons, h]
        omega
      · exact Nat.zero_le _

end Cslib.Databases.PositivePartitionedCNF
