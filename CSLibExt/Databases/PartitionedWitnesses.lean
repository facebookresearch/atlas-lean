/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.PositivePartitionedCNF
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fixed-length witnesses for positive partitioned 2-CNF

The framed input contains enough bits for both parts, even if all vertices are
isolated. Read the left values first and then the right values, and require every
remaining bit to be false. This fixes the witness length at the input length without
introducing any multiplicity. The counting identity below concerns all inputs, not
just those in the image of the encoder. It makes no machine running-time claim.
-/

@[expose] public section

namespace Cslib.Databases.PositivePartitionedCNF

open MetaMathlibExt.BitstringEncoding

-- Decoding cannot manufacture variables. Bound the number of blocks rather
-- than the number of entries in the rectangular matrix, which can be zero.
private lemma block_bound {x a b : List Bool} (h : undelimit x = some (a, b)) :
    a.length + b.length < x.length := by
  induction x using undelimit.induct generalizing a b with
  | case1 rest =>
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | case2 d tail ih =>
    rw [undelimit] at h
    cases res : undelimit tail with
    | none => simp [res] at h
    | some p =>
      obtain ⟨u, v⟩ := p
      have lt := ih res
      simp only [res, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.length_cons] at *
      omega
  | case3 => simp [undelimit] at h

private lemma blocks_bound (fuel : ℕ) {x : List Bool} {l : List (List Bool)}
    (h : undelimitBlocksAux fuel x = some l) : l.length ≤ fuel := by
  induction fuel generalizing x l with
  | zero => cases x <;> simp [undelimitBlocksAux] at h; simp [← h]
  | succ fuel ih =>
    cases x with
    | nil =>
      have e : ([] : List (List Bool)) = l := Option.some.inj h
      subst l
      exact Nat.zero_le _
    | cons d tail =>
      simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨p, _, rest, hr, rfl⟩ := h
      exact Nat.succ_le_succ (ih hr)

private lemma list_bound {α : Type} [MetaMathlibExt.BitstringEncoding α]
    {x : List Bool} {ys : List α} (h : bitDecode x = some ys) : ys.length ≤ x.length := by
  change (undelimitBlocks x).bind (fun blocks => blocks.mapM bitDecode) = some ys at h
  obtain ⟨blocks, hb, he⟩ := Option.bind_eq_some_iff.mp h
  rw [← (List.mapM_eq_some_iff_forall₂.mp he).length_eq]
  exact blocks_bound x.length hb

private lemma dimensions {x header : List Bool} {rows : List (List Bool)}
    (h : bitDecode x = some (header, rows)) : rows.length + header.length ≤ x.length := by
  unfold bitDecode instProd at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i a b hab
    have bound := block_bound hab
    split at h
    · rename_i u v ha hb
      have left := list_bound ha
      have right := list_bound hb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    · contradiction

variable {m n : ℕ}

private def readBits (w : List Bool) (i : Fin m ⊕ Fin n) : Bool :=
  w.getD (finSumFinEquiv i).val false

private def pad (N : ℕ) (a : Fin m ⊕ Fin n → Bool) (i : Fin N) : Bool :=
  if h : i.val < m + n then a (finSumFinEquiv.symm ⟨i.val, h⟩) else false

private lemma recover {N : ℕ} (h : m + n ≤ N) (a : Fin m ⊕ Fin n → Bool) :
    readBits (List.ofFn (pad N a)) = a := by
  funext i
  have hi := (finSumFinEquiv i).isLt
  have hN := hi.trans_le h
  rw [readBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hN)]
  simp only [List.getElem_ofFn, Option.getD_some, pad, dite_eq_left hi, Fin.eta,
    Equiv.symm_apply_apply]

private def accepts (E : Fin m → Fin n → Bool) (N : ℕ) (w : List Bool) : Bool :=
  let a : Fin m ⊕ Fin n → Bool := readBits w
  decide (Satisfies E a) && (w == List.ofFn (pad N a))

/-- Check a fixed-length witness for the framed positive partitioned 2-CNF count.
The first input is the encoding; the second lists the left and then right assignment
bits, padded with false bits to the length of the encoding. Reject malformed frames,
non-unary headers, rows of the wrong width and noncanonical witnesses. -/
def checkWitness (p : List Bool × List Bool) : Bool :=
  match bitDecode (α := List Bool × List (List Bool)) p.1 with
  | none => false
  | some (header, rows) =>
    if header.all id && rows.all (fun row => row.length == header.length) then
      let a := fun i : Fin rows.length ⊕ Fin header.length =>
        p.2.getD (finSumFinEquiv i).val false
      let w := fun i : Fin p.1.length =>
        if h : i.val < rows.length + header.length then
          a (finSumFinEquiv.symm ⟨i.val, h⟩) else false
      decide (Satisfies (fun i j => rows[i][j.val]?.getD false) a) && (p.2 == List.ofFn w)
    else false

private lemma accepts_iff (E : Fin m → Fin n → Bool) (N : ℕ) (w : Fin N → Bool) :
    accepts E N (List.ofFn w) = true ↔
      Satisfies E (readBits (List.ofFn w)) ∧
        w = pad N (readBits (m := m) (n := n) (List.ofFn w)) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.ofFn_injective.eq_iff]

private lemma count_witnesses (E : Fin m → Fin n → Bool) (N : ℕ) (h : m + n ≤ N) :
    count E = Set.ncard {w : Fin N → Bool | accepts E N (List.ofFn w) = true} := by
  have c : count E = Set.ncard {a | Satisfies E a} := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (Satisfies E)).symm
  rw [c]
  apply Set.ncard_congr (fun a _ => pad N a)
  · intro a ha
    exact (accepts_iff E N _).mpr (by rw [recover h]; exact ⟨ha, rfl⟩)
  · intro a b _ _ eq
    exact (recover h a).symm.trans ((congrArg (fun w => readBits (List.ofFn w)) eq).trans
      (recover h b))
  · intro w hw
    obtain ⟨sat, eq⟩ := (accepts_iff E N w).mp hw
    exact ⟨_, sat, eq.symm⟩

/-- On every input `x`, `countEncoded x` counts exactly the accepted Boolean witnesses
of length `x.length`, including a count of zero for malformed encodings. -/
theorem countEncoded_eq_witnesses (x : List Bool) :
    countEncoded x =
      Set.ncard {w : Fin x.length → Bool | checkWitness (x, List.ofFn w) = true} := by
  cases h : bitDecode (α := List Bool × List (List Bool)) x with
  | none => simp [countEncoded, checkWitness, h]
  | some pair =>
    obtain ⟨header, rows⟩ := pair
    by_cases valid : (header.all id && rows.all (fun row => row.length == header.length)) = true
    · simp only [countEncoded, checkWitness, h, valid, ite_true]
      exact count_witnesses _ _ (dimensions h)
    · simp [countEncoded, checkWitness, h, valid]

/-- The framed model count is bounded by the number of input-length Boolean strings. -/
theorem countEncoded_le_pow_length (x : List Bool) : countEncoded x ≤ 2 ^ x.length := by
  rw [countEncoded_eq_witnesses]
  apply le_trans (Set.ncard_le_ncard (Set.subset_univ _))
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

end Cslib.Databases.PositivePartitionedCNF
