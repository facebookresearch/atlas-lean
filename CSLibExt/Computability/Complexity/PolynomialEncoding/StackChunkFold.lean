/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackOutputFold
public import Mathlib.Data.List.FinRange

/-!
# Emit and compose bounded chunks in reverse row order

A checked row prepends a known chunk and preserves every other field. A
second fold can use the first as its row program, emitting the whole chunk
for one coordinate before advancing the other coordinate.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **The chunks already prepended in a physical prefix of rows.**

Source: derived here. -/
def chunkPrefix {n : ℕ} (chunks : Fin n → List Bool) (i : ℕ) : List Bool :=
  ((List.finRange n).take i).reverse.flatMap chunks

private theorem chunkPrefix_succ {n : ℕ} (chunks : Fin n → List Bool) (i : Fin n) :
    chunkPrefix chunks (i.val + 1) = chunks i ++ chunkPrefix chunks i.val := by
  have h : i.val < (List.finRange n).length := by
    simpa only [List.length_finRange] using i.isLt
  have hGet : (List.finRange n)[i.val] = i := by
    rw [List.getElem_finRange]
    exact Fin.ext rfl
  unfold chunkPrefix
  rw [List.take_succ_eq_append_getElem h, List.reverse_append, List.reverse_singleton, hGet]
  rfl

/-- **Actual physical fold of rows that prepend specified chunks.** Chunks may be empty or
have different lengths. The time bound of the row machine, not a numeric payload, is charged.

Source: derived here. -/
theorem foldChunks_run (k : Fin 6 ↪ K) (row : Program K Unit) (S : Store K)
    (n perRow : ℕ) (chunks : Fin n → List Bool) (h0 : (S (k 0)).length = n)
    (he : ∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 4 → S (k i) = [])
    (hRows : ∀ i : Fin n,
      let T := outputFoldStore k S i.val (chunkPrefix chunks i.val ++ S (k 5))
      Works row perRow T (some ((), update T (k 5) (chunks i ++ T (k 5))))) :
    Works (foldKeepingFuel k row) (outputFoldCost n perRow) S
      (some ((), update S (k 5) ((List.finRange n).reverse.flatMap chunks ++ S (k 5)))) := by
  let word (i : ℕ) := chunkPrefix chunks i ++ S (k 5)
  have hRow (i : ℕ) (hi : i < n) : Works row perRow (outputFoldStore k S i (word i))
      (some ((), update (outputFoldStore k S i (word i)) (k 5) (word (i + 1)))) := by
    let j : Fin n := ⟨i, hi⟩
    let T := outputFoldStore k S i (word i)
    have hT : T (k 5) = word i := update_self _ _ _
    have hw : word (i + 1) = chunks j ++ word i := by
      change chunkPrefix chunks (j.val + 1) ++ S (k 5) = _
      rw [chunkPrefix_succ chunks j, List.append_assoc]
    have H := hRows j
    change Works row perRow T (some ((), update T (k 5) (chunks j ++ T (k 5)))) at H
    rw [hT, ← hw] at H
    exact H
  have H := foldKeepingFuel_run k row S n perRow word h0 he (show word 0 = S (k 5) from rfl) hRow
  have hw : word n = (List.finRange n).reverse.flatMap chunks ++ S (k 5) := by
    unfold word chunkPrefix
    rw [List.take_of_length_le (by rw [List.length_finRange])]
  rwa [hw] at H

/-- **Nest two physical folds, keeping the two original fuel words.**

Source: derived here. -/
noncomputable def foldChunkSquare (a b : Fin 6 ↪ K) (row : Program K Unit) : Program K Unit :=
  foldKeepingFuel a (foldKeepingFuel b row)

-- A complete inner-fold chunk in the outer iteration.
def squareOuterChunk {n : ℕ} (chunks : Fin n → Fin n → List Bool) (u : Fin n) : List Bool :=
  (List.finRange n).reverse.flatMap (chunks u)

/-- **Actual bounded nested output fold over every ordered pair.** An enclosing caller
supplies the two prepared loop layouts and the checked row's store contract at each pair.

Source: derived here. -/
theorem foldChunkSquare_run (a b : Fin 6 ↪ K) (row : Program K Unit) (S : Store K)
    (n perRow : ℕ) (chunks : Fin n → Fin n → List Bool) (hOut : a 5 = b 5)
    (h0 : (S (a 0)).length = n)
    (he : ∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 4 → S (a i) = [])
    (hInner : ∀ u : Fin n,
      let T := outputFoldStore a S u.val (chunkPrefix (squareOuterChunk chunks) u.val ++ S (a 5))
      (T (b 0)).length = n ∧ (∀ i : Fin 6, 1 ≤ i.val → i.val ≤ 4 → T (b i) = []) ∧
        ∀ v : Fin n,
          let U := outputFoldStore b T v.val (chunkPrefix (chunks u) v.val ++ T (b 5))
          Works row perRow U (some ((), update U (b 5) (chunks u v ++ U (b 5))))) :
    Works (foldChunkSquare a b row) (outputFoldCost n (outputFoldCost n perRow)) S
      (some ((), update S (a 5)
        ((List.finRange n).reverse.flatMap (squareOuterChunk chunks) ++ S (a 5)))) := by
  apply foldChunks_run a (foldKeepingFuel b row) S n (outputFoldCost n perRow)
    (squareOuterChunk chunks) h0 he
  intro u
  obtain ⟨hCount, hEmpty, hRows⟩ := hInner u
  let T := outputFoldStore a S u.val (chunkPrefix (squareOuterChunk chunks) u.val ++ S (a 5))
  have h := foldChunks_run b row T n perRow (chunks u) hCount hEmpty hRows
  rw [← hOut] at h
  exact h

end Cslib.Complexity.PolynomialEncoding.StackWords
