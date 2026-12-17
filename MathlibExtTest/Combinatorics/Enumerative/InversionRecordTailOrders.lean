/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Combinatorics.Enumerative.InversionRecordTailOrders
import all MathlibExt.Combinatorics.Enumerative.InversionSequenceWilf201210
import Mathlib.Data.Fintype.Pi

/-! # Multiplicity refinement and a finite count of the three classes -/

open MetaMathlibExt MetaMathlibExt.RecordTailOrder
open MetaMathlibExt.invSeq_wilf_010_100_101_120_201_210

-- The correspondence restricts to every prescribed digit histogram, not just total size.
example (s t : OrderMode) (n : ℕ) (h : ℕ → ℕ) :
    Nat.card {w : Words (Legal s) n // ∀ a, w.val.count a = h a} =
      Nat.card {w : Words (Legal t) n // ∀ a, w.val.count a = h a} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (wordEquiv s t n)
  intro w
  have perm := (transform t ((legal_word ..).mp w.property.1).2 w.property.2.1).1
  exact forall_congr' fun a ↦ by change (_ = _) ↔ ((normalize t w.val).count a = _); rw [perm.count_eq]

private abbrev Tuple (n : ℕ) := (i : Fin n) → Fin (i.val + 1)
private def accepted {n : ℕ} (w : Tuple n) := ∀ i j k : Fin n, i < j → j < k →
  Legal .decreasing (w i).val (w j).val (w k).val

private instance {n : ℕ} (w : Tuple n) : Decidable (accepted w) := by
  unfold accepted Legal Rule; infer_instance

private lemma finite_count (n : ℕ) : invSeqAvoidCount (forbidden .decreasing) n =
    (Finset.univ.filter (fun w : Tuple n ↦ accepted w)).card := by
  have iff' (e : Fin n → ℕ) : (∀ p ∈ forbidden .decreasing, ¬ InvSeqContainsPattern e p) ↔
      ∀ i j k : Fin n, i < j → j < k → Legal .decreasing (e i) (e j) (e k) := by
    constructor
    · intro h i j k hij hjk
      apply (legal_iff ..).mpr; intro p hp hs
      exact h p hp ((invSeqContainsPattern_iff_exists_indices e p).mpr ⟨i, j, k, hij, hjk, hs⟩)
    · intro h p hp hc
      obtain ⟨i, j, k, hij, hjk, hs⟩ := (invSeqContainsPattern_iff_exists_indices e p).mp hc
      exact (legal_iff ..).mp (h i j k hij hjk) p hp hs
  let equiv : {e : Fin n → ℕ // (∀ i, e i ≤ i) ∧ ∀ p ∈ forbidden .decreasing,
      ¬ InvSeqContainsPattern e p} ≃ {w : Tuple n // accepted w} := {
    toFun e := ⟨fun i ↦ ⟨e.val i, Nat.lt_succ_of_le (e.property.1 i)⟩, (iff' _).mp e.property.2⟩
    invFun w := ⟨fun i ↦ (w.val i).val, fun i ↦ Nat.le_of_lt_succ (w.val i).isLt,
      (iff' _).mpr w.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Nat.card_congr equiv).trans (Nat.card_eq_fintype_card.trans (Fintype.card_subtype _))

-- Enumerate the 120 bounded tuples only in the first class; the theorem transports the answer.
example : invSeqAvoidCount (forbidden .decreasing) 5 = 27 ∧
    invSeqAvoidCount (forbidden .front) 5 = 27 ∧ invSeqAvoidCount (forbidden .increasing) 5 = 27 := by
  have h : invSeqAvoidCount (forbidden .decreasing) 5 = 27 := by rw [finite_count]; decide
  obtain ⟨ab, bc⟩ := invSeq_wilf_000_010_120_five_class
  exact ⟨h, (congrFun ab 5).symm.trans h, (congrFun bc 5).symm.trans ((congrFun ab 5).symm.trans h)⟩
