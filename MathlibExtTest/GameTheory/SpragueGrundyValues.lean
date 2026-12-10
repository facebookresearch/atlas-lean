/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SpragueGrundyValues

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

-- A game equivalent to `*2` is equivalent to no other Nim heap; in particular `*2` and `*3` are
-- not equivalent.
example : ¬ Equiv (nimHeap 2) (nimHeap 3) := fun h =>
  absurd ((equiv_nimHeap_iff_eq_of_equiv_nimHeap (fun _ => Iff.rfl : Equiv (nimHeap 2) (nimHeap 2))
    3).mp h) (by decide)

-- In the Nim heap of size three, the empty position is the only one equivalent to `*0`: it has no
-- move, and every other position has a move to it. A move from `p` goes to any `q < p`.
example (j : Fin 4) : Equiv { nimHeap 3 with start := j } (nimHeap 0) ↔ j = 0 := by
  have hdec : ∀ p : Fin 4, p = 0 ↔ ∀ q ∈ Finset.univ.filter (fun i : Fin 4 => i.val < p.val),
      q ≠ 0 := by decide
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (nimHeap 3) 0 Set.univ {p : Fin 4 | p = 0}
    (fun _ _ _ _ => Set.mem_univ _) (fun p _ => ?_) (Set.mem_univ j)
  change @Eq (Fin 4) p 0 ↔ (∀ m < 0, ¬ Equiv { nimHeap 3 with start := p } (nimHeap m)) ∧
    ∀ q ∈ Finset.univ.filter (fun i : Fin 4 => i.val < p.val), q ≠ 0
  exact (hdec p).trans ⟨fun h => ⟨fun m hm => absurd hm (Nat.not_lt_zero m), h⟩, fun h => h.2⟩

-- The same lemma with `k = 1`, using the case `k = 0`: in the Nim heap of size three, the
-- position `1` is the only one equivalent to `*1`.
example (j : Fin 4) : Equiv { nimHeap 3 with start := j } (nimHeap 1) ↔ j = 1 := by
  have hzero (p : Fin 4) : Equiv { nimHeap 3 with start := p } (nimHeap 0) ↔ p = 0 := by
    have hdec : ∀ p : Fin 4, p = 0 ↔ ∀ q ∈ Finset.univ.filter (fun i : Fin 4 => i.val < p.val),
        q ≠ 0 := by decide
    refine equiv_nimHeap_iff_mem_of_forall_mem_iff (nimHeap 3) 0 Set.univ {p : Fin 4 | p = 0}
      (fun _ _ _ _ => Set.mem_univ _) (fun p _ => ?_) (Set.mem_univ p)
    change @Eq (Fin 4) p 0 ↔ (∀ m < 0, ¬ Equiv { nimHeap 3 with start := p } (nimHeap m)) ∧
      ∀ q ∈ Finset.univ.filter (fun i : Fin 4 => i.val < p.val), q ≠ 0
    exact (hdec p).trans ⟨fun h => ⟨fun m hm => absurd hm (Nat.not_lt_zero m), h⟩, fun h => h.2⟩
  have hdec : ∀ p : Fin 4, p = 1 ↔ p ≠ 0 ∧
      ∀ q ∈ Finset.univ.filter (fun i : Fin 4 => i.val < p.val), q ≠ 1 := by decide
  refine equiv_nimHeap_iff_mem_of_forall_mem_iff (nimHeap 3) 1 Set.univ {p : Fin 4 | p = 1}
    (fun _ _ _ _ => Set.mem_univ _) (fun p _ => ?_) (Set.mem_univ j)
  change @Eq (Fin 4) p 1 ↔ (∀ m < 1, ¬ Equiv { nimHeap 3 with start := p } (nimHeap m)) ∧
    ∀ q ∈ Finset.univ.filter (fun i : Fin 4 => i.val < p.val), q ≠ 1
  rw [hdec p]
  refine and_congr ⟨fun h m hm => ?_, fun h => ?_⟩ Iff.rfl
  · rw [Nat.lt_one_iff.mp hm]
    exact (hzero p).not.mpr h
  · exact (hzero p).not.mp (h 0 Nat.one_pos)
