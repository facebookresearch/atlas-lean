/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Relative.ClosestLazyPatterns
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestRelativeSolver

@[expose] public section

/-! # Correctness of the lazy swap and block-interchange search order -/

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch

open Equiv Equiv.Perm

/- The exact three structural tests on a completed pattern, followed by its labeling search. -/
def goodPattern {n k : ℕ} (b : Bool) (r : ℕ) (qs : List (Perm (Fin n))) (a : Perm (Fin k)) : Bool :=
  ((List.finRange k).all fun i => decide (a i ≠ i)) && decide (executableMoveCount a ≤ r) &&
    shapeCheck b a && finitePatternSearch a r qs k (fun _ => none)

/- The size loop and depth-first enumerations never first construct a list of all permutations. -/
def lazyRelative {n : ℕ} (r : ℕ) (qs : List (Perm (Fin n)))
    (test : ∀ k, Partial k k → Bool) : Bool :=
  (qs.all fun q => decide (executableMoveCount q ≤ 2*r)) &&
    (List.range (min n (2*r)+1)).any fun k => enumSearch (test k) k (fun _ => none)

lemma lazyRelative_correct {n : ℕ} (b : Bool) (r : ℕ) (qs : List (Perm (Fin n)))
    (test : ∀ k, Partial k k → Bool)
    (hTest : ∀ k p, test k p = true ↔ ∃ a : Perm (Fin k),
      p = full a.toEmbedding ∧ goodPattern b r qs a = true) :
    lazyRelative r qs test = solveRelative b r qs := by
  have hSlots (k : ℕ) : (freeSlots (α := Fin k) (β := Fin k) (fun _ => none)).card = k := by
    simp [freeSlots]
  have hRoot (k : ℕ) : enumSearch (test k) k (fun _ => none) = true ↔
      ∃ a : Perm (Fin k), goodPattern b r qs a = true := by
    rw [enumSearch_correct (test k) (goodPattern b r qs) (hTest k) _ _ (hSlots k)]
    constructor
    · rintro ⟨a,_,ha⟩
      exact ⟨a,ha⟩
    · rintro ⟨a,ha⟩
      have hc : Compatible (fun _ : Fin k => (none : Option (Fin k))) a.toEmbedding := by
        intro _ _ h
        cases h
      exact ⟨a,hc,ha⟩
  apply Bool.eq_iff_iff.mpr
  simp only [lazyRelative,solveRelative,Bool.and_eq_true,List.any_eq_true,List.mem_range,
    Nat.lt_succ_iff,hRoot]
  constructor
  · rintro ⟨hf,⟨k,hk,a,ha⟩⟩
    refine ⟨hf,⟨⟨k,a⟩,(mem_slotPatterns_iff a).mpr ⟨hk.trans (min_le_left _ _),
      hk.trans (min_le_right _ _)⟩,?_⟩⟩
    simpa only [goodPattern,Bool.and_eq_true] using ha
  · rintro ⟨hf,⟨⟨k,a⟩,hk,ha⟩⟩
    have hb := (mem_slotPatterns_iff a).mp hk
    refine ⟨hf,⟨k,le_min hb.1 hb.2,a,?_⟩⟩
    simpa only [goodPattern,Bool.and_eq_true] using ha

/- Root count times a uniform bound for all candidate-enumeration and labeling subtrees. -/
lemma lazyRelative_nodes_le (n d r : ℕ) (hr : r ≤ 2 * d) :
    (min n (2*r)+1) * ((2*r)*(2*r)+1)^(2*r) * (8*r^2+1)^(2*r) ≤ (d+2)^(64*(d+1)) := by
  have hK : 2*r ≤ 4*d := by omega
  have h1 : min n (2*r)+1 ≤ 4*d+1 := Nat.succ_le_succ ((min_le_right _ _).trans hK)
  have h2 : (2*r)*(2*r)+1 ≤ (4*d)^2+1 := by
    rw [pow_two]
    exact Nat.succ_le_succ (Nat.mul_le_mul hK hK)
  have h3 : 8*r^2+1 ≤ 32*d^2+1 := by
    calc
      _ ≤ 8*(2*d)^2+1 := Nat.succ_le_succ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hr 2))
      _ = _ := by ring
  have h₂ := (Nat.pow_le_pow_left h2 (2*r)).trans (Nat.pow_le_pow_right (by omega) hK)
  have h₃ := (Nat.pow_le_pow_left h3 (2*r)).trans (Nat.pow_le_pow_right (by omega) hK)
  exact (Nat.mul_le_mul (Nat.mul_le_mul h1 h₂) h₃).trans (enum_total_bound d)

end Cslib.Complexity.PermutationConsensus.ClosestSearch
