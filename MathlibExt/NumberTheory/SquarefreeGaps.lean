/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Arbitrarily long gaps in the squarefree integers

## References

* A. Hildebrand, *Introduction to Analytic Number Theory*, Math 531, exercise 2.20(ii).
-/

namespace Nat
open Finset

/-- **Squarefree-free intervals beyond every cutoff.** For every length $L$ and lower bound
$B$, some $M\ge B$ has no squarefree integer in $[M,M+L)$.

Source: posed as an exercise in A. Hildebrand, *Introduction to Analytic Number Theory*, Math 531
lecture notes, version 2013.01.07, exercise 2.20(ii), p. 79; the proof is derived here. -/
public theorem exists_interval_not_squarefree (L B : ℕ) :
    ∃ M ≥ B, ∀ i < L, ¬ Squarefree (M + i) := by
  let p := Nat.nth Nat.Prime
  have hp (i : ℕ) : (p i).Prime := nth_mem_of_infinite infinite_setOfPred_prime i
  let P := ∏ i ∈ range L, p i ^ 2
  have hP : 0 < P := prod_pos fun i _ => pow_pos (hp i).pos _
  let W := (L+1)*P
  have hW : L ≤ W := by dsimp [W]; nlinarith
  let c := chineseRemainderOfFinset (fun i => W-i) (fun i => p i ^ 2) (range L)
    (fun i _ => pow_ne_zero _ (hp i).ne_zero) (fun i _ j _ hij =>
      coprime_pow_primes 2 2 (hp i) (hp j)
        (fun e => hij ((nth_injective infinite_setOfPred_prime) e)))
  refine ⟨c.val+B*P, by nlinarith, fun i hi hsf => ?_⟩
  have hd : p i ^ 2 ∣ P := dvd_prod_of_mem (fun j => p j ^ 2) (mem_range.mpr hi)
  have hw : p i ^ 2 ∣ W := hd.trans (dvd_mul_left P (L+1))
  have hmod := (c.property i (mem_range.mpr hi)).add_right i
  rw [Nat.sub_add_cancel (hi.le.trans hW)] at hmod
  have hdiv := Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hw))
  have hall : p i ^ 2 ∣ c.val + B*P + i := by
    rw [show c.val + B*P + i = (c.val+i) + B*P by omega]
    exact dvd_add hdiv (hd.trans (dvd_mul_left P B))
  exact (Nat.prime_iff.mp (hp i)).not_isUnit (hsf _ (by simpa [sq] using hall))

/-- **Unbounded gaps between consecutive squarefree integers.** For each $L$ there is an index
$i$ such that the $(i+1)$st and $i$th entries of the increasing zero-based squarefree
enumeration differ by at least $L$.

Source: posed as an exercise in A. Hildebrand, *Introduction to Analytic Number Theory*, Math 531
lecture notes, version 2013.01.07, exercise 2.20(ii), p. 79; the gap formulation and its proof
are derived here. -/
public theorem exists_squarefree_gap_ge (L : ℕ) :
    ∃ i, L ≤ nth Squarefree (i+1) - nth Squarefree i := by
  classical
  have hsub : Set.ofPred Nat.Prime ⊆ Set.ofPred (Squarefree : ℕ → Prop) := by
    intro n hn
    exact (show Nat.Prime n from hn).prime.squarefree
  have hInf := Set.Infinite.mono hsub infinite_setOfPred_prime
  obtain ⟨M, hM, hg⟩ := exists_interval_not_squarefree L 2
  let j := count Squarefree M
  have hpos : 0 < j := by
    rw [show 0 < j ↔ nth Squarefree 0 < M from (lt_nth_iff_count_lt hInf)]
    have hfirst : nth Squarefree 0 ≤ 1 := by
      rw [← nth_count (squarefree_one : Squarefree (1 : ℕ))]
      exact (nth_monotone hInf) (Nat.zero_le _)
    omega
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlo : nth Squarefree i < M := (lt_nth_iff_count_lt hInf).mp (by omega : i < j)
  have hhi : M ≤ nth Squarefree (i+1) := by
    change M ≤ nth Squarefree i.succ
    rw [← hi]; exact le_nth_count hInf M
  have hsq := nth_mem_of_infinite hInf (i+1)
  refine ⟨i, ?_⟩
  by_contra! h
  exact hg (nth Squarefree (i+1)-M) (by omega) (by simpa [Nat.add_sub_of_le hhi] using hsq)

end Nat
