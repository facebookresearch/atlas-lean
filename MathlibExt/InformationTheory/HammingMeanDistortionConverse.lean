/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.HammingBall
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A finite-block converse for mean Hamming distortion -/

namespace InformationTheory

open scoped BigOperators

-- An integer loss pays one unit for each threshold strictly below it.
-- Keeping only the first R thresholds also works when R exceeds the loss.
private theorem truncated_tail_count {W : Type*} [Fintype W] (d : W → ℕ) (R : ℕ) :
    (∑ t ∈ Finset.range R, (Finset.univ.filter fun x : W => t < d x).card) ≤
      ∑ x, d x := by
  classical
  calc
    _ = ∑ t ∈ Finset.range R, ∑ x : W, if t < d x then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      simp [Finset.sum_boole]
    _ = ∑ x : W, ∑ t ∈ Finset.range R, if t < d x then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ x, d x := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_boole]
      have hsub : (Finset.range R).filter (fun t => t < d x) ⊆ Finset.range (d x) := by
        intro t ht
        exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
      simpa using Finset.card_le_card hsub

/-- **A code with mean Hamming distance at most one needs at least `2^n/(n+2)` messages.**
For a uniform `n`-bit source, let `d x` be the total number of mismatches after encoding and
decoding `x`. At radius `t`, at most `M * V t` words can have loss at most `t`, where `V t` is
the size of one closed binary Hamming ball. Summing the resulting tail lower bounds yields a
lower bound on total loss. The contribution of a radius is $\max\{2^n-MV(t),0\}$.
Taking radii zero and one gives the message bound.
No assumption is made that each individual loss is at most one.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.15(a), p. 548, asks for compression at expected total
Hamming loss at most one and for its optimality. The finite-block tail-sum converse and
message lower bound are proved here; a general code construction is not asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hamming_mean_distortion_converse {n M : ℕ}
    (f : (Fin n → Bool) → Fin M) (g : Fin M → Fin n → Bool) :
    let V := fun t : ℕ => ∑ j ∈ Finset.range (t + 1), n.choose j
    let N := 2 ^ n
    let d := fun x : Fin n → Bool => hammingDist (g (f x)) x
    let total := ∑ x : Fin n → Bool, d x
    (∀ t, N - M * V t ≤ (Finset.univ.filter fun x : Fin n → Bool => t < d x).card) ∧
      (∀ R, (∑ t ∈ Finset.range R, (N - M * V t)) ≤ total) ∧
      (total ≤ N → N ≤ M * (n + 2)) := by
  classical
  intro V N d total
  have hN : Fintype.card (Fin n → Bool) = N := by simp [N]
  have hvolume (j : Fin M) (t : ℕ) : (Hamming.ball (g j) t).card = V t := by
    simp [V, Hamming.card_ball]
  have tail (t : ℕ) :
      N - M * V t ≤ (Finset.univ.filter fun x : Fin n → Bool => t < d x).card := by
    let good := Finset.univ.filter fun x : Fin n → Bool => d x ≤ t
    let balls := Finset.univ.biUnion fun j : Fin M => Hamming.ball (g j) t
    have hsub : good ⊆ balls := by
      intro x hx
      apply Finset.mem_biUnion.mpr
      refine ⟨f x, Finset.mem_univ _, Hamming.mem_ball.mpr ?_⟩
      exact (Finset.mem_filter.mp hx).2
    have hgood : good.card ≤ M * V t := by
      calc
        good.card ≤ balls.card := Finset.card_le_card hsub
        _ ≤ ∑ j : Fin M, (Hamming.ball (g j) t).card := Finset.card_biUnion_le
        _ = M * V t := by simp [hvolume]
    have hcompl :
        (Finset.univ.filter fun x : Fin n → Bool => t < d x) = goodᶜ := by
      ext x
      simp [good, not_le]
    rw [hcompl, Finset.card_compl, hN]
    omega
  have layers (R : ℕ) : (∑ t ∈ Finset.range R, (N - M * V t)) ≤ total :=
    (Finset.sum_le_sum (fun t _ => tail t)).trans (truncated_tail_count d R)
  refine ⟨tail, layers, ?_⟩
  intro hmean
  have hV0 : V 0 = 1 := by simp [V]
  have hV1 : V 1 = n + 1 := by simp [V, Finset.sum_range_succ, Nat.add_comm]
  have htwo : N - M + (N - M * (n + 1)) ≤ total := by
    simpa [Finset.sum_range_succ, hV0, hV1] using layers 2
  have hbudget := htwo.trans hmean
  rw [Nat.mul_add, Nat.mul_one] at hbudget
  rw [Nat.mul_add, Nat.mul_two]
  omega

end InformationTheory
