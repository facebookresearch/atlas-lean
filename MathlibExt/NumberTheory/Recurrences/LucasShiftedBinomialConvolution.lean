/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition

/-!
# Lucas convolution with shifted binomial weights

Binomial symmetry changes the shifted index `n + k` to `n - k`. The two weights then swap
under reflection, so the Lucas addition formula evaluates the sum of each reflected pair.
Vandermonde's identity evaluates the sum of the weights.
-/

namespace MetaMathlibExt

open Finset
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted
  (sum_symm_mul_lucasU_eq_sum_mul_lucasV_mul_lucasU)

set_option backward.proofsInPublic true in
/-- **Convolution of U and V with shifted binomial weights.** Let $p$ be an integer and let $U$ and
$V$ be the Lucas sequences $U(p, -1)$ and $V(p, -1)$, so that $U_0 = 0$, $U_1 = 1$, $V_0 = 2$,
$V_1 = p$, and both satisfy $X_{j+2} = p X_{j+1} + X_j$. Then for every natural number $n$
$$\sum_{k=0}^{n} \binom{2n}{k} \binom{2n}{n+k} U_k V_{n-k} = \binom{4n}{n} U_n.$$

Source: John M. Campbell and Emrah Kılıç, *Binomial Sums Involving Second-Order Linearly Recurrent
Sequences*, The Fibonacci Quarterly 62 (2024), Article 62-1/campbell10202023, Proposition 2.6. -/
public theorem lucasU_lucasV_sum_choose_two_n (p : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((2 * n).choose k * (2 * n).choose (n + k) : ℤ) *
          lucasU ⟨p, -1, by decide⟩ k * lucasV ⟨p, -1, by decide⟩ (n - k) =
      ((4 * n).choose n : ℤ) * lucasU ⟨p, -1, by decide⟩ n := by
  let P : LucasSequenceParams := ⟨p, -1, by decide⟩
  have hweights : ∑ k ∈ range (n + 1), (2 * n).choose k * (2 * n).choose (n - k) =
      (4 * n).choose n := by
    rw [show 4 * n = 2 * n + 2 * n by omega, Nat.add_choose_eq,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsymm : (∑ k ∈ range (n + 1), ((2 * n).choose k * (2 * n).choose (n - k) : ℝ)) *
        (lucasU P n : ℝ) =
      ∑ k ∈ range (n + 1), ((2 * n).choose k * (2 * n).choose (n - k) : ℝ) *
        (lucasV P k : ℝ) * (lucasU P (n - k) : ℝ) := by
    simpa only [one_mul, mul_zero, add_zero] using
      sum_symm_mul_lucasU_eq_sum_mul_lucasV_mul_lucasU P
        (fun i j => ((2 * n).choose j * (2 * n).choose i : ℝ))
        (fun i j => mul_comm ((2 * n).choose j : ℝ) ((2 * n).choose i)) 1 0 n
  apply Int.cast_injective (α := ℝ)
  rw [← hweights]
  push_cast
  rw [hsymm, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hkn := mem_range_succ_iff.mp hk
  have hchoose := Nat.choose_symm (show n + (n - k) ≤ 2 * n by omega)
  rw [show 2 * n - (n + (n - k)) = k by omega] at hchoose
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, ← hchoose]
  ring

end MetaMathlibExt
