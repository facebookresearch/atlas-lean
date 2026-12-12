/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.ApproximateRank

/-!
# Approximate rank communication bounds

Tests compare parities of five-bit inputs with two independent Boolean coins and error `1/4`,
and a uniform randomized lower bound for inner product at error `1/8` on positive input lengths.
-/

namespace MathlibExtTest.TheoryOfComputation.ApproximateRank

open MathlibExt.Computability.CommunicationComplexity

private def parity (x : Fin 5 → Bool) : Bool :=
  (List.ofFn x).foldl Bool.xor false

private def equalityRun (flip : Bool) :
    Protocol ((Fin 5 → Bool) × Bool) ((Fin 5 → Bool) × Bool) :=
  .alice (fun r => parity r.1)
    (.bob (fun r => parity r.1) (.output (!flip)) (.output flip))
    (.bob (fun r => parity r.1) (.output flip) (.output (!flip)))

private def noisyEquality : Protocol ((Fin 5 → Bool) × Bool) ((Fin 5 → Bool) × Bool) :=
  .alice Prod.snd (equalityRun false)
    (.bob Prod.snd (equalityRun false) (equalityRun true))

example : noisyEquality.depth = 4 := by
  norm_num [noisyEquality, equalityRun, Protocol.depth]

private theorem noisy_error (x y : Fin 5 → Bool) :
    privateErrorProb noisyEquality (fun x y => decide (parity x = parity y)) x y =
    1 / 4 := by
  classical
  cases hx : parity x <;> cases hy : parity y <;>
    norm_num [privateErrorProb, noisyEquality, equalityRun, Protocol.eval, hx, hy] <;> decide

example :
    (approxRank (fun x y : Fin 5 → Bool =>
      if parity x = parity y then (-1 : ℝ) else 1) (1 / 2) : ℝ) ≤ 16 := by
  have he (x y : Fin 5 → Bool) :
      (privateErrorProb noisyEquality (fun x y => decide (parity x = parity y)) x y : ℝ) ≤
        1 / 4 := by
    rw [noisy_error]
    norm_num
  have h := ApproxRankWanted.approxRank_of_private_coins.1
    (fun x y : Fin 5 → Bool => decide (parity x = parity y))
    (fun x y => if parity x = parity y then (-1 : ℝ) else 1)
    (by intros; simp) 4 (1 / 4) (by norm_num) (by norm_num)
    Bool Bool noisyEquality (by norm_num [noisyEquality, equalityRun, Protocol.depth]) he
  convert h using 1 <;> norm_num

private def innerProduct (n : ℕ) (x y : Fin n → Bool) : Bool :=
  (List.ofFn fun i => x i && y i).foldl Bool.xor false

example : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
    Real.logb 2 (approxRank (fun x y : Fin n → Bool =>
      if innerProduct n x y then (-1 : ℝ) else 1) (1 / 2)) -
      Real.logb 2 ((n : ℝ) * 64) - C ≤ (randComplexity (innerProduct n) (1 / 8) : ℝ) := by
  obtain ⟨C, hC⟩ := ApproxRankWanted.approxRank_of_private_coins.2
  refine ⟨C, fun n hn => ?_⟩
  have h := hC n hn (1 / 8) (by norm_num) (by norm_num) (innerProduct n)
    (fun x y => if innerProduct n x y then (-1 : ℝ) else 1) (fun _ _ => rfl)
  convert h using 1; norm_num [div_eq_mul_inv]

end MathlibExtTest.TheoryOfComputation.ApproximateRank
