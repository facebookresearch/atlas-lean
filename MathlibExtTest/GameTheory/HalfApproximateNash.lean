/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.HalfApproximateNash

/-! # Tests for the 1/2-approximate Nash equilibrium with supports of size two and one

* In matching pennies with payoffs `0` and `1`, starting from the first row, the pair of the
  theorem is a `1/2`-approximate Nash equilibrium.
* Every game with payoffs in `[0, 1]` on `Fin 3 × Fin 4` has a `1/2`-approximate Nash equilibrium
  whose row strategy uses at most two rows.
-/

namespace MathlibExtTest.GameTheory.HalfApproximateNash

open Convexity
open MathlibExt.GameTheory
open MathlibExt.GameTheory.HalfApproximateNash

-- Matching pennies with payoffs `0` and `1`: the row player wants to match, the column player to
-- mismatch.
private def A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
private def B : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1

private theorem A_mem (i j : Fin 2) : A i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold A; split_ifs <;> norm_num

private theorem B_mem (i j : Fin 2) : B i j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold B; split_ifs <;> norm_num

-- From the first row, the column player's best response is the second column, and the row
-- player's best response to it is the second row.
example : IsAdditiveApproxBimatrixNash (1 / 2) A B
    (StdSimplex.duple 0 1 (s := (1 / 2 : ℝ)) (t := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num))
    (StdSimplex.single 1) :=
  (isAdditiveApproxBimatrixNash_half A B A_mem B_mem).1 0 1 1
    (fun j => by fin_cases j <;> simp [B]) (fun i => by fin_cases i <;> simp [A])

-- Games on `Fin 3 × Fin 4`.
example (A B : Fin 3 → Fin 4 → ℝ) (hA : ∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, B i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (x : StdSimplex ℝ (Fin 3)) (y : StdSimplex ℝ (Fin 4)),
      IsAdditiveApproxBimatrixNash (1 / 2) A B x y ∧ x.weights.support.card ≤ 2 :=
  let ⟨x, y, h, hx, _⟩ := (isAdditiveApproxBimatrixNash_half A B hA hB).2 ⟨0⟩ ⟨0⟩
  ⟨x, y, h, hx⟩

end MathlibExtTest.GameTheory.HalfApproximateNash
