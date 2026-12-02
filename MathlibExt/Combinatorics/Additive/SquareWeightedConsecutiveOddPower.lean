/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import all MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
import MathlibExt.NumberTheory.QuadraticResidueWeightedZeroSumConstants

/-! # Consecutive zero sums with nonzero square weights at odd prime powers -/

namespace MetaMathlibExt

/-- **Consecutive square-weighted constant of an odd prime to an odd power is at most three.**
For every odd prime $p$ and every odd natural number $r$, the consecutive $S(p^r)$-weighted
zero-sum constant satisfies $C_{S(p^r)} \le 3$, where $S(p^r)$ is the set of nonzero squares of
$\mathbb{Z}/p^r\mathbb{Z}$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 21. -/
public theorem weightedConsecutiveConstant_squareSet_oddPrimePower_le_three
    (p r : ℕ) (hp : p.Prime) (hpOdd : Odd p) (hrOdd : Odd r) :
    weightedConsecutiveConstant (p ^ r) (squareSet (p ^ r)) ≤ 3 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    obtain ⟨j, hj⟩ := hpOdd
    omega
  apply Nat.sInf_le
  refine mem_weightedConsecutiveDefiningSet.mpr ⟨by decide, fun S => ?_⟩
  let red (i : Fin 3) : ZMod p := ZMod.cast (S i)
  obtain ⟨s, t, hst, a, ha, hz⟩ :=
    (quadratic_residue_weighted_zero_sum_constants p hp hp2).1.1.2 red
  have hb (i : Fin 3) (hi : i ∈ Finset.Icc s t) : a i ∈ squareSet p := by
    obtain ⟨y, hy, he⟩ := ha i hi
    exact ⟨he ▸ pow_ne_zero _ hy.ne_zero, y, he.symm⟩
  obtain ⟨w, hw, hwSum⟩ := liftWeightsOnFinset
    (squareWeightedZeroSum_of_reduction_oddPower p r _ hp.two_le hrOdd) (Finset.Icc s t) hb hz
  exact hasConsecutiveWeightedZeroSumSubseq_iff.mpr ⟨s, t, hst, w, hw, hwSum⟩

end MetaMathlibExt
