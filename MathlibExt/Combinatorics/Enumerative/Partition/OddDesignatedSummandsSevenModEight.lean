/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummands
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountFourDissection
-- Share the Euler units and the lifting lemma from the 64n+56 case.
import all MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsOddDesignatedSummandsCountSixtyFourMulAddFiftySix
import Mathlib.Tactic.Ring

/-! # Odd designated-summand partitions of integers congruent to seven modulo eight

The four-dissection gives a series for the indices $4n+3$. Modulo eight it is a series in
$q^2$, so its odd-indexed coefficients vanish. This is the argument of
[Sellers, Theorem 9, p. 10](https://math.colgate.edu/~integers/y16/y16.pdf#page=10).
-/

namespace MetaMathlibExt

open PowerSeries
local notation "S" => (ZMod 8)⟦X⟧
local notation "σ" => expand 2 two_ne_zero (R := ZMod 8)

private lemma fourThreeSeries : counts 4 3 = σ (4 * (e 1 : S) ^ 6 * (e 3 : S)) := by
  let D : S := (e 1 : S) ^ 4 * (e 3 : S) ^ 2
  have base : D * counts 4 3 = 4 * (e 4 : S) ^ 4 * (e 6 : S) ^ 2 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 8)))
      oddDesignatedSummandsCount_four_dissection.2.2.2
    simpa only [D, counts, e_val 1 (by decide), e_val 3 (by decide), e_val 4 (by decide),
      e_val 6 (by decide), map_mul, map_pow, map_ofNat] using h
  let red := reduction 2 (by decide)
  have sq (k : ℕ) (hk : 0 < k) : red (e k : S) ^ 2 = red (e (2 * k) : S) := by
    exact congrArg (fun u : (ZMod 2)⟦X⟧ˣ ↦ (u : (ZMod 2)⟦X⟧)) (e_two k hk)
  have swap : 4 * (D * (e 2 : S) ^ 6 * (e 6 : S)) = 4 * ((e 4 : S) ^ 4 * (e 6 : S) ^ 2) := by
    apply four_of_mod_two
    change red _ = red _
    simp only [D, map_mul, map_pow]
    have h₁ := sq 1 (by decide); have h₂ := sq 2 (by decide); have h₃ := sq 3 (by decide)
    norm_num only at h₁ h₂ h₃
    rw [show red (e 1 : S) ^ 4 = (red (e 1 : S) ^ 2) ^ 2 by ring, h₁, h₃, ← h₂]; ring
  have unitD : IsUnit D := ((e 1).isUnit.pow 4).mul ((e 3).isUnit.pow 2)
  apply unitD.mul_left_cancel
  rw [base, map_mul, map_mul, map_ofNat, map_pow, expand_e_val 1 (by decide),
    expand_e_val 3 (by decide)]
  simpa only [Nat.reduceMul, mul_assoc, mul_left_comm, mul_comm] using swap.symm

/-- **$PD_2(8n+7)$ is divisible by 8.** Let $PD_2(n)$ be the number of partitions of $n$ with
designated summands in which every part is odd. For every $n \ge 0$,
$PD_2(8n + 7) \equiv 0 \pmod 8$.

Source: James A. Sellers, *New Infinite Families of Congruences Modulo Powers of 2 for 2-Regular
Partitions with Designated Summands*, INTEGERS 24 (2024), Article A16, Theorem 9
(`integers-2024-A16-thm-9`). -/
public theorem oddDesignatedSummandsCount_eight_mul_add_seven (n : ℕ) :
    oddDesignatedSummandsCount (8 * n + 7) ≡ 0 [ZMOD 8] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
  have h := congrArg (coeff (2 * n + 1)) fourThreeSeries
  rw [coeff_expand_of_not_dvd _ _ _ (by omega)] at h
  simpa only [counts, coeff_map, Int.coe_castRingHom, coeff_mk, Int.cast_zero,
    show 4 * (2 * n + 1) + 3 = 8 * n + 7 by omega] using h

end MetaMathlibExt
