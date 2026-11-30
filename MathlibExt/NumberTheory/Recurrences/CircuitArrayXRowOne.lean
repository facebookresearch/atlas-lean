/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.CircuitArray
import MathlibExt.NumberTheory.Recurrences.CircuitArrayM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Row one of the one-variable circuit array

For column `s ≥ 2`, the row-one entry in `ℚ(X)` is obtained by a right-edge reduction of the
left-front triangle and its two all-one neighbors. The resulting denominator is the one in
Table 2, not the row-zero denominator printed in Corollary 4.5.

## References

- Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the Rows
  of the Circuit Array*, Fibonacci Quarterly 62 (2024), no. 4, 290–304, Section 2, Table 2 and
  Corollary 4.5 (with the denominator corrected from Table 2).
- ATLAS: `MathlibExt.NumberTheory.Recurrences.CircuitArrayM`, `circuitArrayM_row_one` and
  `circuitArrayM_row_one.rightEdge_value` (the right-edge reduction); and
  `MathlibExt.NumberTheory.Recurrences.CircuitArray`, `circuitArrayX_row_zero` (the
  polynomial-evaluation argument for nonsingularity).
-/

namespace MetaMathlibExt

local notation "x" => (RatFunc.X : RatFunc ℚ)

/-- **Row one of the one-variable circuit array.** For every natural number $s \ge 2$, the
one-variable circuit array $C^X$, with entries in the field $\mathbb{Q}(X)$ of rational functions
over $\mathbb{Q}$, satisfies $C^X_{1,s} = (3 \cdot 9^{s-2} X - 1)/(3 \cdot 9^{s-2} X - 3)$.

The printed denominator $3 \cdot 9^{s-2} X$ is the row-zero formula; Table 2 has
$(3X - 1)/(3X - 3)$ at $s = 2$, which is $13/12$ at $X = 9$, not $26/27$.

Source: Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the
Rows of the Circuit Array*, Fibonacci Quarterly 62 (2024), Article 62-4/hendel08232024rev2,
Corollary 4.5 (`fq-2024-hendel08232024rev2-cor-4.5`), denominator corrected from Table 2. -/
public theorem circuitArrayX_row_one (s : ℕ) (hs : 2 ≤ s) :
    circuitArrayX 1 s =
      (3 * 9 ^ ((s : ℤ) - 2) * RatFunc.X - 1) / (3 * 9 ^ ((s : ℤ) - 2) * RatFunc.X - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  let bdry (m : ℕ) := if m = 1 then some ((x - 3) / x) else none
  have hX : x ≠ 0 := RatFunc.X_ne_zero
  have hc (n : ℕ) : 3 / x ≠ 3 * 9 ^ n := by
    intro h
    have h' : (9 : RatFunc ℚ) ^ n * x = 1 := by
      apply mul_left_cancel₀ (show (3 : RatFunc ℚ) ≠ 0 by norm_num)
      simpa only [mul_assoc, mul_one] using ((div_eq_iff hX).mp h).symm
    have hp : (9 : Polynomial ℚ) ^ n * Polynomial.X = 1 := by
      apply RatFunc.algebraMap_injective ℚ
      simpa only [map_mul, map_pow, map_one, RatFunc.algebraMap_X, map_ofNat] using h'
    simpa using congrArg (Polynomial.eval 0) hp
  have hstart : (bdry 1).getD (2 / 3) = 1 - 3 / x := by
    simp only [bdry, ite_true, Option.getD_some]
    field_simp
  obtain ⟨_, hR, hB⟩ := circuitGrid_eq_one bdry (k + 1)
  -- At diagonal k + 1 only the left edge has changed; both neighbors on diagonal k + 2 are all-one.
  change circuitArrayOf bdry 1 (k + 2) = _
  rw [circuitArrayOf, show 2 * (k + 2) - 1 = 2 * k + 3 by omega,
    show k + 2 - (1 + 1) / 2 = k + 1 by omega, ite_eq_right (by decide),
    circuitGrid_succ_right bdry (k + 1) (2 * k + 3) (k + 1) (by omega),
    circuitGrid_eq_one_fun bdry (k + 1) (2 * k + 3) (k + 1 + 1) le_rfl (by omega),
    circuitGrid_eq_one_fun bdry (k + 1) (2 * k + 3 + 1) (k + 1 + 1) le_rfl (by omega)]
  simp only [circuitRightEdge, circuitLeftArm, circuitRightArm, circuitTopArm]
  rw [hR _ _ le_rfl (by omega), hB _ _ le_rfl (by omega),
    circuitGrid_front bdry (3 / x) hstart hc k _ (by omega),
    show ((↑(k + 2) : ℤ) - 2) = (k : ℤ) by omega, zpow_natCast]
  have hq : (9 : RatFunc ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd : 1 - 3 / x + 3 * 9 ^ k - 1 ≠ 0 := by
    rw [show 1 - 3 / x + 3 * 9 ^ k - 1 = 3 * 9 ^ k - 3 / x by ring]
    exact sub_ne_zero.mpr (hc k).symm
  have hden : 3 * 9 ^ k * x - 3 ≠ 0 := by
    intro h
    exact hc k ((div_eq_iff hX).mpr (sub_eq_zero.mp h).symm)
  calc
    _ = (9 * 9 ^ k - 1 + (1 - 3 / x)) / (3 * ((1 - 3 / x) + 3 * 9 ^ k - 1)) := by
      simpa only [sub_sub_cancel] using
        circuitArrayM_row_one.rightEdge_value (1 - 3 / x) (9 ^ k) hq hd
    _ = _ := by
      rw [div_eq_div_iff (mul_ne_zero (by norm_num) hd) hden]
      field_simp
      ring

end MetaMathlibExt
