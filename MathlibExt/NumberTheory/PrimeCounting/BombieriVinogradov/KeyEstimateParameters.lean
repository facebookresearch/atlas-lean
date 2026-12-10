/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The choice of Vaughan's parameter in the key estimate

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 28.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

private theorem floor_facts {a : ℝ} (ha : 1 ≤ a) :
    1 ≤ ⌊a⌋₊ ∧ (⌊a⌋₊ : ℝ) ≤ a ∧ a / 2 ≤ ⌊a⌋₊ := by
  have h1 : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using ha)
  have h2 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith)
  have h3 := Nat.lt_floor_add_one a
  have h4 : (1 : ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast h1
  exact ⟨h1, h2, by linarith⟩

/-- **Choice of Vaughan's parameter.** For natural numbers $1 \le Q \le x$ with $x \ge 2$ there is a
natural number $W \ge 1$ with $W^2 \le x$ such that, writing
$R = x + x^{5/6} Q + x^{1/2} Q^2$,
$$Q^{5/2} W \le 2R, \qquad Q x^{1/2} W \le 2R, \qquad Q^2 x^2 \le 2 R^2 W.$$
One takes $W = \lfloor x^{1/3} \rfloor$ if $Q \le x^{1/3}$ and $W = \lfloor (x/Q)^{1/2} \rfloor$
otherwise.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28 (the choice of
$U = V$ in Vaughan's identity). -/
theorem exists_vaughan_parameter {Q x : ℕ} (hQ : 1 ≤ Q) (hQx : Q ≤ x) (hx : 2 ≤ x) :
    ∃ W : ℕ, 1 ≤ W ∧ W * W ≤ x ∧
      (Q : ℝ) ^ 2 * Real.sqrt Q * W ≤
        2 * ((x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2) ∧
      (Q : ℝ) * Real.sqrt x * W ≤
        2 * ((x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2) ∧
      (Q : ℝ) ^ 2 * (x : ℝ) ^ 2 ≤
        2 * ((x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2) ^ 2 * W := by
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  set s : ℝ := (x : ℝ) ^ ((1 : ℝ) / 6) with hsdef
  have hs1 : 1 ≤ s := Real.one_le_rpow hx1 (by norm_num)
  have hs6 : (x : ℝ) = s ^ 6 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hs5 : (x : ℝ) ^ ((5 : ℝ) / 6) = s ^ 5 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hs3 : Real.sqrt x = s ^ 3 := by
    rw [hs6, show s ^ 6 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set p : ℝ := Real.sqrt Q with hpdef
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hp2 : (Q : ℝ) = p ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hp1 : 1 ≤ p := Real.one_le_sqrt.mpr hQ1
  have hQx' : p ^ 2 ≤ s ^ 6 := by rw [← hp2, ← hs6]; exact_mod_cast hQx
  rw [hs5, hs3, hp2, hs6]
  have hs0 : 0 ≤ s := by linarith
  have hp0 : 0 ≤ p := by linarith
  set R := s ^ 6 + s ^ 5 * p ^ 2 + s ^ 3 * (p ^ 2) ^ 2 with hR
  have hR1 : s ^ 5 * p ^ 2 ≤ R := by have : 0 ≤ s ^ 6 := by positivity
                                     have : 0 ≤ s ^ 3 * (p ^ 2) ^ 2 := by positivity
                                     linarith
  have hR2 : s ^ 3 * p ^ 4 ≤ R := by have : 0 ≤ s ^ 6 := by positivity
                                     have : 0 ≤ s ^ 5 * p ^ 2 := by positivity
                                     nlinarith
  have hR0 : 0 ≤ R := by positivity
  by_cases hA : p ≤ s
  · -- small moduli: `W = ⌊x^{1/3}⌋`
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    obtain ⟨hW1, hWle, hWge⟩ := floor_facts hs2
    set W := ⌊s ^ 2⌋₊
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    refine ⟨W, hW1, ?_, ?_, ?_, ?_⟩
    · have h : (W : ℝ) * W ≤ x := by
        rw [hs6]
        calc (W : ℝ) * W ≤ s ^ 2 * s ^ 2 := mul_le_mul hWle hWle hW0 (by positivity)
          _ ≤ s ^ 6 := by nlinarith [pow_le_pow_right₀ hs1 (show 4 ≤ 6 by norm_num)]
      exact_mod_cast h
    · calc (p ^ 2) ^ 2 * p * W ≤ p ^ 4 * s * s ^ 2 := by
            rw [show (p ^ 2) ^ 2 = p ^ 4 by ring]; gcongr
        _ = s ^ 3 * p ^ 4 := by ring
        _ ≤ 2 * R := by linarith
    · calc p ^ 2 * s ^ 3 * W ≤ p ^ 2 * s ^ 3 * s ^ 2 := by gcongr
        _ = s ^ 5 * p ^ 2 := by ring
        _ ≤ 2 * R := by linarith
    · have h1 : (s ^ 5 * p ^ 2) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR1 2
      calc (p ^ 2) ^ 2 * (s ^ 6) ^ 2 = 2 * (s ^ 5 * p ^ 2) ^ 2 * (s ^ 2 / 2) := by ring
        _ ≤ 2 * R ^ 2 * W := by gcongr
  · -- large moduli: `W = ⌊(x / Q)^{1/2}⌋`
    rw [not_le] at hA
    have hpos : 0 < p := by linarith
    have hw1 : 1 ≤ s ^ 3 / p := by
      have hps : p ≤ s ^ 3 := (pow_le_pow_iff_left₀ hp0 (by positivity) two_ne_zero).1
        (by rw [← pow_mul]; exact hQx')
      rw [le_div_iff₀ hpos, one_mul]
      exact hps
    obtain ⟨hW1, hWle, hWge⟩ := floor_facts hw1
    set W := ⌊s ^ 3 / p⌋₊
    have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
    have hWle' : p * W ≤ s ^ 3 := by
      have := mul_le_mul_of_nonneg_left hWle hp0
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    have hWge' : s ^ 3 ≤ 2 * p * W := by
      have := mul_le_mul_of_nonneg_left hWge (show 0 ≤ 2 * p by positivity)
      rwa [show 2 * p * (s ^ 3 / p / 2) = s ^ 3 by field_simp] at this
    refine ⟨W, hW1, ?_, ?_, ?_, ?_⟩
    · have h : (W : ℝ) * W ≤ x := by
        rw [hs6]
        have h1 : (p * W) * (p * W) ≤ s ^ 3 * s ^ 3 :=
          mul_le_mul hWle' hWle' (by positivity) (by positivity)
        have h2 : (W : ℝ) * W ≤ p ^ 2 * (W * W) := by nlinarith
        nlinarith
      exact_mod_cast h
    · calc (p ^ 2) ^ 2 * p * W = p ^ 4 * (p * W) := by ring
        _ ≤ p ^ 4 * s ^ 3 := by gcongr
        _ ≤ 2 * R := by linarith
    · calc p ^ 2 * s ^ 3 * W = p * s ^ 3 * (p * W) := by ring
        _ ≤ p * s ^ 3 * s ^ 3 := by gcongr
        _ ≤ p * s ^ 3 * s ^ 3 * (p / s) := by
            rw [le_mul_iff_one_le_right (by positivity), one_le_div (by linarith)]; exact hA.le
        _ = s ^ 5 * p ^ 2 := by field_simp
        _ ≤ 2 * R := by linarith
    · have h1 : (s ^ 3 * p ^ 4) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) hR2 2
      have h3 : s ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ hs0 hA.le 3
      calc (p ^ 2) ^ 2 * (s ^ 6) ^ 2 = p ^ 4 * s ^ 9 * s ^ 3 := by ring
        _ ≤ p ^ 4 * s ^ 9 * (2 * p * W) := by gcongr
        _ = 2 * (s ^ 3 * p ^ 4) ^ 2 * W * (s ^ 3 / p ^ 3) := by field_simp
        _ ≤ 2 * (s ^ 3 * p ^ 4) ^ 2 * W * 1 := by
            gcongr; rw [div_le_one (by positivity)]; exact h3
        _ ≤ 2 * R ^ 2 * W := by rw [mul_one]; gcongr

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
