/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.LSeries.LerchHurwitzZeta

/-! # The value and derivative of a Dirichlet L-function at zero -/

open scoped BigOperators

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

private lemma hurwitzZeta_toAddCircle_zero_and_hasDerivAt (a : ZMod N) (ha : a ≠ 0) :
    let t : ℝ := (a.val : ℝ) / N
    HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) 0 = 1 / 2 - (t : ℂ) ∧
      HasDerivAt (HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a))
        ((Real.log (Real.Gamma t) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (NeZero.pos N)
  have hav : 0 < a.val := Nat.pos_of_ne_zero (fun h ↦ ha ((ZMod.val_eq_zero a).mp h))
  have ht : 0 < (a.val : ℝ) / N := div_pos (by exact_mod_cast hav) hN
  have ht₁ : (a.val : ℝ) / N ≤ 1 :=
    (div_le_one hN).2 (by exact_mod_cast (ZMod.val_lt a).le)
  have hk : Nat.ceil ((a.val : ℝ) / N) - 1 = 0 :=
    Nat.sub_eq_zero_of_le (Nat.ceil_le.mpr (by simpa only [Nat.cast_one] using ht₁))
  simpa only [hk, Nat.cast_zero, sub_zero, Finset.range_zero, Finset.sum_empty,
    ZMod.toAddCircle_apply] using MetaMathlibExt.hurwitzZeta_zero_and_deriv ((a.val : ℝ) / N) ht

/-- For a nonprincipal Dirichlet character $\chi$ modulo $N \ge 2$, the value of its L-function
at zero is $-\sum_{r=1}^{N-1} r\chi(r)/N$, and its complex derivative there is
$\sum_{r=1}^{N-1} \chi(r) \log \Gamma(r/N) - L(0,\chi)\log N$.

The sums use the least nonnegative representatives `a.val` of `ZMod N`; the zero residue
contributes nothing since `χ 0 = 0`. The logarithms and gamma values on the right are real
before coercion to `ℂ`.

Source: *NIST Digital Library of Mathematical Functions*, equations
[25.15.3](https://dlmf.nist.gov/25.15.E3), [25.11.13](https://dlmf.nist.gov/25.11.E13), and
[25.11.18](https://dlmf.nist.gov/25.11.E18). -/
public theorem LFunction_zero_and_hasDerivAt_gamma (χ : DirichletCharacter ℂ N)
    (hN : 2 ≤ N) (hχ : χ ≠ 1) :
    χ.LFunction 0 = -((∑ a : ZMod N, χ a * (a.val : ℂ)) / (N : ℂ)) ∧
      HasDerivAt χ.LFunction
        ((∑ a : ZMod N, χ a * (Real.log (Real.Gamma ((a.val : ℝ) / N)) : ℂ)) -
          χ.LFunction 0 * (Real.log (N : ℝ) : ℂ)) 0 := by
  let t (a : ZMod N) : ℝ := (a.val : ℝ) / N
  let c : ℝ := Real.log (2 * Real.pi) / 2
  let F (s : ℂ) : ℂ := ∑ a : ZMod N, χ a * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s
  have hχ₀ : χ 0 = 0 := χ.map_zero' (Nat.ne_of_gt (show 1 < N from hN))
  have hχsum : (∑ a : ZMod N, χ a) = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hF₀ : χ.LFunction 0 = F 0 := by
    change (N : ℂ) ^ (-(0 : ℂ)) * F 0 = F 0
    simp only [neg_zero, Complex.cpow_zero, one_mul]
  constructor
  · have heval (a : ZMod N) :
        χ a * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) 0 =
          χ a * (1 / 2 - (t a : ℂ)) := by
      by_cases ha : a = 0
      · simp only [ha, hχ₀, zero_mul]
      · rw [(hurwitzZeta_toAddCircle_zero_and_hasDerivAt a ha).1]
    rw [hF₀]
    calc
      F 0 = ∑ a : ZMod N, χ a * (1 / 2 - (t a : ℂ)) := Finset.sum_congr rfl fun a _ ↦ heval a
      _ = (∑ a : ZMod N, χ a) * (1 / 2) - (∑ a : ZMod N, χ a * (a.val : ℂ)) / (N : ℂ) := by
        simp only [mul_sub, Finset.sum_sub_distrib, t, Complex.ofReal_div, Complex.ofReal_natCast,
          div_eq_mul_inv, Finset.sum_mul, mul_assoc]
      _ = _ := by rw [hχsum, zero_mul, zero_sub]
  · have hd (a : ZMod N) :
        HasDerivAt (fun s ↦ χ a * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s)
          (χ a * ((Real.log (Real.Gamma (t a)) - c : ℝ) : ℂ)) 0 := by
      by_cases ha : a = 0
      · simpa only [ha, hχ₀, zero_mul] using (hasDerivAt_const (0 : ℂ) (0 : ℂ))
      · exact (hurwitzZeta_toAddCircle_zero_and_hasDerivAt a ha).2.const_mul (χ a)
    have hsum : (∑ a : ZMod N, χ a * ((Real.log (Real.Gamma (t a)) - c : ℝ) : ℂ)) =
        ∑ a : ZMod N, χ a * (Real.log (Real.Gamma (t a)) : ℂ) := by
      calc
        _ = (∑ a : ZMod N, χ a * (Real.log (Real.Gamma (t a)) : ℂ)) -
              (∑ a : ZMod N, χ a) * (c : ℂ) := by
          simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = _ := by rw [hχsum, zero_mul, sub_zero]
    have hD : HasDerivAt F (∑ a : ZMod N, χ a * (Real.log (Real.Gamma (t a)) : ℂ)) 0 := by
      rw [← hsum]
      exact HasDerivAt.fun_sum fun a _ ↦ hd a
    have hN₀ : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hpow : HasDerivAt (fun s : ℂ ↦ (N : ℂ) ^ (-s)) (-(Real.log (N : ℝ) : ℂ)) 0 := by
      simpa [Complex.natCast_log] using
        ((hasDerivAt_id (0 : ℂ)).neg.const_cpow (c := (N : ℂ)) (Or.inl hN₀))
    have hprod : HasDerivAt χ.LFunction
        ((-(Real.log (N : ℝ) : ℂ)) * F 0 + (N : ℂ) ^ (-(0 : ℂ)) *
          (∑ a : ZMod N, χ a * (Real.log (Real.Gamma (t a)) : ℂ))) 0 := hpow.mul hD
    convert hprod using 1
    rw [hF₀, neg_zero, Complex.cpow_zero, one_mul]
    ring

end DirichletCharacter
