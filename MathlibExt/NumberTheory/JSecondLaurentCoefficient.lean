/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JFunctionQExpansion
import Mathlib.Tactic

/-!
# The second positive Laurent coefficient of the modular invariant

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, Theorem 4.22.
-/

namespace ModularCurve
open PowerSeries

private def conv (a b : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![a 0*b 0, a 0*b 1+a 1*b 0, a 0*b 2+a 1*b 1+a 2*b 0,
    a 0*b 3+a 1*b 2+a 2*b 1+a 3*b 0]
private noncomputable def jet (f : PowerSeries ℤ) (i : Fin 4) := coeff i.val f
private lemma jet_mul (f g : PowerSeries ℤ) : jet (f*g) = conv (jet f) (jet g) := by
  funext i; fin_cases i <;> simp [jet,conv,coeff_mul,Finset.Nat.sum_antidiagonal_succ,
    Finset.sum_singleton] <;> ring
private def power (a : Fin 4 → ℤ) : ℕ → Fin 4 → ℤ
  | 0 => ![1,0,0,0]
  | n+1 => conv (power a n) a
private lemma jet_pow (f : PowerSeries ℤ) (n : ℕ) : jet (f^n)=power (jet f) n := by
  induction n with
  | zero => funext i; fin_cases i <;> simp [jet,power,coeff_one]
  | succ n ih => rw [pow_succ,jet_mul,ih,power]

private lemma eta_jet : jet etaProd = ![1,-1,-1,0] := by
  have h : (∏ i ∈ Finset.range 4, ((1:PowerSeries ℤ)-X^(i+1))) =
      1-X-X^2+X^5+X^5-X^8-X^9+X^10 := by simp only [Finset.prod_range_succ,
        Finset.prod_range_zero,one_mul]; norm_num; ring
  funext i; change coeff i.val _ = _
  rw [coeff_etaProd_eq_coeff_prod_range (n := 3) (by omega),h]
  fin_cases i <;> simp [coeff_X_pow,coeff_X,coeff_one]

/-- **The coefficient of the square of the nome in the modular invariant.**
The coefficient of `q²` in the formal Laurent series `ModularCurve.jq = q⁻¹ · jNum` is
`21493760`, where `jNum = E₄³ · ∏_{n ≥ 1} (1 − qⁿ)⁻²⁴` and `E₄ = 1 + 240 ∑ σ₃(n) qⁿ`.
(By `ModularCurve.hasSum_jq_qParam`, `jq` sums to `E₄³ / Δ` at `q = e^{2πiτ}`.)

Source: J. S. Milne,
[*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
version 1.31 (2017), Theorem 4.22, p. 58, gives `21 493 760` as the coefficient of `q²` in `j`.
There `j = 1728 g₂³ / Δ` is defined from the lattice invariants `g₂`, `g₃`; that this is the
function whose expansion is `jq` is not proved here. -/
public theorem j_laurent_coefficient_two : jq.coeff 2 = 21493760 := by
  have e4 : jet eisenstein4 = ![1,240,2160,6720] := by
    funext i; fin_cases i <;> simp only [jet,eisenstein4,coeff_mk] <;> decide
  have q1 := coeff_jq_eq_coeff_jNum 1
  have q2 := coeff_jq_eq_coeff_jNum 2
  norm_num [coeff_jq_zero,coeff_jq_one] at q1 q2
  have eqn : jNum * etaProd^24 = eisenstein4^3 := by
    change jNum * dedekindEtaUnit = _
    rw [jNum,mul_assoc,mul_comm dedekindEtaUnitInv,dedekindEtaUnit_mul_inv,mul_one]
  have J := congrArg jet eqn
  rw [jet_mul,jet_pow,eta_jet,jet_pow,e4] at J
  have h1 : power ![1,-1,-1,0] 24 = ![1,-24,252,-1472] := by
    funext i; fin_cases i <;> decide +kernel
  have h2 : power ![1,240,2160,6720] 3 3 = 16954560 := by decide +kernel
  have H := congrFun J 3; rw [h1,h2] at H
  change coeff 0 jNum*(-1472)+coeff 1 jNum*252+coeff 2 jNum*(-24)+coeff 3 jNum*1=_ at H
  rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_jNum] at H
  have ha : (744:ℤ) = coeff 1 jNum := by exact_mod_cast q1
  have hb : (196884:ℤ) = coeff 2 jNum := by exact_mod_cast q2
  have r := coeff_jq_eq_coeff_jNum 3; norm_num at r; rw [r]
  exact_mod_cast (by omega : coeff 3 jNum=21493760)

end ModularCurve
