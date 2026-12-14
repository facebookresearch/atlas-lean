/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PolarPolynomialIterationTendstoPolarNewtonSchulzIterateOfCompactSvd
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! # Outside the sufficient scalar Newton–Schulz interval

The proof of `polarNewtonSchulzScalar_outside_basin` derives both behaviors from
the cubic formula. The explicit radical goes through `−2` to `1`; `9/5` enters the
negative of the positive basin, where oddness transports the limit to `−1`.

## References

- [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*
  (Appendix A, (36))][bernstein2024oldOptimizer].
-/

@[expose] public section

namespace Matrix

open Filter Function Set
open scoped Topology

/-- The positive starting value that reaches one by way of negative two,
written as a sum of real cube roots.

Derived here from the cubic equation for a preimage of negative two.

Source: [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*
(Appendix A, (36))][bernstein2024oldOptimizer]. -/
noncomputable def polarNewtonSchulzOutsideRoot : ℝ :=
  Real.rpow (2 + Real.sqrt 3) (1 / 3) + Real.rpow (2 - Real.sqrt 3) (1 / 3)

private theorem sqrt_three_data : 0 ≤ Real.sqrt (3 : ℝ) ∧ (Real.sqrt (3 : ℝ)) ^ 2 = 3 :=
  ⟨Real.sqrt_nonneg _, Real.sq_sqrt (by norm_num)⟩

/-- The radical expression is outside the stated sufficient interval and
satisfies the cubic equation `x³ − 3x − 4 = 0`.

Derived here by multiplying the two cube roots, whose radicands multiply to one.

Source: [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm*
(Appendix A, (36))][bernstein2024oldOptimizer]. -/
theorem polarNewtonSchulzOutsideRoot_spec :
    Real.sqrt 3 < polarNewtonSchulzOutsideRoot ∧
      polarNewtonSchulzOutsideRoot ^ 3 - 3 * polarNewtonSchulzOutsideRoot - 4 = 0 := by
  obtain ⟨hs, hs2⟩ := sqrt_three_data
  have hlt : Real.sqrt 3 < (2 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  let a := (2 + Real.sqrt 3) ^ (1 / 3 : ℝ)
  let b := (2 - Real.sqrt 3) ^ (1 / 3 : ℝ)
  have ha₀ : 0 ≤ 2 + Real.sqrt 3 := by linarith
  have hb₀ : 0 ≤ 2 - Real.sqrt 3 := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have ha := hpow _ ha₀
  have hb := hpow _ hb₀
  have hab : a * b = 1 := by
    change _ ^ (1 / 3 : ℝ) * _ ^ (1 / 3 : ℝ) = 1
    rw [← Real.mul_rpow ha₀ hb₀, show (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 by nlinarith,
      Real.one_rpow]
  change Real.sqrt 3 < a + b ∧ (a + b) ^ 3 - 3 * (a + b) - 4 = 0
  have hx : (a + b) ^ 3 - 3 * (a + b) - 4 = 0 := by
    change a ^ (3 : ℕ) = 2 + Real.sqrt 3 at ha
    change b ^ (3 : ℕ) = 2 - Real.sqrt 3 at hb
    calc (a + b) ^ 3 - 3 * (a + b) - 4 =
        a ^ 3 + b ^ 3 + 3 * (a + b) * (a * b - 1) - 4 := by ring
      _ = 0 := by rw [ha, hb, hab]; ring
  refine ⟨?_, hx⟩
  by_contra! h
  have hx₀ : 0 ≤ a + b := add_nonneg (Real.rpow_nonneg ha₀ _) (Real.rpow_nonneg hb₀ _)
  have hsq : (a + b) ^ 2 ≤ 3 := hs2 ▸ pow_le_pow_left₀ hx₀ h 2
  nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hsq)]

/-- The interval $(0,\sqrt 3)$ is sufficient, not necessary, for the scalar cubic iteration
to converge to $1$. An initial $x>\sqrt 3$ with $x^3-3x-4=0$ maps to $-2$ and then to $1$.
In contrast, $9/5$ maps to $-27/125$ and converges to $-1$, by oddness and the positive basin.
Both examples follow from the scalar Newton–Schulz formula. -/
theorem polarNewtonSchulzScalar_outside_basin :
    (∃ x : ℝ, Real.sqrt 3 < x ∧ x ^ 3 - 3 * x - 4 = 0 ∧
      polarNewtonSchulzScalar x = -2 ∧ (polarNewtonSchulzScalar^[2]) x = 1) ∧
    Tendsto (fun k : ℕ => (polarNewtonSchulzScalar^[k]) (9 / 5)) atTop (𝓝 (-1 : ℝ)) := by
  constructor
  · obtain ⟨hlt, heq⟩ := polarNewtonSchulzOutsideRoot_spec
    have hfirst : polarNewtonSchulzScalar polarNewtonSchulzOutsideRoot = -2 := by
      unfold polarNewtonSchulzScalar
      linarith only [heq]
    refine ⟨_, hlt, heq, hfirst, ?_⟩
    rw [iterate_succ_apply', iterate_one, hfirst]
    norm_num [polarNewtonSchulzScalar]
  · have hf : polarNewtonSchulzScalar (9 / 5) = -(27 / 125 : ℝ) := by
      norm_num [polarNewtonSchulzScalar]
    have hs : (27 / 125 : ℝ) ∈ Ioo 0 (Real.sqrt 3) :=
      ⟨by norm_num, (Real.lt_sqrt (by norm_num)).2 (by norm_num)⟩
    have hneg (k : ℕ) (x : ℝ) : (polarNewtonSchulzScalar^[k]) (-x) =
        -((polarNewtonSchulzScalar^[k]) x) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, polarNewtonSchulzScalar_neg]
    apply (tendsto_add_atTop_iff_nat 1).1
    simpa only [Nat.add_comm, iterate_succ_apply, hf, hneg] using
      (newtonSchulz_tendsto_of_mem_Ioo _ hs).neg

end Matrix
