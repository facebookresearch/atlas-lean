/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean` and
`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch
`independent`, commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portions are the statements of the four theorems below and their docstrings, which
AxQM states, without proof, in namespace `NormedSpace`: `tendsto_pow_exp_smul_mul_exp_smul` in
`LieTrotter.lean`, and `isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul`,
`isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul` and
`isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie` in `ExponentialSplitting.lean`.
Changes made: the theorems are renamed into this file's namespace; their docstrings now say what a
Banach algebra is here, give the source's own versions and end with a `Source:` paragraph, and one
sentence of the last docstring is restated; the proofs are new. The attribution notices of AxQM's
NOTICE file that pertain to these statements are reproduced in `WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import MathlibExt.Analysis.Normed.Algebra.OperatorSplittingError
import MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula

/-!
# Exponential splitting in real Banach algebras

In a complete normed `ℝ`-algebra `𝔸` with `‖1‖ = 1`, the exponential of a sum is the limit of
powers of products of exponentials: the **Lie product formula**
`(exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n → exp (x + y)` as `n → ∞`, for all `x y : 𝔸`, whether or not
`x` and `y` commute. One step of a splitting differs from `exp (t • (x + y))` by the following
errors, as the real number `t` tends to `0` from either side:

* `exp (t • (x + y)) - exp (t • x) * exp (t • y) = O(t²)` for the Lie–Trotter step;
* `exp (t • (x + y)) - exp ((t / 2) • x) * exp (t • y) * exp ((t / 2) • x) = O(t³)` for the
  symmetric (Strang) step;
* `exp (t • (x + y)) - exp (t • x) * exp (t • y) * exp (t ^ 2 • (-2⁻¹ • ⁅x, y⁆)) = O(t³)`, the
  second-order Baker–Campbell–Hausdorff formula, where `⁅x, y⁆ = x * y - y * x`.

Nielsen and Chuang, *Quantum Computation and Quantum Information*, state these for operators: the
limit, as Theorem 4.3, for Hermitian `A` and `B` and real `t`, as
`lim (e^{iAt/n} e^{iBt/n})ⁿ = e^{i(A+B)t}`; the first two errors, as equations (4.103) and (4.104),
for Hermitian `A` and `B` and real `Δt`, with `x = i·A` and `y = i·B`; and the third, as equation
(4.105) of their Exercise 4.49, for operators `A` and `B` and real `Δt`, with `x = A` and `y = B`.

The limit is the real-scalar form of `tendsto_trotter_product`, which scales by `(n : ℚ)⁻¹` in a
complete normed `ℚ`-algebra with `‖1‖ = 1`; restricting the scalars of `𝔸` from `ℝ` to `ℚ` gives
it. The error estimates are big-O forms of the uniform bounds of
`OperatorSplittingError.local_errors`, with the bound `norm_exp_sub_one_sub_id_le` on the
exponential's Taylor remainder for the correction factor. A complex Banach algebra is a real one by
restriction of scalars (`NormedAlgebra.complexToReal`), so all four theorems apply, for instance, to
the bounded operators on a nonzero complex Banach space, with no `ℚ`-algebra structure to supply.

## Main results

* `tendsto_pow_exp_smul_mul_exp_smul`: the Lie product formula.
* `isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul`: the first-order Lie–Trotter error.
* `isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul`: the Strang error.
* `isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie`: the second-order
  Baker–Campbell–Hausdorff formula.
-/

@[expose] public section

namespace MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting

open Asymptotics Filter Topology NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The Lie product formula** (a.k.a. the **Trotter product formula**; Nielsen & Chuang, *Quantum
Computation and Quantum Information*, Theorem 4.3). In a Banach algebra `𝔸`, here a complete
normed `ℝ`-algebra with `‖1‖ = 1`, for any `x y : 𝔸`, `lim (exp(x/n) exp(y/n))ⁿ = exp(x + y)`,
i.e. `Tendsto (fun n => (exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n) atTop (𝓝 (exp (x + y)))`. This
holds even when `x` and `y` do **not** commute.

Nielsen and Chuang state the theorem for Hermitian operators `A` and `B` and real `t`, as
`lim (e^{iAt/n} e^{iBt/n})ⁿ = e^{i(A+B)t}`; that is the case `x = i t A`, `y = i t B` in the
operators on their state space, which form a complex, hence real, Banach algebra.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, Theorem 4.3, in the numbering of Axiomatic AI's formalization
`NormedSpace.tendsto_pow_exp_smul_mul_exp_smul` in
`AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band small), which cites the book by item and page (p. 207).
-/
theorem tendsto_pow_exp_smul_mul_exp_smul (x y : 𝔸) :
    Tendsto (fun n : ℕ => (exp ((n : ℝ)⁻¹ • x) * exp ((n : ℝ)⁻¹ • y)) ^ n) atTop
      (𝓝 (exp (x + y))) := by
  -- `tendsto_trotter_product` scales by `(n : ℚ)⁻¹`: restrict the scalars of `𝔸` to `ℚ`.
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  simpa only [inv_natCast_smul_eq ℚ ℝ] using TrotterProductFormula.tendsto_trotter_product x y

/-! ### Splitting errors -/

-- Near `0`, every real `t` has `|t| ≤ 1`.
private lemma eventually_abs_le_one : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
  simpa [Real.dist_eq] using ht

-- The Lie step minus the exact step and its quadratic term, as a big-O bound
-- (`OperatorSplittingError.local_errors`).
private lemma isBigO_lie_remainder (x y : 𝔸) :
    (fun t : ℝ => exp (t • x) * exp (t • y) - exp (t • (x + y)) -
      t ^ 2 • OperatorSplittingError.lieCoefficient x y) =O[𝓝 0] (fun t : ℝ => t ^ 3) := by
  obtain ⟨C, -, hC⟩ := OperatorSplittingError.local_errors (𝔸 := 𝔸) (‖x‖ + ‖y‖) (by positivity)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_abs_le_one] with t ht
  simpa [OperatorSplittingError.lieStep, Real.norm_eq_abs, abs_pow] using (hC x y t le_rfl ht).1

-- The Taylor remainder `exp z - 1 - z` of the exponential along `z = t ^ 2 • c`.
private lemma isBigO_exp_sq_smul_remainder (c : 𝔸) :
    (fun t : ℝ => exp (t ^ 2 • c) - 1 - t ^ 2 • c) =O[𝓝 0] (fun t : ℝ => t ^ 3) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  refine IsBigO.of_bound (‖c‖ ^ 2 * Real.exp ‖c‖) ?_
  filter_upwards [eventually_abs_le_one] with t ht
  have hn : ‖t ^ 2 • c‖ = |t| ^ 2 * ‖c‖ := by rw [norm_smul, Real.norm_eq_abs, abs_pow]
  have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  have ht4 : |t| ^ 4 ≤ |t| ^ 3 := pow_le_pow_of_le_one (abs_nonneg t) ht (by norm_num)
  calc ‖exp (t ^ 2 • c) - 1 - t ^ 2 • c‖
      ≤ ‖t ^ 2 • c‖ ^ 2 * Real.exp ‖t ^ 2 • c‖ :=
        TrotterProductFormula.norm_exp_sub_one_sub_id_le (t ^ 2 • c)
    _ = |t| ^ 4 * (‖c‖ ^ 2 * Real.exp (|t| ^ 2 * ‖c‖)) := by rw [hn]; ring
    _ ≤ |t| ^ 3 * (‖c‖ ^ 2 * Real.exp ‖c‖) := by
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) ht2
    _ = ‖c‖ ^ 2 * Real.exp ‖c‖ * ‖t ^ 3‖ := by rw [Real.norm_eq_abs, abs_pow]; ring

-- The product `exp (t • x) * exp (t • y)` has derivative `x + y` at `0`, so it is `1 + O(t)`.
omit [NormOneClass 𝔸] in
private lemma isBigO_exp_mul_exp_sub_one (x y : 𝔸) :
    (fun t : ℝ => exp (t • x) * exp (t • y) - 1) =O[𝓝 0] (fun t : ℝ => t) := by
  have hd := HasDerivAt.mul (hasDerivAt_exp_smul_const x (0 : ℝ)) (hasDerivAt_exp_smul_const y 0)
  simpa using hd.isBigO_sub

/-- **First-order error of the Lie–Trotter splitting of two exponentials.** In a Banach algebra
`𝔸`, here a complete normed `ℝ`-algebra with `‖1‖ = 1`, for `x y : 𝔸`, as `t → 0`,
`exp(t•(x+y)) - exp(t•x) exp(t•y) = O(t²)`, so replacing `exp(t•(x+y))` by the ordered product
`exp(t•x) exp(t•y)` incurs only a second-order error, even when `x` and `y` do **not** commute.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.103), which they state for Hermitian operators `A` and `B` and real `Δt`: with `x = i·A`,
`y = i·B` it reads `e^{i(A+B)Δt} = e^{iAΔt} e^{iBΔt} + O(Δt²)`.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, equation (4.103) and Exercise 4.49, in the numbering of Axiomatic AI's
formalization `NormedSpace.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul` in
`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate), which cites the book by item and page (p. 208).
-/
theorem isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul (x y : 𝔸) :
    (fun t : ℝ => exp (t • (x + y)) - exp (t • x) * exp (t • y)) =O[𝓝 0]
      (fun t : ℝ => t ^ 2) := by
  have h3 : (fun t : ℝ => t ^ 3) =O[𝓝 0] (fun t : ℝ => t ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_abs_le_one] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul, pow_succ]
    exact mul_le_of_le_one_right (by positivity) ht
  have hL : (fun t : ℝ => t ^ 2 • OperatorSplittingError.lieCoefficient x y) =O[𝓝 0]
      (fun t : ℝ => t ^ 2) := by
    refine IsBigO.of_bound ‖OperatorSplittingError.lieCoefficient x y‖ (.of_forall fun t => ?_)
    rw [norm_smul, mul_comm]
  refine (((isBigO_lie_remainder x y).trans h3).add hL).neg_left.congr_left fun t => ?_
  abel

/-- **The symmetric (Strang) splitting.** In a Banach algebra `𝔸`, here a complete normed
`ℝ`-algebra with `‖1‖ = 1`, for `x y : 𝔸`, as `t → 0`,
`exp(t•(x+y)) - exp((t/2)•x) exp(t•y) exp((t/2)•x) = O(t³)`.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.104), which they state for Hermitian operators `A` and `B` and real `Δt`: with `x = i·A`,
`y = i·B` it reads `e^{i(A+B)Δt} = e^{iAΔt/2} e^{iBΔt} e^{iAΔt/2} + O(Δt³)`.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, equation (4.104) and Exercise 4.49, in the numbering of Axiomatic AI's
formalization `NormedSpace.isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul`
in `AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate), which cites the book by item and page (p. 208).
-/
theorem isBigO_exp_smul_add_sub_exp_half_smul_mul_exp_smul_mul_exp_half_smul
    (x y : 𝔸) :
    (fun t : ℝ => exp (t • (x + y))
        - exp ((t / 2) • x) * exp (t • y) * exp ((t / 2) • x)) =O[𝓝 0] (fun t : ℝ => t ^ 3) := by
  obtain ⟨C, -, hC⟩ := OperatorSplittingError.local_errors (𝔸 := 𝔸) (‖x‖ + ‖y‖) (by positivity)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_abs_le_one] with t ht
  rw [norm_sub_rev]
  simpa [OperatorSplittingError.strangStep, Real.norm_eq_abs, abs_pow] using (hC x y t le_rfl ht).2

/-- **The second-order Baker–Campbell–Hausdorff formula.** In a Banach algebra `𝔸`, here a
complete normed `ℝ`-algebra with `‖1‖ = 1`, for `x y : 𝔸`, as `t → 0`,
`exp(t•(x+y)) - exp(t•x) exp(t•y) exp(-½t²•⁅x, y⁆) = O(t³)`, where `⁅x, y⁆ = xy - yx` is the
commutator. So multiplying the splitting `exp(t•x) exp(t•y)` by the correction factor
`exp(-½t²•⁅x, y⁆)` turns it into an `O(t³)` approximation of `exp(t•(x+y))`.

This is Nielsen & Chuang, *Quantum Computation and Quantum Information*, Exercise 4.49, equation
(4.105), which they state for operators `A` and `B` and real `Δt`:
`e^{(A+B)Δt} = e^{AΔt} e^{BΔt} e^{-½[A,B]Δt²} + O(Δt³)`, the case `x = A`, `y = B`. The exponent
`t²•(-½•⁅x, y⁆)` of the third factor is `-½[x, y]Δt²`.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, Exercise 4.49, equation (4.105), in the numbering of Axiomatic AI's
formalization `NormedSpace.isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie` in
`AxQM/ToMathlib/Analysis/Normed/Algebra/ExponentialSplitting.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band moderate), which cites the book by item and page (p. 208).
-/
theorem isBigO_exp_smul_add_sub_exp_smul_mul_exp_smul_mul_exp_lie (x y : 𝔸) :
    (fun t : ℝ => exp (t • (x + y))
        - exp (t • x) * exp (t • y) * exp (t ^ 2 • ((-2⁻¹ : ℝ) • ⁅x, y⁆))) =O[𝓝 0]
      (fun t : ℝ => t ^ 3) := by
  -- Write `P t = exp (t • x) * exp (t • y)`, `L = lieCoefficient x y = ½ • ⁅x, y⁆` and
  -- `Q t = exp (t ^ 2 • -L)`. The error is `t ^ 2 • ((P t - 1) * L)`, minus the Lie remainder
  -- `P t - exp (t • (x + y)) - t ^ 2 • L`, minus `P t * (Q t - 1 - t ^ 2 • -L)`, and each of the
  -- three is `O(t ^ 3)`.
  set L := OperatorSplittingError.lieCoefficient x y with hL
  have hc : (-2⁻¹ : ℝ) • ⁅x, y⁆ = -L := by
    rw [hL, OperatorSplittingError.lieCoefficient, Ring.lie_def, one_div, neg_smul]
  have hP : (fun t : ℝ => exp (t • x) * exp (t • y)) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (HasDerivAt.mul (hasDerivAt_exp_smul_const x (0 : ℝ))
      (hasDerivAt_exp_smul_const y 0)).continuousAt.tendsto.isBigO_one ℝ
  have hL1 : (fun _ : ℝ => L) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) := isBigO_const_const _ one_ne_zero _
  have h1 : (fun t : ℝ => t ^ 2 • ((exp (t • x) * exp (t • y) - 1) * L)) =O[𝓝 0]
      (fun t : ℝ => t ^ 3) := by
    refine ((isBigO_refl (fun t : ℝ => t ^ 2) (𝓝 0)).smul
      ((isBigO_exp_mul_exp_sub_one x y).mul hL1)).congr_right fun t => ?_
    simp only [smul_eq_mul, mul_one]
    ring
  have h3 : (fun t : ℝ => exp (t • x) * exp (t • y) * (exp (t ^ 2 • -L) - 1 - t ^ 2 • -L))
      =O[𝓝 0] (fun t : ℝ => t ^ 3) :=
    (hP.mul (isBigO_exp_sq_smul_remainder (-L))).congr_right fun t => one_mul _
  refine ((h1.sub (isBigO_lie_remainder x y)).sub h3).congr_left fun t => ?_
  rw [hc]
  simp only [mul_sub, sub_mul, mul_one, one_mul, smul_sub, mul_smul_comm, smul_neg, mul_neg]
  abel

end MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting
