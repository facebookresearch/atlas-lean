/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean` (Axiomatic-AI/AxQM, branch `independent`,
commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portion is the statement of `tendsto_pow_exp_smul_mul_exp_smul` and its docstring,
which AxQM states, without proof, as `NormedSpace.tendsto_pow_exp_smul_mul_exp_smul`. Changes
made: the theorem is renamed into this file's namespace; its docstring now says what a Banach
algebra is here, gives the source's own version of the theorem and ends with a `Source:`
paragraph; the proof is new. The attribution notices of AxQM's NOTICE file that pertain to this
statement are reproduced in `WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
import MathlibExt.Analysis.Normed.Algebra.TrotterProductFormula

/-!
# Exponential splitting in real Banach algebras

In a complete normed `ℝ`-algebra `𝔸` with `‖1‖ = 1`, the exponential of a sum is the limit of
powers of products of exponentials: the **Lie product formula**
`(exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n → exp (x + y)` as `n → ∞`, for all `x y : 𝔸`, whether or not
`x` and `y` commute (Nielsen and Chuang, *Quantum Computation and Quantum Information*,
Theorem 4.3).

It is the real-scalar form of `tendsto_trotter_product`, which scales by `(n : ℚ)⁻¹` in a complete
normed `ℚ`-algebra with `‖1‖ = 1`; restricting the scalars of `𝔸` from `ℝ` to `ℚ` gives it. A
complex Banach algebra is a real one by restriction of scalars (`NormedAlgebra.complexToReal`), so
the theorem applies, for instance, to the bounded operators on a nonzero complex Banach space, with
no `ℚ`-algebra structure to supply.

## Main results

* `tendsto_pow_exp_smul_mul_exp_smul`: the Lie product formula.
-/

@[expose] public section

namespace MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting

open Filter Topology NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The Lie product formula** (a.k.a. the **Trotter product formula**; Nielsen & Chuang, *Quantum
Computation and Quantum Information*, Theorem 4.3). In a Banach algebra `𝔸`, here a complete
normed `ℝ`-algebra with `‖1‖ = 1`, for any `x y : 𝔸`, `lim (exp(x/n) exp(y/n))ⁿ = exp(x + y)`,
i.e. `Tendsto (fun n => (exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n) atTop (𝓝 (exp (x + y)))`. This
holds even when `x` and `y` do **not** commute.

Nielsen and Chuang state the theorem for Hermitian operators `A` and `B` and real `t`, as
`lim (e^{iAt/n} e^{iBt/n})ⁿ = e^{i(A+B)t}`; that is the case `x = i t A`, `y = i t B` in the
operators on their state space, which form a complex, hence real, Banach algebra.

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 4.3;
formalized by Axiomatic AI as `NormedSpace.tendsto_pow_exp_smul_mul_exp_smul` in
`AxQM/ToMathlib/Analysis/Normed/Algebra/LieTrotter.lean` (Axiomatic-AI/AxQM, branch
`independent`, 2ccf167; difficulty band small).
-/
theorem tendsto_pow_exp_smul_mul_exp_smul (x y : 𝔸) :
    Tendsto (fun n : ℕ => (exp ((n : ℝ)⁻¹ • x) * exp ((n : ℝ)⁻¹ • y)) ^ n) atTop
      (𝓝 (exp (x + y))) := by
  -- `tendsto_trotter_product` scales by `(n : ℚ)⁻¹`: restrict the scalars of `𝔸` to `ℚ`.
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  simpa only [inv_natCast_smul_eq ℚ ℝ] using TrotterProductFormula.tendsto_trotter_product x y

end MathlibExt.Analysis.Normed.Algebra.ExponentialSplitting
