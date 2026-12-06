/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

open scoped NumberField

namespace WantedExt.AlgebraicGeometry.NormDividingInteger

/-- **Norm of an ideal dividing an integer.** Let `K` be a number field of degree
`n = Module.finrank ℚ K`, and let `D` be an ideal of its ring of integers containing `d 𝓞 K`,
where `d ≥ 1`. Then `Ideal.absNorm D` divides `d ^ n`, its natural logarithm lies between
`0` and `n * Real.log d`, and its distance from `(n / 2) * Real.log d` is at most
`(n / 2) * Real.log d`.

If `d = p ^ k` with `p` prime, then `Ideal.absNorm D = p ^ h` for some `0 ≤ h ≤ n * k`.
The centered logarithm equals `(m / 2) * Real.log p`, where `m = 2 * h - n * k` and
`|m| ≤ n * k`.

The positive integer `d` and the nonnegative integers `k` and `h` are represented by natural
numbers; `m` is computed in `ℤ`, and division by `2` in the logarithmic expressions is in `ℝ`.
The containment and `d ≥ 1` imply that `D` is nonzero. The norm is the existing `Ideal.absNorm`,
the cardinality of the quotient by a nonzero ideal.

Source: M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985), 199–234,
proof of Corollaire 2.1.4, pp. 207–208.
http://www.numdam.org/item/AST_1985__127__199_0/
-/
theorem_wanted absNorm_dvd_pow_of_span_natCast_le
    {K : Type*} [Field K] [NumberField K] {d : ℕ} (hd : 1 ≤ d)
    {D : Ideal (𝓞 K)} (hD : Ideal.span {(d : 𝓞 K)} ≤ D) :
    (Ideal.absNorm D ∣ d ^ Module.finrank ℚ K ∧
      0 ≤ Real.log (Ideal.absNorm D) ∧
      Real.log (Ideal.absNorm D) ≤ Module.finrank ℚ K * Real.log d ∧
      |-(Module.finrank ℚ K / 2 : ℝ) * Real.log d + Real.log (Ideal.absNorm D)| ≤
        Module.finrank ℚ K / 2 * Real.log d) ∧
    ∀ p k : ℕ, p.Prime → d = p ^ k →
      ∃ h : ℕ, Ideal.absNorm D = p ^ h ∧ h ≤ Module.finrank ℚ K * k ∧
        -(Module.finrank ℚ K / 2 : ℝ) * Real.log d + Real.log (Ideal.absNorm D) =
          ((2 * h - Module.finrank ℚ K * k : ℤ) : ℝ) / 2 * Real.log p ∧
        |(2 * h - Module.finrank ℚ K * k : ℤ)| ≤ Module.finrank ℚ K * k

end WantedExt.AlgebraicGeometry.NormDividingInteger
