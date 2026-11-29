/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone

/-!
# Boundary truncations of the Zeckendorf digit sum

Truncating through index zero or one counts no Zeckendorf digits, regardless of the shift
or the input sequence.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, pp. 1–48, Section 4 (the definition of truncated variation).
-/

namespace MetaMathlibExt

/-- **Truncated variation below the first digit.** For any shift `r` and binary sequence `x`,
the truncated variation through `k ≤ 1` is zero, since Zeckendorf digits start at index two. -/
public theorem zeckAdicTruncVariation_eq_zero_of_le_one (r : ℕ) (x : ℕ → Bool) {k : ℕ}
    (hk : k ≤ 1) : zeckAdicTruncVariation r k x = 0 := by
  have hlt : k < 2 := by omega
  simp [zeckAdicTruncVariation, Finset.Icc_eq_empty_of_lt hlt]

end MetaMathlibExt
