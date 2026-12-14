/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Producer.CobbDouglasCost

/-!
# Wanted: unique cost-minimizing Cobb–Douglas bundle

For the constant-returns Cobb–Douglas technology `A ∏ᵢ xᵢ ^ aᵢ` with `A > 0`, `aᵢ > 0`,
`∑ᵢ aᵢ = 1`, input prices `wᵢ > 0` and output `q > 0`, the cost-minimizing input bundle is
unique: every nonnegative bundle producing at least `q` at the closed-form cost
`(q / A) ∏ᵢ (wᵢ / aᵢ) ^ aᵢ` equals the conditional factor demand
`xᵢ = (aᵢ / wᵢ) · c(w, q)`. It follows by equality in the weighted AM–GM inequality
(`Real.geom_mean_eq_arith_mean_weighted_iff_of_pos`).

## References

* D. Acemoglu and P. D. Azar, "Endogenous production networks", _Econometrica_ 88(1):33–82,
  2020, Section 2.4 and Appendix A, `https://doi.org/10.3982/ECTA15899`.
* H. R. Varian, *Microeconomic Analysis*, 3rd ed., Norton (1992), Chapter 4.
-/

@[expose] public section

namespace WantedExt.Economics.CobbDouglasDemandUniqueWanted

open MathlibExt.Economics.Producer

/-- **Unique cost-minimizing Cobb–Douglas bundle.** For finitely many inputs with `A > 0`,
exponents `aᵢ > 0` summing to `1`, input prices `wᵢ > 0` and output `q > 0`, every nonnegative
input bundle producing at least `q` at the closed-form cost `cobbDouglasCost A a w q` equals the
conditional factor demand `cobbDouglasDemand A a w q`, i.e. `xᵢ = (aᵢ / wᵢ) · c(w, q)` for every
`i`, spending the share `aᵢ` of its cost on input `i`.

Source: D. Acemoglu and P. D. Azar, "Endogenous production networks", _Econometrica_
88(1):33–82, 2020, Section 2.4 and Appendix A (the Cobb–Douglas cost minimization used in the
proofs of Lemma 1 and Lemma 3), `https://doi.org/10.3982/ECTA15899`. -/
theorem_wanted cobbDouglasDemand_unique {ι : Type*} [Fintype ι]
    {A q : ℝ} {a w x : ι → ℝ}
    (hA : 0 < A) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1) (hw : ∀ i, 0 < w i)
    (hq : 0 < q) (hx : ∀ i, 0 ≤ x i) (hout : q ≤ cobbDouglas A a x)
    (hopt : w ⬝ᵥ x = cobbDouglasCost A a w q) :
    x = cobbDouglasDemand A a w q

end WantedExt.Economics.CobbDouglasDemandUniqueWanted
