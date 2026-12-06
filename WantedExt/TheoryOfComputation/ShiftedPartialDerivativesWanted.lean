/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.Algebraic.ShiftedPartialDerivatives

set_option autoImplicit false

@[expose] public section

namespace Cslib.Complexity.Algebraic.ShiftedPartialDerivativesWanted

open MvPolynomial

/-- **The dimension of shifted partial derivatives.** Over any field `F`, the
shifted-partials measure is the dimension of the span of ordinary partial derivatives
of order exactly `k`, multiplied by monic monomials of degree exactly `ℓ`.
It is subadditive, and for a homogeneous polynomial of degree `d` it is at most
`(n + ℓ + d - k - 1).choose (n - 1)`, with subtraction in `ℕ`.
This includes positive characteristic, derivative orders greater than `d`, and `n = 0`.

Sources: N. Kayal, "An exponential lower bound for the sum of powers of bounded degree
polynomials", ECCC TR12-081 (2012); A. Gupta, P. Kamath, N. Kayal and R. Saptharishi,
"Approaching the chasm at depth four", Journal of the ACM 61 (2014),
doi:10.1145/2629541; R. Saptharishi, "A survey of lower bounds in arithmetic circuit
complexity", version 9 (2021), "Building the complexity measure".
The survey's rank diagram gives the exact-degree variant used here; Kayal uses bounded
derivative orders and shift degrees, and the Gupta et al. manuscript uses bounded shift
degrees. -/
theorem_wanted shifted_partials_dim {F : Type*} [Field F] (n k ℓ : ℕ)
    (f g : MvPolynomial (Fin n) F) :
    shiftedPartialsDim k ℓ f = Module.finrank F (Submodule.span F
      {p | ∃ (a : Fin n →₀ ℕ) (s : List (Fin n)), a.degree = ℓ ∧ s.length = k ∧
        monomial a 1 * s.foldr (fun i q => pderiv i q) f = p}) ∧
    shiftedPartialsDim k ℓ (f + g) ≤ shiftedPartialsDim k ℓ f + shiftedPartialsDim k ℓ g ∧
    ∀ (d : ℕ) (_hf : f.IsHomogeneous d),
      shiftedPartialsDim k ℓ f ≤ (n + ℓ + d - k - 1).choose (n - 1)

end Cslib.Complexity.Algebraic.ShiftedPartialDerivativesWanted
