/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.Quaternion.Order
public import Mathlib.Algebra.Algebra.Operations

/-!
# The quaternion algebra ramified at `p` and `∞` and its maximal orders

D. Kohel, K. Lauter, C. Petit and J.-P. Tignol, *On the quaternion `ℓ`-isogeny path problem*,
LMS J. Comput. Math. 17A (2014), arXiv:1406.0981, Section 2; M. Deuring, *Die Typen der
Multiplikatorenringe elliptischer Funktionenkörper*, Abh. Math. Sem. Univ. Hamburg 14 (1941).

A rational quaternion algebra is Mathlib's `ℍ[ℚ,a,b]`, with `i² = a`, `j² = b` and
`ij = -ji`. Being "ramified exactly at `p` and `∞`" is
`QuaternionAlgebra.IsDefiniteRamifiedExactlyAt a b p`, and orders and maximal orders are
`QuaternionAlgebra.IsOrder` and `QuaternionAlgebra.IsMaximalOrder`: full `ℤ`-lattices, that is
finitely generated `ℤ`-submodules spanning the algebra over `ℚ`, that are subrings. The reduced
norm of `x` is `(x * star x).re`, where `star` is quaternion conjugation.
-/

@[expose] public section

open scoped Quaternion

namespace QuaternionAlgebra

variable {a b : ℚ}

/-- `I` is a left ideal of `Λ`: a full `ℤ`-lattice in `ℍ[ℚ,a,b]` (finitely generated and
spanning the algebra over `ℚ`) with `Λ * I ⊆ I`. -/
def IsLeftIdeal (Λ I : Submodule ℤ ℍ[ℚ,a,b]) : Prop :=
  I.FG ∧ Submodule.span ℚ (I : Set ℍ[ℚ,a,b]) = ⊤ ∧ Λ * I ≤ I

/-- The right order `{x | I * x ⊆ I}` of a `ℤ`-submodule `I` of `ℍ[ℚ,a,b]`. -/
def rightOrder (I : Submodule ℤ ℍ[ℚ,a,b]) : Submodule ℤ ℍ[ℚ,a,b] :=
  ⨅ y ∈ I, I.comap (LinearMap.mulLeft ℤ y)

/-- **The quaternion algebra `B_{p,∞}` and its maximal orders.** Let `p` be a prime. Then:

* there is a rational quaternion algebra `ℍ[ℚ,a,b]` ramified exactly at `p` and `∞`, and it
  is unique up to `ℚ`-algebra isomorphism; this algebra is `B_{p,∞}`;
* if `p ≡ 3 (mod 4)`, then `B_{p,∞}` is `ℍ[ℚ,-1,-p]`, that is `ℚ⟨i, j⟩` with `i² = -1`,
  `j² = -p` and `ij = -ji`, and in this presentation the reduced norm is
  `nrd(x₀ + x₁i + x₂j + x₃ij) = x₀² + x₁² + p(x₂² + x₃²)`;
* for every maximal order `𝒪` of `B_{p,∞}` and every left `𝒪`-ideal `I` (a full `ℤ`-lattice
  with `𝒪I ⊆ I`), the right order `𝒪_R(I) = {x | Ix ⊆ I}` is again a maximal order.

Source: D. Kohel, K. Lauter, C. Petit and J.-P. Tignol, *On the quaternion `ℓ`-isogeny path
problem*, LMS J. Comput. Math. 17A (2014), Section 2; M. Deuring (1941). -/
theorem_wanted ramifiedAtPrimeAndInfinity {p : ℕ} (hp : p.Prime) :
    ((∃ a b : ℚ, IsDefiniteRamifiedExactlyAt a b p) ∧
      ∀ a b a' b' : ℚ, IsDefiniteRamifiedExactlyAt a b p →
        IsDefiniteRamifiedExactlyAt a' b' p → Nonempty (ℍ[ℚ,a,b] ≃ₐ[ℚ] ℍ[ℚ,a',b'])) ∧
    (p % 4 = 3 → IsDefiniteRamifiedExactlyAt (-1) (-(p : ℚ)) p ∧
      ∀ x : ℍ[ℚ,-1,-(p : ℚ)],
        (x * star x).re = x.re ^ 2 + x.imI ^ 2 + p * (x.imJ ^ 2 + x.imK ^ 2)) ∧
    ∀ a b : ℚ, IsDefiniteRamifiedExactlyAt a b p → ∀ Λ I : Submodule ℤ ℍ[ℚ,a,b],
      IsMaximalOrder Λ → IsLeftIdeal Λ I → IsMaximalOrder (rightOrder I)

end QuaternionAlgebra
