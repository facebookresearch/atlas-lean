/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Defs

/-! # Dirac's identity for quantum Poisson brackets -/

namespace WantedExt.Physics

/-- Let `A` be an associative algebra with identity over a commutative ring `R` and let
`B : A → A → A` be an `R`-bilinear map that satisfies the Leibniz rule in each argument,
`B (x * y) z = B x z * y + x * B y z` and `B x (y * z) = B x y * z + y * B x z` for all `x y z`.
Then for all `u₁ v₁ u₂ v₂ : A`,
`B u₁ v₁ * (u₂ * v₂ - v₂ * u₂) = (u₁ * v₁ - v₁ * u₁) * B u₂ v₂`.

Sources: C. Martín González, J. Repka and J. Sánchez-Ortega, *Automorphisms, σ-biderivations and
σ-commuting maps of triangular algebras*, arXiv:1312.3980v2, Lemma 5.11(i) with `σ` the identity,
credited there to Brešar and Benković. The original, P. A. M. Dirac, *The fundamental equations of
quantum mechanics*, Proceedings of the Royal Society of London A 109 (1925), 642–653, is cited for
attribution only and was not consulted. -/
public theorem_wanted dirac_quantum_poissonBracket_identity {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (B : A →ₗ[R] A →ₗ[R] A)
    (hLeft : ∀ x y z : A, B (x * y) z = B x z * y + x * B y z)
    (hRight : ∀ x y z : A, B x (y * z) = B x y * z + y * B x z) :
    ∀ u₁ v₁ u₂ v₂ : A, B u₁ v₁ * (u₂ * v₂ - v₂ * u₂) = (u₁ * v₁ - v₁ * u₁) * B u₂ v₂

end WantedExt.Physics
