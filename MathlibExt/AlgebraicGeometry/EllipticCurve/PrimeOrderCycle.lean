/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Prime-order two-cycles of elliptic curves

For elliptic Weierstrass curves over `ZMod p` and `ZMod q` with `p` and `q` prime, a prime-order
2-cycle requires `p ≠ q` and that each curve have as many rational points as the other curve's base
field has elements. The count uses Mathlib's `Affine.Point`, including the point at infinity.

## References

* Abhiram Kothapalli and Srinath Setty, *HyperNova: Recursive Arguments for Customizable
  Constraint Systems*, CRYPTO 2024, LNCS 14929, pp. 345–379, §1, footnote 1 (p. 346),
  and §8.1 (Nova application) (<https://doi.org/10.1007/978-3-031-68403-6_11>).
* Wilson D. Nguyen, Dan Boneh, and Srinath Setty, *Revisiting the Nova Proof System on a Cycle
  of Curves*, AFT 2023, LIPIcs 282, pp. 18:1–18:22, §3, “Cycle of Elliptic Curves”
  (<https://doi.org/10.4230/LIPIcs.AFT.2023.18>).
-/

public section

namespace WeierstrassCurve.Affine

variable {p q : ℕ}

/-- **Prime-order two-cycle.** For primes `p` and `q` and elliptic Weierstrass curves `E₁` over
`ZMod p` and `E₂` over `ZMod q`, the pair is a prime-order 2-cycle exactly when `p ≠ q`, `E₁` has
`q` rational points, and `E₂` has `p` rational points. Both counts include the point at infinity.

For the scalar/base-field condition, see Kothapalli and Setty,
*HyperNova: Recursive Arguments for Customizable Constraint Systems*, §1, footnote 1 (p. 346), and
Nguyen, Boneh, and Setty, *Revisiting the Nova Proof System on a Cycle of Curves*, §3,
“Cycle of Elliptic Curves”. -/
def IsPrimeOrderCycle [Fact p.Prime] [Fact q.Prime] (E₁ : Affine (ZMod p))
    (E₂ : Affine (ZMod q)) [E₁.IsElliptic] [E₂.IsElliptic] : Prop :=
  p ≠ q ∧ Nat.card E₁.Point = q ∧ Nat.card E₂.Point = p

/-- **Prime-order two-cycle criterion.** For elliptic Weierstrass curves `E₁` over `ZMod p` and
`E₂` over `ZMod q` with `p` and `q` prime, the pair forms a prime-order 2-cycle exactly when
`p ≠ q` and the rational point counts are `q` and `p`, respectively, including infinity. -/
theorem isPrimeOrderCycle_iff [Fact p.Prime] [Fact q.Prime] (E₁ : Affine (ZMod p))
    (E₂ : Affine (ZMod q)) [E₁.IsElliptic] [E₂.IsElliptic] :
    E₁.IsPrimeOrderCycle E₂ ↔ p ≠ q ∧ Nat.card E₁.Point = q ∧ Nat.card E₂.Point = p :=
  Iff.rfl

end WeierstrassCurve.Affine
