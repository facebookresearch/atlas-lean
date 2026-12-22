/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Additive.ApproximateSubgroup

/-!
# Tao's non-commutative tripling theorem

A finite nonempty set with small tripling in an arbitrary group has polynomially controlled signed
products and sits inside a canonically constructed approximate subgroup of polynomially comparable
size.

## References

* [T. Tao, *Product set estimates for non-commutative groups*](https://doi.org/10.1007/s00493-008-2271-7)
-/

@[expose] public section

open scoped Finset Pointwise

namespace MathlibExt.GroupTheory.TaoNoncommutativeTriplingWanted

/-- A polynomial control `C * K ^ d`, with a positive natural-number coefficient and a
natural-number exponent. -/
structure PolynomialControl where
  /-- The positive coefficient `C`. -/
  coefficient : ℕ
  coefficient_pos : 0 < coefficient
  /-- The exponent `d`. -/
  exponent : ℕ

/-- Evaluate the polynomial control `C * K ^ d` at `K`. -/
noncomputable def PolynomialControl.eval (p : PolynomialControl) (K : ℝ) : ℝ :=
  p.coefficient * K ^ p.exponent

/-- The signed product `A ^ ε₁ * ⋯ * A ^ εₘ`, in the order indexed by `Fin m`. -/
def signedProduct {G : Type*} [Group G] [DecidableEq G] {m : ℕ}
    (A : Finset G) (ε : Fin m → ℤ) : Finset G :=
  (List.ofFn fun i => A ^ ε i).prod

/-- Tao's approximate-group conclusion, expressed using Mathlib's `IsApproximateSubgroup` and the
additional control-set properties in Tao's Definition 3.8. Thus `H` contains the identity, is
symmetric, and has `H ^ 2` covered by at most `K` left translates of `H`; moreover, such a cover is
witnessed by a symmetric finite set `X ⊆ H ^ 2`. -/
def IsTaoApproximateSubgroup {G : Type*} [Group G] [DecidableEq G]
    (K : ℝ) (H : Finset G) : Prop :=
  IsApproximateSubgroup K (H : Set G) ∧
    ∃ X : Finset G, X⁻¹ = X ∧ X ⊆ H ^ 2 ∧ (X.card : ℝ) ≤ K ∧ H ^ 2 ⊆ X * H

/-- **Tao's non-commutative tripling-to-approximate-subgroup theorem.** There are absolute
polynomial controls, with the signed-product control depending only on the number of factors, such
that the following holds. Let `A` be a finite nonempty subset of an arbitrary group and let `K ≥ 1`.
If `|A ^ 3| ≤ K |A|`, then every product `A ^ ε₁ * ⋯ * A ^ εₘ`, for `m ≥ 1` and signs
`εᵢ ∈ {-1, 1}`, has cardinality at most `Cₘ K ^ dₘ |A|`.

Set `A₀ = A ∪ A⁻¹ ∪ {1}` and `H = A₀ ^ 3`. Then `H` contains `A`, has cardinality at most
`C K ^ d |A|`, and is a `C' K ^ d'`-approximate subgroup. The approximate-subgroup assertion uses
Tao's stronger convention: its symmetric control set can be chosen inside `H ^ 2`. The controls are
chosen independently of the group, `A`, and `K`; only the signed-product control depends on `m`.
The hypothesis is the ordinary tripling bound on `A ^ 3`, not a bound on `A * A⁻¹ * A`. The
translate-covering conclusion for small doubling is a different result.

Source: T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28(5) (2008),
547–594, Lemma 3.4, Definition 3.8, Theorem 3.9 and Corollary 3.10,
https://doi.org/10.1007/s00493-008-2271-7. Numbering as in arXiv:math/0601431v2; corrected version 3
inserts Remark 3.9 and renumbers the theorem and corollary as Theorem 3.10 and Corollary 3.11. -/
public theorem_wanted tao_noncommutative_tripling_approximate_subgroup :
    ∃ (signed : ℕ → PolynomialControl) (approximate size : PolynomialControl),
      ∀ {G : Type*} [Group G] [DecidableEq G] (K : ℝ) (A : Finset G),
        1 ≤ K → A.Nonempty → ((A ^ 3).card : ℝ) ≤ K * A.card →
          (∀ (m : ℕ), 1 ≤ m → ∀ ε : Fin m → ℤ, (∀ i, |ε i| = 1) →
            (signedProduct A ε).card ≤ (signed m).eval K * A.card) ∧
          let H := (A ∪ A⁻¹ ∪ {1}) ^ 3
          IsTaoApproximateSubgroup (approximate.eval K) H ∧ A ⊆ H ∧
            (H.card : ℝ) ≤ size.eval K * A.card

end MathlibExt.GroupTheory.TaoNoncommutativeTriplingWanted
