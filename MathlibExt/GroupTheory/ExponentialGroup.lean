/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Ring.Defs

@[expose] public section

/-!
# `A`-groups and tensor `A`-completions

For an associative ring `A` with unity, an *`A`-group* (Lyndon; Myasnikov–Remeslennikov) is a group
`G` with an exponentiation `G × A → G`, `(g, α) ↦ g^α`, such that `g^1 = g`, `g^0 = 1`, `1^α = 1`,
`g^{α+β} = g^α g^β`, `g^{αβ} = (g^α)^β`, `(h⁻¹ g h)^α = h⁻¹ g^α h`, and `(gh)^α = g^α h^α` whenever
`g` and `h` commute. A tensor `A`-completion of a group `F` is an `A`-group with a homomorphism
from `F` through which every homomorphism from `F` to an `A`-group factors uniquely by a
homomorphism compatible with the exponentiations; it exists and is unique up to
`A`-isomorphism (Myasnikov, Remeslennikov 1994).

These declarations were relocated unchanged, apart from the namespace, from the statement of the
Kourovka Notebook Problem 13.39(b) conjecture entry, so that the Kourovka Notebook statements
that use them share one definition.
-/

namespace ExponentialGroup

/-- An `A`-exponentiation on `G` satisfying the Lyndon / Myasnikov–Remeslennikov axioms. -/
structure AAction (A G : Type) [Ring A] [Group G] where
  /-- The exponentiation `g ↦ g^α`. -/
  pow : G → A → G
  /-- `g^1 = g`. -/
  pow_one : ∀ g, pow g 1 = g
  /-- `g^0 = 1`. -/
  pow_zero : ∀ g, pow g 0 = 1
  /-- `1^α = 1`. -/
  one_pow : ∀ α, pow 1 α = 1
  /-- `g^{α+β} = g^α g^β`. -/
  pow_add : ∀ g α β, pow g (α + β) = pow g α * pow g β
  /-- `g^{αβ} = (g^α)^β`. -/
  pow_mul : ∀ g α β, pow g (α * β) = pow (pow g α) β
  /-- `(h⁻¹ g h)^α = h⁻¹ g^α h`. -/
  conj_pow : ∀ g h α, pow (h⁻¹ * g * h) α = h⁻¹ * pow g α * h
  /-- `(gh)^α = g^α h^α` for commuting `g, h`. -/
  comm_pow : ∀ g h α, g * h = h * g → pow (g * h) α = pow g α * pow h α

/-- `emb : F → H` is a tensor `A`-completion of `F`: every homomorphism from `F` to an `A`-group
factors uniquely through `emb` by a homomorphism compatible with the exponentiations. -/
def IsTensorCompletion {A F H : Type} [Ring A] [Group F] [Group H] (s : AAction A H)
    (emb : F →* H) : Prop :=
  ∀ (B : Type) [Group B] (t : AAction A B) (φ : F →* B),
    ∃! ψ : H →* B, (∀ h α, ψ (s.pow h α) = t.pow (ψ h) α) ∧ ψ.comp emb = φ

end ExponentialGroup
