/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Expressible
public import Mathlib.Data.ZMod.Basic

/-!
# Expressing boolean functions

Section 6 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024), on the group `ℤ × ℤ × (ℤ/2ℤ)³` with the three involutions `e`, `e'`,
`e''` generating the factor `(ℤ/2ℤ)³`. A tuple of functions into `ℤ/2^Mℤ` is *compatible boolean*
if it has the form `α x i = a i + b * β x i` with `b` odd and `β x i ∈ {0, 1}` flipping along `e`
and invariant along `e'` and `e''` (Definition 6.4 with the normalization (6.7)). We show that
symmetric pointwise boolean constraints (Proposition 6.7) and boolean periodized permutations
(Proposition 6.9) are weakly expressible.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

/-- The group `ℤ² × (ℤ/2ℤ)³` on which the Sudoku puzzle is encoded. -/
abbrev BGroup : Type := ℤ × ℤ × (ZMod 2 × ZMod 2 × ZMod 2)

/-- The involution `e` of `BGroup` (first `ℤ/2ℤ` factor). -/
def be : BGroup := (0, 0, (1, 0, 0))

/-- The involution `e'` of `BGroup` (second `ℤ/2ℤ` factor). -/
def be' : BGroup := (0, 0, (0, 1, 0))

/-- The involution `e''` of `BGroup` (third `ℤ/2ℤ` factor). -/
def be'' : BGroup := (0, 0, (0, 0, 1))

variable {W : Type} {M : ℕ}

/-- `(a, b, β)` represents the tuple `α` as a compatible boolean tuple: `b` is odd,
`α x i = a i + b * β x i` with `β` valued in `{0, 1}`, `β` flips along `e`, and `β` is invariant
along `e'` and `e''`. -/
def CompatibleBooleanRep (α : BGroup → W → ZMod (2 ^ M)) (a : W → ZMod (2 ^ M))
    (b : ZMod (2 ^ M)) (β : BGroup → W → Bool) : Prop :=
  Odd b.val ∧ (∀ x i, α x i = a i + b * (if β x i then 1 else 0)) ∧
    (∀ x i, β (x + be) i = !β x i) ∧ (∀ x, β (x + be') = β x) ∧ (∀ x, β (x + be'') = β x)

/-- **Compatible boolean property** (Definition 6.4). -/
def CompatibleBoolean (α : BGroup → W → ZMod (2 ^ M)) : Prop :=
  ∃ a b β, CompatibleBooleanRep α a b β

/-- **Property `P_Ω`** (Definition 6.6): a compatible boolean tuple whose normalized boolean
values lie in `Ω` at every point. -/
def PropOmega (Ω : Set (W → Bool)) (α : BGroup → W → ZMod (2 ^ M)) : Prop :=
  ∃ a b β, CompatibleBooleanRep α a b β ∧ ∀ x, β x ∈ Ω

/-- **Boolean periodized permutation along `v`** (Definition 6.8): a compatible boolean tuple of
`W` functions whose normalized values along `x, x + v, …, x + (2^W - 1) v` run through `{0,1}^W`
bijectively, for every `x`. -/
def BoolPerm {W : ℕ} (v : BGroup) (α : BGroup → Fin W → ZMod (2 ^ M)) : Prop :=
  ∃ a b β, CompatibleBooleanRep α a b β ∧
    ∀ x, Function.Bijective (fun j : Fin (2 ^ W) => β (x + (j : ℕ) • v))

/-- The normalization of a compatible boolean tuple is unique up to the global reflection
`β ↦ ¬β`. -/
theorem CompatibleBooleanRep.eq_or_eq_not [Nonempty W] (hM : 2 ≤ M)
    {α : BGroup → W → ZMod (2 ^ M)} {a a' : W → ZMod (2 ^ M)} {b b' : ZMod (2 ^ M)}
    {β β' : BGroup → W → Bool} (h : CompatibleBooleanRep α a b β)
    (h' : CompatibleBooleanRep α a' b' β') : β' = β ∨ β' = fun x i => !β x i := by
  sorry

/-- **Expressing symmetric boolean constraints** (Proposition 6.7). -/
theorem weaklyExpressible_propOmega [Fintype W] (Ω : Set (W → Bool))
    (hΩ : ∀ y ∈ Ω, (fun i => !y i) ∈ Ω) (hM : 2 * Fintype.card W + 4 < 2 ^ M) :
    WeaklyExpressible (PropOmega (M := M) Ω) := by
  sorry

/-- **Expressing a boolean periodized permutation** (Proposition 6.9). -/
theorem weaklyExpressible_boolPerm {W : ℕ} (v : BGroup) (hM : 2 ≤ M) :
    WeaklyExpressible (BoolPerm (W := W) (M := M) v) := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling
