/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib

/-! # The conductor-ninety-one pair under finite base change -/

namespace MetaMathlibExt

open WeierstrassCurve Finset

private def curve (b : Bool) (R : Type*) [CommRing R] : WeierstrassCurve R :=
  if b then ⟨0, 1, 1, 13, 42⟩ else ⟨0, 1, 1, -7, 5⟩

private theorem invs (b : Bool) (R : Type*) [CommRing R] :
    (curve b R).Δ = (if b then -(91 ^ 3) else -91) ∧
      (curve b R).c₄ = (if b then -608 else 352) :=
  by cases b <;> constructor <;> norm_num [curve, Δ, b₂, b₄, b₆, b₈, c₄]

private theorem minimalScale {K : Type*} [Field K] (O : Subring K) (b : Bool)
    (C : VariableChange K) (M : WeierstrassCurve O) (h : M.map O.subtype = C • curve b K) :
    ((C.u⁻¹ : Kˣ) : K) ^ 12 ∈ O := by
  let u : K := ((C.u⁻¹ : Kˣ) : K)
  have E := congrArg WeierstrassCurve.Δ h
  have H := congrArg WeierstrassCurve.c₄ h
  rw [map_Δ, variableChange_Δ, (invs b K).1] at E
  rw [map_c₄, variableChange_c₄, (invs b K).2] at H
  change (M.Δ : K) = u ^ 12 * (if b then -(91 ^ 3) else -91) at E
  change (M.c₄ : K) = u ^ 4 * (if b then -608 else 352) at H
  change u ^ 12 ∈ O
  let a : ℤ := if b then 630449 else 1
  let d : ℤ := if b then -188034059 else 479277
  have eq : u ^ 12 = (a : K) * (M.c₄ : K) ^ 3 + (d : K) * (M.Δ : K) := by
    rw [E, H]
    cases b <;> norm_num [a, d] <;> ring
  rw [eq];
  exact
    O.add_mem (O.mul_mem (intCast_mem O _) (O.pow_mem M.c₄.prop _))
      (O.mul_mem (intCast_mem O _) M.Δ.prop)

private def singular {k : Type*} [CommRing k] (W : WeierstrassCurve k) (x y : k) :=
  y ^ 2 + y = x ^ 3 + x ^ 2 + W.a₄ * x + W.a₆ ∧ 3 * x ^ 2 + 2 * x + W.a₄ = 0 ∧ 2 * y + 1 = 0

private theorem concrete (b : Bool) :
    (∀ x y : ZMod 7, singular (curve b _) x y ↔ x = (if b then 5 else 0) ∧ y = 3) ∧
      (∀ x y : ZMod 13, singular (curve b _) x y ↔ x = (if b then 0 else 5) ∧ y = 6) ∧
        (∀ t : ZMod 7,
            t ^ 2 = 3 * (if b then 5 else 0) + 1 ↔
              t = (if b then 3 else 1) ∨ t = (if b then 4 else 6)) ∧
          (∀ t : ZMod 13,
            t ^ 2 = 3 * (if b then 0 else 5) + 1 ↔
              t = (if b then 1 else 4) ∨ t = (if b then 12 else 9)) :=
  by cases b <;> unfold singular curve <;> decide +kernel

/-- **Tamagawa products for the two curves of conductor ninety-one**

For the two minimal equations $y^2+y=x^3+x^2-7x+5$ and $y^2+y=x^3+x^2+13x+42$ the discriminants are
$-91$ and $-91^3$. At both bad primes the singular point has two distinct rational tangents. Over
any extension the inverse scaling factor to the twelfth power remains integral for every integral
change of model. Thus neither discriminant can be improved. Under the split multiplicative Tamagawa
and sign rules, the local numbers are the ramification index and three times that index. The
quotient of finite products is three to the number of primes over seven and thirteen, and the two
global signs agree.

Source: Tim Dokchitser, [Notes on the parity conjecture](https://arxiv.org/pdf/1009.5389#page=5),
§1.3, pp. 5–6. The equations are the given isogenous pair; the two values at thirteen and the
products after base change are computed directly here. -/
public theorem conductor_ninety_one_isogeny_tamagawa_products (b : Bool) :
    let W (R : Type) [CommRing R] : WeierstrassCurve R :=
      if b then ⟨0, 1, 1, 13, 42⟩ else ⟨0, 1, 1, -7, 5⟩
    let node (k : Type) [CommRing k] (x y : k) :=
      y ^ 2 + y = x ^ 3 + x ^ 2 + (W k).a₄ * x + (W k).a₆ ∧
        3 * x ^ 2 + 2 * x + (W k).a₄ = 0 ∧ 2 * y + 1 = 0
    (W ℤ).Δ = (if b then -(91 ^ 3) else -91) ∧
      (W ℤ).c₄ = (if b then -608 else 352) ∧
        (∀ {K : Type} [Field K] (O : Subring K) (C : VariableChange K)
            (M : WeierstrassCurve O),
            M.map O.subtype = C • W K → ((C.u⁻¹ : Kˣ) : K) ^ 12 ∈ O) ∧
          (∀ x y : ZMod 7, node _ x y ↔ x = (if b then 5 else 0) ∧ y = 3) ∧
            (∀ x y : ZMod 13, node _ x y ↔ x = (if b then 0 else 5) ∧ y = 6) ∧
              (∀ t : ZMod 7,
                  t ^ 2 = 3 * (if b then 5 else 0) + 1 ↔
                    t = (if b then 3 else 1) ∨ t = (if b then 4 else 6)) ∧
                (∀ t : ZMod 13,
                    t ^ 2 = 3 * (if b then 0 else 5) + 1 ↔
                      t = (if b then 1 else 4) ∨ t = (if b then 12 else 9)) ∧
                  ∀ (g h r : ℕ) (e₇ : Fin g → ℕ) (e₁₃ : Fin h → ℕ),
                    let ord (p : ℕ) (d : ℤ) := padicValNat p d.natAbs
                    ((∏ i, e₇ i * ord 7 (W ℤ).Δ) * (∏ i, e₁₃ i * ord 13 (W ℤ).Δ)) =
                        (if b then 3 ^ (g + h) else 1) * (∏ i, e₇ i) * (∏ i, e₁₃ i) ∧
                      (-1 : ℤ) ^ r * (∏ _ : Fin g, (-1 : ℤ)) * (∏ _ : Fin h, (-1 : ℤ)) =
                        (-1) ^ (r + g + h) := by
  intro W node
  obtain ⟨N, T, S, U⟩ := concrete b
  refine
    ⟨(invs b ℤ).1, (invs b ℤ).2, fun {K} inst O C M h ↦ @minimalScale K inst O b C M h, N, T,
      S, U, ?_⟩
  intro g h r e f ord
  have h7 : ord 7 (W ℤ).Δ = (if b then 3 else 1) := by cases b <;> decide +kernel
  have h13 : ord 13 (W ℤ).Δ = (if b then 3 else 1) := by cases b <;> decide +kernel
  constructor
  · simp only [h7, h13, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    cases b <;> simp [pow_add]; ring
  · simp [pow_add]

end MetaMathlibExt
