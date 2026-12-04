/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import Mathlib.RingTheory.Valuation.Discrete.Basic

/-!
# Integer order for `ℤᵐ⁰`-valued valuations

For a field `K` and a valuation `v : Valuation K ℤᵐ⁰` with value group
`ℤᵐ⁰ = WithZero (Multiplicative ℤ)`, the discrete integer order of a unit
`u : Kˣ` is `ord_v(u) = -log(v u) ∈ ℤ`.  The map `Additive Kˣ →+ ℤ`
sending `x ↦ -log(v (x.toMul))` is a group homomorphism, evaluated on
units as the discrete order.

The normalization satisfies `v u = exp(-ord_v(u))` when `v u ≠ 0`, hence
`ord_v(u) = 0 ↔ v u = 1`, `0 < ord_v(u) ↔ v u < 1`, and
`ord_v(u) < 0 ↔ 1 < v u`.  The order is multiplicative, sends `-1` to `0`,
and for a surjective rank-one discrete valuation takes value `1` on any
uniformizer.  This provides a reusable integer-order interface for discrete
valuations, supporting general constructions of tame residues and valuation
subring membership.
-/

@[expose] public section

open scoped WithZero
open Additive

namespace Valuation

variable {K : Type*} [Field K]

section OrderHom

variable (v : Valuation K ℤᵐ⁰)

/-- The integer order as an additive homomorphism `Additive Kˣ →+ ℤ`.

For `v : Valuation K ℤᵐ⁰`, sends `x : Additive Kˣ` to `-log(v (x.toMul))`.
Its evaluation on `ofMul u` is `ord_v(u) = -log(v u)`, the discrete
valuation order normalizing `v u = exp(-ord_v(u))`. -/
noncomputable def discreteOrderHom : Additive Kˣ →+ ℤ where
  toFun x := -WithZero.log (v x.toMul)
  map_zero' := by
    have : (0 : Additive Kˣ).toMul = (1 : Kˣ) := toMul_zero
    calc
      -WithZero.log (v (0 : Additive Kˣ).toMul) = -WithZero.log (v (1 : Kˣ)) := by
        rw [this]
      _ = -WithZero.log (1 : ℤᵐ⁰) := by
        have : v (1 : Kˣ) = (1 : ℤᵐ⁰) := by
          calc v (1 : Kˣ) = v ((1 : Kˣ).val) := rfl
            _ = v (1 : K) := rfl
            _ = 1 := map_one v
        rw [this]
      _ = 0 := by simp only [WithZero.log_one, neg_zero]
  map_add' x y := by
    have hx : v x.toMul ≠ 0 := ne_zero_of_unit v x.toMul
    have hy : v y.toMul ≠ 0 := ne_zero_of_unit v y.toMul
    have h_to : (x + y).toMul = x.toMul * y.toMul := toMul_add x y
    have h_v : v (x + y).toMul = v x.toMul * v y.toMul := by
      calc v (x + y).toMul = v ((x + y).toMul.val) := rfl
        _ = v ((x.toMul * y.toMul : Kˣ).val) := by rw [h_to]
        _ = v (x.toMul.val * y.toMul.val) := rfl
        _ = v x.toMul.val * v y.toMul.val := map_mul v _ _
        _ = v x.toMul * v y.toMul := rfl
    calc -WithZero.log (v (x + y).toMul) = -WithZero.log (v x.toMul * v y.toMul) := by
          rw [h_v]
      _ = -(WithZero.log (v x.toMul) + WithZero.log (v y.toMul)) := by
          rw [WithZero.log_mul hx hy]
      _ = -WithZero.log (v x.toMul) + -WithZero.log (v y.toMul) := by
          rw [neg_add]

/-- Evaluation of the order homomorphism on `ofMul u` equals `-log(v u)`. -/
@[simp]
theorem discreteOrderHom_ofMul (u : Kˣ) :
    discreteOrderHom v (ofMul u) = -WithZero.log (v u) := rfl

/-- Discrete integer order of a unit `u : Kˣ` for `v : Valuation K ℤᵐ⁰`.

Defined as `discreteOrderHom v (ofMul u) = -log(v u)`.  This is `0` exactly
when `v u = 1`, positive when `v u < 1`, and additive on multiplication. -/
noncomputable def discreteOrder (u : Kˣ) : ℤ :=
  discreteOrderHom v (ofMul u)

/-- Unfolded form of `discreteOrder`: `ord_v(u) = -log(v u)`. -/
theorem discreteOrder_eq (u : Kˣ) :
    discreteOrder v u = -WithZero.log (v u) := rfl

end OrderHom

section Properties

variable (v : Valuation K ℤᵐ⁰)

/-- The valuation `v : K → ℤᵐ⁰` sends `-1 : Kˣ` to `1`. -/
theorem val_neg_one : v (-1 : Kˣ) = 1 := by
  calc v (-1 : Kˣ) = v ((-1 : Kˣ).val) := rfl
    _ = v (-1 : K) := rfl
    _ = v (1 : K) := map_neg v (1 : K)
    _ = 1 := map_one v

/-- Integer order of `1 : Kˣ` is `0`. -/
@[simp]
theorem discreteOrder_one : discreteOrder v 1 = 0 := by
  have h1 : v (1 : Kˣ) = (1 : ℤᵐ⁰) := by
    calc v (1 : Kˣ) = v ((1 : Kˣ).val) := rfl
      _ = v (1 : K) := rfl
      _ = 1 := map_one v
  simp only [discreteOrder_eq, h1, WithZero.log_one, neg_zero]

/-- Multiplicativity: `ord_v(u₁ * u₂) = ord_v(u₁) + ord_v(u₂)`. -/
@[simp]
theorem discreteOrder_mul (u₁ u₂ : Kˣ) :
    discreteOrder v (u₁ * u₂) = discreteOrder v u₁ + discreteOrder v u₂ := by
  change discreteOrderHom v (ofMul (u₁ * u₂)) = _
  rw [ofMul_mul]
  exact (discreteOrderHom v).map_add _ _

/-- Order of an inverse: `ord_v(u⁻¹) = -ord_v(u)`. -/
@[simp]
theorem discreteOrder_inv (u : Kˣ) :
    discreteOrder v u⁻¹ = -discreteOrder v u := by
  change discreteOrderHom v (ofMul u⁻¹) = _
  rw [ofMul_inv]
  exact (discreteOrderHom v).map_neg _

/-- Order of an integer power: `ord_v(u ^ n) = n • ord_v(u)`. -/
@[simp]
theorem discreteOrder_zpow (u : Kˣ) (n : ℤ) :
    discreteOrder v (u ^ n) = n • discreteOrder v u := by
  change discreteOrderHom v (ofMul (u ^ n)) = _
  rw [ofMul_zpow]
  exact (discreteOrderHom v).map_zsmul _ _

/-- `ord_v(u) = 0` iff `v u = 1`, i.e. `u` is a unit in the valuation subring. -/
theorem discreteOrder_eq_zero_iff {v : Valuation K ℤᵐ⁰} {u : Kˣ} :
    discreteOrder v u = 0 ↔ v u = 1 := by
  have hv : v u ≠ 0 := ne_zero_of_unit v u
  constructor
  · intro h
    have hlog : WithZero.log (v u) = 0 := neg_eq_zero.mp h
    calc v u = WithZero.exp (WithZero.log (v u)) := (WithZero.exp_log hv).symm
      _ = WithZero.exp 0 := by rw [hlog]
      _ = 1 := WithZero.exp_zero
  · intro h
    simp only [discreteOrder_eq, h, WithZero.log_one, neg_zero]

/-- Integer order of `-1 : Kˣ` is `0`. -/
@[simp]
theorem discreteOrder_neg_one : discreteOrder v (-1 : Kˣ) = 0 := by
  rw [discreteOrder_eq_zero_iff]
  exact val_neg_one v

/-- If `v u = exp(-1)` then `ord_v(u) = 1`. This normalizes uniformizers. -/
theorem discreteOrder_eq_one_of_val_eq_exp_neg_one {u : Kˣ}
    (h : v u = WithZero.exp (-1 : ℤ)) : discreteOrder v u = 1 := by
  simp only [discreteOrder_eq, h, WithZero.log_exp, neg_neg]

/-- Converse normalization for discrete order: an order-one field unit has
valuation `exp (-1)`. -/
theorem val_eq_exp_neg_one_of_discreteOrder_eq_one (u : Kˣ)
    (h : discreteOrder v u = 1) : v u = WithZero.exp (-1 : ℤ) := by
  have hv : v u ≠ 0 := ne_zero_of_unit v u
  have hlog : WithZero.log (v u) = (-1 : ℤ) := by
    rw [discreteOrder_eq] at h
    have hneg := congrArg Neg.neg h
    simpa only [neg_neg] using hneg
  calc
    v u = WithZero.exp (WithZero.log (v u)) := (WithZero.exp_log hv).symm
    _ = WithZero.exp (-1 : ℤ) := by rw [hlog]

/-- A field unit has discrete order one exactly when its valuation is
`exp (-1)`. -/
theorem discreteOrder_eq_one_iff {u : Kˣ} :
    discreteOrder v u = 1 ↔ v u = WithZero.exp (-1 : ℤ) :=
  ⟨val_eq_exp_neg_one_of_discreteOrder_eq_one v u,
    discreteOrder_eq_one_of_val_eq_exp_neg_one v⟩

/-- Positivity criterion: `0 < ord_v(u) ↔ v u < 1`. -/
theorem zero_lt_discreteOrder_iff {v : Valuation K ℤᵐ⁰} {u : Kˣ} :
    0 < discreteOrder v u ↔ v u < 1 := by
  have hv : v u ≠ 0 := ne_zero_of_unit v u
  have h1 : (1 : ℤᵐ⁰) ≠ 0 := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_ne_zero
  calc
    0 < discreteOrder v u ↔ 0 < -WithZero.log (v u) := by rw [discreteOrder_eq]
    _ ↔ WithZero.log (v u) < 0 := neg_pos
    _ ↔ WithZero.log (v u) < WithZero.log 1 := by rw [WithZero.log_one]
    _ ↔ v u < 1 := WithZero.log_lt_log hv h1

/-- Nonnegativity criterion: `0 ≤ ord_v(u) ↔ v u ≤ 1`. -/
theorem zero_le_discreteOrder_iff {v : Valuation K ℤᵐ⁰} {u : Kˣ} :
    0 ≤ discreteOrder v u ↔ v u ≤ 1 := by
  have hv : v u ≠ 0 := ne_zero_of_unit v u
  have h1 : (1 : ℤᵐ⁰) ≠ 0 := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_ne_zero
  calc
    0 ≤ discreteOrder v u ↔ 0 ≤ -WithZero.log (v u) := by rw [discreteOrder_eq]
    _ ↔ WithZero.log (v u) ≤ 0 := neg_nonneg
    _ ↔ WithZero.log (v u) ≤ WithZero.log 1 := by rw [WithZero.log_one]
    _ ↔ v u ≤ 1 := WithZero.log_le_log hv h1

/-- Negativity criterion: `ord_v(u) < 0 ↔ 1 < v u`. -/
theorem discreteOrder_lt_zero_iff {v : Valuation K ℤᵐ⁰} {u : Kˣ} :
    discreteOrder v u < 0 ↔ 1 < v u := by
  have hv : v u ≠ 0 := ne_zero_of_unit v u
  have h1 : (1 : ℤᵐ⁰) ≠ 0 := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_ne_zero
  calc
    discreteOrder v u < 0 ↔ -WithZero.log (v u) < 0 := by rw [discreteOrder_eq]
    _ ↔ 0 < WithZero.log (v u) := neg_lt_zero
    _ ↔ WithZero.log 1 < WithZero.log (v u) := by rw [WithZero.log_one]
    _ ↔ 1 < v u := WithZero.log_lt_log h1 hv

/-- Nonpositivity criterion: `ord_v(u) ≤ 0 ↔ 1 ≤ v u`. -/
theorem discreteOrder_le_zero_iff {v : Valuation K ℤᵐ⁰} {u : Kˣ} :
    discreteOrder v u ≤ 0 ↔ 1 ≤ v u := by
  have hv : v u ≠ 0 := ne_zero_of_unit v u
  have h1 : (1 : ℤᵐ⁰) ≠ 0 := by
    rw [← WithZero.exp_zero]
    exact WithZero.exp_ne_zero
  calc
    discreteOrder v u ≤ 0 ↔ -WithZero.log (v u) ≤ 0 := by rw [discreteOrder_eq]
    _ ↔ 0 ≤ WithZero.log (v u) := neg_nonpos
    _ ↔ WithZero.log 1 ≤ WithZero.log (v u) := by rw [WithZero.log_one]
    _ ↔ 1 ≤ v u := WithZero.log_le_log h1 hv

end Properties

section Discrete

variable (v : Valuation K ℤᵐ⁰)

/-- For a surjective rank-one discrete valuation, a uniformizer has order `1`.

If `v : Valuation K ℤᵐ⁰` is discrete rank-one and surjective onto `ℤᵐ⁰`,
and `π : K` is a uniformizer with `π ≠ 0`, then `ord_v(Units.mk0 π _) = 1`.
This uses that the chosen generator equals `exp(-1)` under surjectivity. -/
theorem isUniformizer_discreteOrder_eq_one_of_surjective
    [hv : v.IsRankOneDiscrete] (hsurj : Function.Surjective v)
    {π : K} (hπ_ne : π ≠ 0) (hπ : v.IsUniformizer π) :
    discreteOrder v (Units.mk0 π hπ_ne) = 1 := by
  have hgen := hv.generator_eq_exp_neg_one_of_surjective hsurj
  have h_val : v π = WithZero.exp (-1 : ℤ) := by
    calc v π = (hv.generator : ℤᵐ⁰) := hπ
      _ = (Units.mk0 (WithZero.exp (-1 : ℤ) : ℤᵐ⁰) WithZero.exp_ne_zero : ℤᵐ⁰ˣ).val := by
          rw [hgen]
      _ = WithZero.exp (-1 : ℤ) := rfl
  have hv_eq : v (Units.mk0 π hπ_ne : Kˣ) = v π := rfl
  calc discreteOrder v (Units.mk0 π hπ_ne) = -WithZero.log (v π) := by
        rw [discreteOrder_eq, hv_eq]
    _ = -WithZero.log (WithZero.exp (-1 : ℤ)) := by rw [h_val]
    _ = 1 := by simp only [WithZero.log_exp, neg_neg]

end Discrete

end Valuation
