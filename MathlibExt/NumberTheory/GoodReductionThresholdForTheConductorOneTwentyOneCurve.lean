/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.Data.ZMod.Basic
import Mathlib

/-! # A good model after ramification of degree divisible by three -/

namespace MetaMathlibExt

open WeierstrassCurve

private def original (K : Type*) [Field K] : WeierstrassCurve K :=
  ⟨0, 5 / 4, 0, -2, -7⟩

private theorem disc (K : Type*) [Field K] [CharZero K] : (original K).Δ = -(11 : K) ^ 4 := by
  norm_num [original, Δ, b₂, b₄, b₆, b₈]

private theorem translated {K : Type*} [Field K] [CharZero K] (u : Kˣ) :
    let z := 11 / (u : K) ^ 3
    let C : VariableChange K := ⟨u, 6, 0, 0⟩
    C • original K = ⟨0, 7 * z * u / 4, 0, z ^ 2 * (u : K) ^ 2, 2 * z ^ 2⟩ ∧
      (C • original K).Δ = -z ^ 4 := by
  intro z C
  constructor
  · ext <;> simp [C, z, original, variableChange_def, Units.val_inv_eq_inv_val] <;>
        field_simp <;>
      ring
  · rw [variableChange_Δ, disc]; change _ = -(11 / (u : K) ^ 3) ^ 4
    simp [C, Units.val_inv_eq_inv_val]; ring

private theorem valuation_rules {K : Type*} [Field K] [CharZero K] (v : K → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y) :
    (∀ (x : K), x ≠ 0 → ∀ n : ℕ, v (x ^ n) = (n : ℤ) * v x) ∧
      (∀ x : K, x ≠ 0 → v x⁻¹ = -v x) ∧ (∀ x : K, x ≠ 0 → v (-x) = v x) := by
  have h1 := hm 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1
  have h1' : v 1 = 0 := by omega
  have minus := hm (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
  simp only [neg_mul_neg, one_mul, h1'] at minus
  refine ⟨?_, ?_, ?_⟩
  · intro x hx n;
    induction n with
    | zero => simp [h1']
    | succ n ih => rw [pow_succ, hm _ _ (pow_ne_zero _ hx) hx, ih]; push_cast; ring
  · intro x hx; have h := hm x x⁻¹ hx (inv_ne_zero hx); rw [mul_inv_cancel₀ hx, h1'] at h;
    omega
  · intro x hx; rw [← neg_one_mul x, hm _ _ (neg_ne_zero.mpr one_ne_zero) hx]; omega

/-- **A sharp ramification threshold for good reduction at eleven**

For the conductor-121 curve $y^2=x^3+\tfrac54x^2-2x-7$, of discriminant $-11^4$, an integral model
with unit discriminant over an extension of the eleven-adic field exists exactly when three divides
the ramification index. Use its normalized integer valuation, its valuation ring and a uniformizer.
The order of eleven is the ramification index and four is a unit. Translation of $x$ by six and
scaling by an element $u$ of valuation $e/3$, where $e$ is the ramification index, gives the
explicit good equation. When its cube is eleven, the reduced equation has twelve points over the
field of eleven elements, including infinity, and its Frobenius trace from point counting is zero.

Source: Tim Dokchitser, [Notes on the parity conjecture](https://arxiv.org/pdf/1009.5389#page=39),
Example 8.14, p. 39, gives the equation and good reduction after adjoining a cube root of eleven.
The converse, the change of variables and the finite point count are derived here. -/
public theorem good_reduction_threshold_for_the_conductor_one_twenty_one_curve {K : Type*}
    [Field K] [CharZero K] (O : Subring K) (v : K → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (hO : ∀ x : K, x ≠ 0 → (x ∈ O ↔ 0 ≤ v x)) (π : Kˣ) (hπ : v π = 1) (h4 : v 4 = 0)
    (he : 0 < v 11) :
    let W : WeierstrassCurve K := ⟨0, 5 / 4, 0, -2, -7⟩
    W.Δ = -(11 : K) ^ 4 ∧
      ((∃ C : VariableChange K,
            ∃ M : WeierstrassCurve O, M.map O.subtype = C • W ∧ IsUnit M.Δ) ↔
          (3 : ℤ) ∣ v 11) ∧
        (∀ u : Kˣ,
            let z := 11 / (u : K) ^ 3
            let C : VariableChange K := ⟨u, 6, 0, 0⟩
            C • W = ⟨0, 7 * z * u / 4, 0, z ^ 2 * (u : K) ^ 2, 2 * z ^ 2⟩ ∧
              (C • W).Δ = -z ^ 4) ∧
          (1 + Nat.card { P : ZMod 11 × ZMod 11 // P.2 ^ 2 = P.1 ^ 3 + 2 }) = 12 := by
  intro W
  obtain ⟨pw, iv, ng⟩ := valuation_rules v hm
  have un (y : K) (hy : y ≠ 0) (vy : v y = 0) : ∃ a : Oˣ, (a.val : K) = y := by
    have hyO := (hO y hy).mpr vy.ge
    have hiO := (hO _ (inv_ne_zero hy)).mpr (by rw [iv _ hy, vy]; simp)
    exact
      ⟨⟨⟨y, hyO⟩, ⟨y⁻¹, hiO⟩, Subtype.ext (mul_inv_cancel₀ hy),
          Subtype.ext (inv_mul_cancel₀ hy)⟩,
        rfl⟩
  refine ⟨disc K, ?_, translated, ?_⟩
  · constructor
    · rintro ⟨C, M, e, hu⟩
      let d := hu.unit
      have hn : (d.val : K) ≠ 0 := (Units.map O.subtype.toMonoidHom d).ne_zero
      have hneg : v (d.val : K) = 0 := by
        have A := (hO _ hn).mp d.val.prop
        have B := (hO _ (Units.map O.subtype.toMonoidHom d⁻¹).ne_zero).mp d.inv.prop
        have one := hm 1 1 one_ne_zero one_ne_zero
        have prod : (d.val : K) * (d.inv : K) = 1 := congrArg Subtype.val d.val_inv
        have eq := hm _ _ hn (Units.map O.subtype.toMonoidHom d⁻¹).ne_zero
        change v ((d.val : K) * (d.inv : K)) = v (d.val : K) + v (d.inv : K) at eq
        change 0 ≤ v (d.inv : K) at B
        rw [prod] at eq; rw [one_mul] at one; omega
      have eq := congrArg WeierstrassCurve.Δ e
      rw [map_Δ, variableChange_Δ, show W.Δ = _ from disc K] at eq
      change (M.Δ : K) = _ at eq
      rw [show (d.val : K) = _ from congrArg Subtype.val hu.unit_spec, eq] at hneg
      rw [hm _ _ (pow_ne_zero _ C.u⁻¹.ne_zero) (by norm_num), pw _ C.u⁻¹.ne_zero,
        Units.val_inv_eq_inv_val, iv _ C.u.ne_zero, ng _ (by norm_num),
        pw _ (by norm_num)] at hneg
      exact ⟨v C.u, by omega⟩
    · rintro ⟨k, hk⟩
      let u := π ^ k
      have hk0 : 0 ≤ k := by omega
      have vk : v (u : K) = k := by lift k to ℕ using hk0; simp [u, pw _ π.ne_zero, hπ]
      let z := 11 / (u : K) ^ 3
      have nz : z ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ u.ne_zero)
      have vz : v z = 0 := by
        dsimp only [z]
        rw [div_eq_mul_inv, hm _ _ (by norm_num) (inv_ne_zero (pow_ne_zero _ u.ne_zero)),
          iv _ (pow_ne_zero _ u.ne_zero), pw _ u.ne_zero, vk, hk];
        ring
      obtain ⟨a, ha⟩ := un z nz vz
      obtain ⟨four, hfour⟩ := un 4 (by norm_num) h4
      let b : O := ⟨u, (hO _ u.ne_zero).mpr (vk ▸ hk0)⟩
      let M : WeierstrassCurve O :=
        ⟨0, 7 * a.val * b * four.inv, 0, a.val ^ 2 * b ^ 2, 2 * a.val ^ 2⟩
      let C : VariableChange K := ⟨u, 6, 0, 0⟩
      have U := translated u
      change C • W = _ ∧ (C • W).Δ = -z ^ 4 at U
      have Mmap : M.map O.subtype = C • W := by
        have f := congrArg Subtype.val four.val_inv
        change (four.val : K) * (four.inv : K) = 1 at f
        rw [hfour] at f
        have fi : (four.inv : K) = (4 : K)⁻¹ := by
          apply (mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0)); simpa using f
        rw [U.1]; ext
        · rfl
        · change (7 : K) * a.val * (u : K) * (four.inv : K) = 7 * z * (u : K) / 4
          rw [ha, fi, div_eq_mul_inv]
        · rfl
        · change (a.val : K) ^ 2 * (u : K) ^ 2 = z ^ 2 * (u : K) ^ 2; rw [ha]
        · change 2 * (a.val : K) ^ 2 = 2 * z ^ 2; rw [ha]
      refine ⟨C, M, Mmap, ?_⟩
      have E := congrArg WeierstrassCurve.Δ Mmap
      rw [map_Δ, U.2] at E
      have eql : M.Δ = -a.val ^ 4 := Subtype.ext (by simpa [ha] using E)
      rw [eql]; exact (a.isUnit.pow _).neg
  · rw [Nat.card_eq_fintype_card]; decide +kernel

end MetaMathlibExt
