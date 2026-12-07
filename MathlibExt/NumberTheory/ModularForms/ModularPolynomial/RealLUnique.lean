/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.PuncturedDiscLaurent
public import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.SlashInvariant

/-!
# Products of convergent Laurent series, and uniqueness for `ModularCurve.RealL`

For `A B : LaurentSeries ℂ` convergent on the punctured unit disc
(`LaurentSeries.ConvergesOnPuncturedUnitDisc`), this file proves the product formula
`(∑ₙ Aₙ wⁿ)(∑ₙ Bₙ wⁿ) = ∑ₙ (A * B)ₙ wⁿ` for `0 < ‖w‖ < 1` and that `A * B` converges on the
punctured disc (`LaurentSeries.ConvergesOnPuncturedUnitDisc.hasSum_mul`,
`LaurentSeries.ConvergesOnPuncturedUnitDisc.mul`). Both are read off from main's
`ModularCurve.hasSum_qParam_mul_laurent`, because `q = e^{2πiτ}` covers the punctured disc.

It also links the predicate with main's `ModularCurve.RealL h A F` (for every `τ ∈ ℍ`,
`∑ₘ Aₘ q_h^m` has sum `F τ`, `q_h = e^{2πiτ/h}`): for `h > 0`, a series realizing some `F` on `ℍ`
converges on the punctured disc, and conversely. Hence two Laurent series realizing the same
function are equal (`ModularCurve.RealL.unique`).

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). Used in Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 19, in the proof of Theorem 19.17, p. 9.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane Function.Periodic

private theorem exists_qParam_eq_of_norm_lt_one {h : ℝ} (hh : 0 < h) {w : ℂ} (hw0 : w ≠ 0)
    (hw1 : ‖w‖ < 1) : ∃ τ : ℍ, qParam h τ = w :=
  ⟨⟨invQParam h w, im_invQParam_pos_of_norm_lt_one hh hw1 hw0⟩, qParam_right_inv hh.ne' hw0⟩

private theorem qParam_ne_zero_and_norm_lt_one {h : ℝ} (hh : 0 < h) (τ : ℍ) :
    qParam h τ ≠ 0 ∧ ‖qParam h τ‖ < 1 :=
  ⟨qParam_ne_zero _, norm_qParam_lt_one hh τ.im_pos⟩

namespace LaurentSeries

variable {A B : LaurentSeries ℂ}

/-- **Product of Laurent series.** For Laurent series `A`, `B` convergent on the punctured unit
disc and `0 < ‖w‖ < 1`, `∑ₙ (A * B)ₙ wⁿ` has sum `(∑ₙ Aₙ wⁿ)(∑ₙ Bₙ wⁿ)`.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). The proof is main's `ModularCurve.hasSum_qParam_mul_laurent` at a point `τ` with
`e^{2πiτ} = w`. -/
theorem ConvergesOnPuncturedUnitDisc.hasSum_mul (hA : A.ConvergesOnPuncturedUnitDisc)
    (hB : B.ConvergesOnPuncturedUnitDisc) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    HasSum (fun n : ℤ => (A * B).coeff n * w ^ n)
      ((∑' n : ℤ, A.coeff n * w ^ n) * ∑' n : ℤ, B.coeff n * w ^ n) := by
  obtain ⟨τ, rfl⟩ := exists_qParam_eq_of_norm_lt_one one_pos hw0 hw1
  have hF : ∀ σ : ℍ, HasSum (fun n : ℤ => A.coeff n * qParam 1 (σ : ℂ) ^ n)
      (∑' n : ℤ, A.coeff n * qParam 1 (σ : ℂ) ^ n) := fun σ => by
    obtain ⟨h0, h1⟩ := qParam_ne_zero_and_norm_lt_one one_pos σ
    exact ((hA.summable_norm h0 h1).of_norm).hasSum
  have hG : ∀ σ : ℍ, HasSum (fun n : ℤ => B.coeff n * qParam 1 (σ : ℂ) ^ n)
      (∑' n : ℤ, B.coeff n * qParam 1 (σ : ℂ) ^ n) := fun σ => by
    obtain ⟨h0, h1⟩ := qParam_ne_zero_and_norm_lt_one one_pos σ
    exact ((hB.summable_norm h0 h1).of_norm).hasSum
  exact ModularCurve.hasSum_qParam_mul_laurent 1 one_pos A B
    (fun σ : ℍ => ∑' n : ℤ, A.coeff n * qParam 1 (σ : ℂ) ^ n)
    (fun σ : ℍ => ∑' n : ℤ, B.coeff n * qParam 1 (σ : ℂ) ^ n) hF hG τ

/-- **Product of Laurent series**, as an equation of sums: for `A`, `B` convergent on the
punctured unit disc and `0 < ‖w‖ < 1`, `(∑ₙ Aₙ wⁿ)(∑ₙ Bₙ wⁿ) = ∑ₙ (A * B)ₙ wⁿ`.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem ConvergesOnPuncturedUnitDisc.tsum_mul_tsum (hA : A.ConvergesOnPuncturedUnitDisc)
    (hB : B.ConvergesOnPuncturedUnitDisc) {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    (∑' n : ℤ, A.coeff n * w ^ n) * (∑' n : ℤ, B.coeff n * w ^ n) =
      ∑' n : ℤ, (A * B).coeff n * w ^ n :=
  (hA.hasSum_mul hB hw0 hw1).tsum_eq.symm

/-- The product of two Laurent series convergent on the punctured unit disc is one.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem ConvergesOnPuncturedUnitDisc.mul (hA : A.ConvergesOnPuncturedUnitDisc)
    (hB : B.ConvergesOnPuncturedUnitDisc) : (A * B).ConvergesOnPuncturedUnitDisc :=
  convergesOnPuncturedUnitDisc_iff_summable.mpr fun _ hw0 hw1 =>
    (hA.hasSum_mul hB hw0 hw1).summable

/-- A Laurent series convergent on the punctured unit disc realizes its sum on `ℍ`: for `h > 0`,
`ModularCurve.RealL h A (fun τ => ∑' n, Aₙ q_h(τ)ⁿ)` with `q_h(τ) = e^{2πiτ/h}`.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem ConvergesOnPuncturedUnitDisc.realL (hA : A.ConvergesOnPuncturedUnitDisc) {h : ℝ}
    (hh : 0 < h) :
    ModularCurve.RealL h A fun τ => ∑' n : ℤ, A.coeff n * qParam h (τ : ℂ) ^ n := fun τ => by
  obtain ⟨h0, h1⟩ := qParam_ne_zero_and_norm_lt_one hh τ
  exact ((hA.summable_norm h0 h1).of_norm).hasSum

end LaurentSeries

namespace ModularCurve.RealL

variable {h : ℝ} {A B : LaurentSeries ℂ} {F : ℍ → ℂ}

/-- For `h > 0`, a Laurent series realizing a function on `ℍ` in `q_h = e^{2πiτ/h}`
(`ModularCurve.RealL h A F`) converges on the punctured unit disc.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem convergesOnPuncturedUnitDisc (hh : 0 < h) (hA : RealL h A F) :
    A.ConvergesOnPuncturedUnitDisc :=
  LaurentSeries.convergesOnPuncturedUnitDisc_iff_summable.mpr fun _ hw0 hw1 => by
    obtain ⟨τ, rfl⟩ := exists_qParam_eq_of_norm_lt_one hh hw0 hw1
    exact (hA τ).summable

/-- **Uniqueness of `q`-expansions.** For `h > 0`, two Laurent series realizing the same function
on `ℍ` in `q_h = e^{2πiτ/h}` are equal.

Source: standard; see L. V. Ahlfors, *Complex Analysis*, 3rd ed., Ch. 5, §1.3 (the Laurent
series). -/
theorem unique (hh : 0 < h) (hA : RealL h A F) (hB : RealL h B F) : A = B :=
  (hA.convergesOnPuncturedUnitDisc hh).ext_of_tsum_eq (hB.convergesOnPuncturedUnitDisc hh)
    fun _ hw0 hw1 => by
      obtain ⟨τ, rfl⟩ := exists_qParam_eq_of_norm_lt_one hh hw0 hw1
      rw [(hA τ).tsum_eq, (hB τ).tsum_eq]

end ModularCurve.RealL
