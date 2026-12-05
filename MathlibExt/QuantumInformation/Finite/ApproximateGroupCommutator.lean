/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

/-!
# Approximating a group commutator

For finite complex unitary matrices, two perturbations of operator norm less than `Δ`
change the group commutator by less than the polynomial of Dawson and Nielsen's Lemma 1
when both original factors are within `δ` of the identity. For `Δ ≤ 1` and
`δ ≤ K * √Δ` with `K ≥ 0`, this gives an explicit bound proportional to `Δ * √Δ`.

The proof factors the group commutator minus the identity as the additive commutator
of the two matrices times the product of their inverses. Subtracting the identity
from either argument of the additive commutator does not change it. This keeps the
small factors visible without expanding the four-factor perturbation.

## References

* Christopher M. Dawson and Michael A. Nielsen, *The Solovay-Kitaev algorithm*,
  Quantum Information and Computation 6 (2006), 81–95, Section 4.2, Lemma 1,
  equations (14)–(15), https://doi.org/10.26421/qic6.1-6 (https://arxiv.org/abs/quant-ph/0505030).
-/

open scoped Matrix.Norms.L2Operator commutatorElement

namespace MathlibExt.QuantumInformation.Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem norm_mul_sub_swap_le (a b : Matrix ι ι ℂ) :
    ‖a * b - b * a‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  calc
    _ ≤ ‖a * b‖ + ‖b * a‖ := norm_sub_le _ _
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

private theorem norm_unitary_mul_sub_mul_le (u v u' v' : Matrix.unitaryGroup ι ℂ) :
    ‖(↑(u * v) : Matrix ι ι ℂ) - ↑(u' * v')‖ ≤
      ‖(u : Matrix ι ι ℂ) - ↑u'‖ + ‖(v : Matrix ι ι ℂ) - ↑v'‖ := by
  rw [show (↑(u * v) : Matrix ι ι ℂ) - ↑(u' * v') =
    ((u : Matrix ι ι ℂ) - ↑u') * ↑v + ↑u' * ((v : Matrix ι ι ℂ) - ↑v') by
      simp only [Submonoid.coe_mul]
      noncomm_ring]
  simpa only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul] using
    norm_add_le (((u : Matrix ι ι ℂ) - ↑u') * (v : Matrix ι ι ℂ))
      ((u' : Matrix ι ι ℂ) * ((v : Matrix ι ι ℂ) - ↑v'))

private theorem coe_commutatorElement_sub_one (u v : Matrix.unitaryGroup ι ℂ) :
    (↑⁅u, v⁆ : Matrix ι ι ℂ) - 1 =
      ((u : Matrix ι ι ℂ) * (v : Matrix ι ι ℂ) - (v : Matrix ι ι ℂ) * (u : Matrix ι ι ℂ)) *
        (↑(u⁻¹ * v⁻¹) : Matrix ι ι ℂ) := by
  have h : (v * u) * (u⁻¹ * v⁻¹) = 1 := by simp [mul_assoc]
  calc
    _ = (↑(u * v) : Matrix ι ι ℂ) * ↑(u⁻¹ * v⁻¹) - ↑(v * u) * ↑(u⁻¹ * v⁻¹) := by
      rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, h]
      simp [commutatorElement_def, mul_assoc]
    _ = _ := by simp only [sub_mul, Submonoid.coe_mul]

private theorem norm_mul_unitary_sub_mul_unitary_le (a b : Matrix ι ι ℂ)
    (p q : Matrix.unitaryGroup ι ℂ) :
    ‖a * (p : Matrix ι ι ℂ) - b * (q : Matrix ι ι ℂ)‖ ≤
      ‖a - b‖ + ‖a‖ * ‖(p : Matrix ι ι ℂ) - ↑q‖ := by
  let P : Matrix ι ι ℂ := p
  let Q : Matrix ι ι ℂ := q
  change ‖a * P - b * Q‖ ≤ ‖a - b‖ + ‖a‖ * ‖P - Q‖
  rw [show a * P - b * Q = (a - b) * Q + a * (P - Q) by noncomm_ring]
  calc
    _ ≤ ‖(a - b) * Q‖ + ‖a * (P - Q)‖ := norm_add_le _ _
    _ = ‖a - b‖ + ‖a * (P - Q)‖ := by rw [CStarRing.norm_mul_coe_unitary (a - b) q]
    _ ≤ _ := add_le_add le_rfl (norm_mul_le _ _)

/-- **Approximating a group commutator.** Let `V`, `W`, `V'`, and `W'` be complex unitary
matrices on a common finite index type with decidable equality. Suppose the operator-norm
distances from `V` to `V'` and from `W` to `W'` are strictly less than `Δ`, and those from the
identity to `V` and `W` are strictly less than `δ`. Then the operator-norm distance between
`VWV*W*` and `V'W'V'*W'*` is strictly less than
`8 * Δ * δ + 4 * Δ * δ^2 + 8 * Δ^2 + 4 * Δ^3 + Δ^4`.
Moreover, for every `K ≥ 0`, if `Δ ≤ 1` and `δ ≤ K * √Δ`, the distance is strictly less than
`(8 * K + 4 * K^2 + 13) * Δ * √Δ`. This is Dawson and Nielsen, *The Solovay-Kitaev algorithm*,
Section 4.2, Lemma 1 and equations (14)–(15), with an explicit constant for (15). -/
public theorem norm_commutatorElement_sub_lt
    (V W V' W' : Matrix.unitaryGroup ι ℂ) (Δ δ : ℝ)
    (hV : ‖(V : Matrix ι ι ℂ) - ↑V'‖ < Δ) (hW : ‖(W : Matrix ι ι ℂ) - ↑W'‖ < Δ)
    (hV₁ : ‖1 - (V : Matrix ι ι ℂ)‖ < δ) (hW₁ : ‖1 - (W : Matrix ι ι ℂ)‖ < δ) :
    let err := ‖(↑⁅V, W⁆ : Matrix ι ι ℂ) - ↑⁅V', W'⁆‖
    err < 8 * Δ * δ + 4 * Δ * δ ^ 2 + 8 * Δ ^ 2 + 4 * Δ ^ 3 + Δ ^ 4 ∧
      ∀ K : ℝ, 0 ≤ K → Δ ≤ 1 → δ ≤ K * Real.sqrt Δ →
        err < (8 * K + 4 * K ^ 2 + 13) * Δ * Real.sqrt Δ := by
  intro err
  let v : Matrix ι ι ℂ := V
  let w : Matrix ι ι ℂ := W
  let v' : Matrix ι ι ℂ := V'
  let w' : Matrix ι ι ℂ := W'
  let a := v * w - w * v
  let a' := v' * w' - w' * v'
  let p := V⁻¹ * W⁻¹
  let p' := V'⁻¹ * W'⁻¹
  have hΔ : 0 < Δ := (norm_nonneg _).trans_lt hV
  have hδ : 0 < δ := (norm_nonneg _).trans_lt hV₁
  have hv : ‖v - 1‖ ≤ δ := by rw [norm_sub_rev]; exact hV₁.le
  have hw : ‖w - 1‖ ≤ δ := by rw [norm_sub_rev]; exact hW₁.le
  have hw' : ‖w' - 1‖ ≤ δ + Δ := by
    calc
      _ ≤ ‖w' - w‖ + ‖w - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [norm_sub_rev w' w, add_comm δ Δ]; exact add_le_add hW.le hw
  have hvv' : ‖v - v'‖ ≤ Δ := hV.le
  have hww' : ‖w - w'‖ ≤ Δ := hW.le
  have ha : ‖a‖ ≤ 2 * δ ^ 2 := by
    rw [show a = (v - 1) * (w - 1) - (w - 1) * (v - 1) by dsimp only [a]; noncomm_ring]
    calc
      _ ≤ 2 * ‖v - 1‖ * ‖w - 1‖ := norm_mul_sub_swap_le _ _
      _ ≤ 2 * δ * δ := by gcongr
      _ = _ := by ring
  have haa' : ‖a - a'‖ ≤ 4 * Δ * δ + 2 * Δ ^ 2 := by
    rw [show a - a' = ((v - v') * (w' - 1) - (w' - 1) * (v - v')) +
      ((v - 1) * (w - w') - (w - w') * (v - 1)) by
        dsimp only [a, a']
        noncomm_ring]
    calc
      _ ≤ 2 * ‖v - v'‖ * ‖w' - 1‖ + 2 * ‖v - 1‖ * ‖w - w'‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_sub_swap_le _ _) (norm_mul_sub_swap_le _ _))
      _ ≤ 2 * Δ * (δ + Δ) + 2 * δ * Δ := by gcongr
      _ = _ := by ring
  have norm_inv_sub_inv (u u' : Matrix.unitaryGroup ι ℂ) :
      ‖(↑u⁻¹ : Matrix ι ι ℂ) - ↑u'⁻¹‖ = ‖(u : Matrix ι ι ℂ) - ↑u'‖ := by
    change ‖star (u : Matrix ι ι ℂ) - star (u' : Matrix ι ι ℂ)‖ = _
    rw [← star_sub, norm_star]
  have hpp' : ‖(p : Matrix ι ι ℂ) - ↑p'‖ ≤ 2 * Δ := by
    calc
      _ ≤ ‖v - v'‖ + ‖w - w'‖ := by
        simpa only [norm_inv_sub_inv] using norm_unitary_mul_sub_mul_le V⁻¹ W⁻¹ V'⁻¹ W'⁻¹
      _ ≤ _ := by linarith
  have herr : err ≤ 4 * Δ * δ + 2 * Δ ^ 2 + 4 * Δ * δ ^ 2 := by
    have heq : (↑⁅V, W⁆ : Matrix ι ι ℂ) - ↑⁅V', W'⁆ =
        a * (p : Matrix ι ι ℂ) - a' * (p' : Matrix ι ι ℂ) := by
      have h := congrArg₂ (fun x y : Matrix ι ι ℂ ↦ x - y)
        (coe_commutatorElement_sub_one V W) (coe_commutatorElement_sub_one V' W')
      simpa only [sub_sub_sub_cancel_right] using h
    calc
      err = ‖a * (p : Matrix ι ι ℂ) - a' * (p' : Matrix ι ι ℂ)‖ := congrArg norm heq
      _ ≤ ‖a - a'‖ + ‖a‖ * ‖(p : Matrix ι ι ℂ) - ↑p'‖ :=
        norm_mul_unitary_sub_mul_unitary_le a a' p p'
      _ ≤ (4 * Δ * δ + 2 * Δ ^ 2) + (2 * δ ^ 2) * (2 * Δ) := by gcongr
      _ = _ := by ring
  have hpoly : err < 8 * Δ * δ + 4 * Δ * δ ^ 2 + 8 * Δ ^ 2 + 4 * Δ ^ 3 + Δ ^ 4 :=
    herr.trans_lt (by
      nlinarith [mul_pos hΔ hδ, sq_nonneg Δ, pow_nonneg hΔ.le 3, pow_nonneg hΔ.le 4])
  refine ⟨hpoly, ?_⟩
  intro K hK hΔ₁ hδK
  have hΔsq : Δ ^ 2 ≤ Δ := by nlinarith [mul_nonneg hΔ.le (sub_nonneg.mpr hΔ₁)]
  have hΔsqrt : Δ ≤ Real.sqrt Δ := Real.le_sqrt_of_sq_le hΔsq
  have hΔcube : Δ ^ 3 ≤ Δ := by
    calc
      _ = Δ ^ 2 * Δ := by ring
      _ ≤ Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hΔ₁ (sq_nonneg Δ)
      _ ≤ _ := by simpa only [mul_one] using hΔsq
  have hδsq : δ ^ 2 ≤ K ^ 2 * Real.sqrt Δ := by
    calc
      _ ≤ (K * Real.sqrt Δ) ^ 2 := pow_le_pow_left₀ hδ.le hδK 2
      _ = K ^ 2 * Δ := by rw [mul_pow, Real.sq_sqrt hΔ.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hΔsqrt (sq_nonneg K)
  calc
    err < Δ * (8 * δ + 4 * δ ^ 2 + 8 * Δ + 4 * Δ ^ 2 + Δ ^ 3) :=
      hpoly.trans_eq (by ring)
    _ ≤ Δ * (8 * (K * Real.sqrt Δ) + 4 * (K ^ 2 * Real.sqrt Δ) +
        8 * Real.sqrt Δ + 4 * Real.sqrt Δ + Real.sqrt Δ) := by
      gcongr
      · exact hΔsq.trans hΔsqrt
      · exact hΔcube.trans hΔsqrt
    _ = _ := by ring

end MathlibExt.QuantumInformation.Finite
