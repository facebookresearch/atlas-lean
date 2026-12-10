/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PosDef.MinkowskiReduced

/-!
# The entries of a Minkowski-reduced form

Let `Y = (y_{ij})` be a real `g × g` matrix that is reduced in the sense of Minkowski
(`Matrix.IsMinkowskiReduced`): for every `k` and every `ξ ∈ ℤ^g` with `gcd(ξ_k, …, ξ_g) = 1`,
`ᵗξ Y ξ ≥ y_{kk}`. This module proves the two classical bounds on its entries:

* `Matrix.IsMinkowskiReduced.pos_and_monotone_diag`: for `Y` positive definite and `g ≥ 1`,
  `0 < y_{11} ≤ y_{22} ≤ ⋯ ≤ y_{gg}`; the monotonicity alone,
  `Matrix.IsMinkowskiReduced.monotone_diag`, needs no positivity;
* `Matrix.IsMinkowskiReduced.two_mul_abs_apply_le_and_abs_apply_le_half_min`: for `Y` positive
  definite, `2 |y_{kl}| ≤ y_{kk}` for `k < l`, and so `|y_{ij}| ≤ ½ min(y_{ii}, y_{jj})` for
  `i ≠ j`; for the first bound symmetry suffices
  (`Matrix.IsMinkowskiReduced.two_mul_abs_apply_le`).

Indices are zero-based (`Fin g`), so `Y 0 0` is `y_{11}`. Both statements are those of S. David,
*Fonctions thêta et points de torsion des variétés abéliennes*, Compositio Math. 78 (1991),
121–160, §6, p. 157, for a matrix that satisfies condition (S.3), stated there without proof. The
reduction condition is the characterization of Minkowski-reduced bases in P. Q. Nguyen and
D. Stehlé, *Low-dimensional lattice basis reduction revisited*, ACM Trans. Algorithms 5 (2009),
§2.2, Lemma 2.2.1, p. 6, for the Gram matrix `Y` of a basis.
-/

public section

namespace Matrix.IsMinkowskiReduced

variable {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}

/-- An integral vector with a coordinate `1` at an index `l ≥ k` satisfies the gcd condition of
`Matrix.IsMinkowskiReduced` at `k`. -/
private theorem gcd_filter_eq_one {k l : Fin g} (hkl : k ≤ l) {ξ : Fin g → ℤ} (hξ : ξ l = 1) :
    (Finset.univ.filter (k ≤ ·)).gcd ξ = 1 := by
  have hd : (Finset.univ.filter (k ≤ ·)).gcd ξ ∣ 1 := hξ ▸ Finset.gcd_dvd (by simp [hkl])
  have hnn : 0 ≤ (Finset.univ.filter (k ≤ ·)).gcd ξ := by
    rw [← Finset.normalize_gcd, ← Int.abs_eq_normalize]
    exact abs_nonneg _
  exact Int.eq_one_of_dvd_one hnn hd

/-- The value of `ξ ↦ ᵗξ Y ξ` at `e_l + s e_k`. -/
private theorem quad_single_add_single (k l : Fin g) (s : ℤ) :
    (Int.cast ∘ (Pi.single l 1 + Pi.single k s : Fin g → ℤ) : Fin g → ℝ) ⬝ᵥ
        Y *ᵥ (Int.cast ∘ (Pi.single l 1 + Pi.single k s : Fin g → ℤ)) =
      Y l l + s * Y l k + s * Y k l + s * s * Y k k := by
  have h : (Int.cast ∘ (Pi.single l 1 + Pi.single k s : Fin g → ℤ) : Fin g → ℝ) =
      Pi.single l 1 + Pi.single k (s : ℝ) := by
    ext i
    simp [Pi.single_apply]
  rw [h]
  simp [add_dotProduct, dotProduct_add, mulVec_add, mulVec_single, single_dotProduct]
  ring

/-- **The diagonal of a reduced form is nondecreasing**, without positivity: for a real `g × g`
matrix `Y` that is reduced in the sense of Minkowski, `y_{kk} ≤ y_{ll}` for `k ≤ l`.

The vector `ξ = e_l` has `ξ_l = 1`, so `gcd(ξ_k, …, ξ_g) = 1`, and the reduction condition at `k`
gives `y_{kk} ≤ ᵗe_l Y e_l = y_{ll}`. -/
theorem monotone_diag (hR : Y.IsMinkowskiReduced) : Monotone fun k : Fin g ↦ Y k k := by
  intro k l hkl
  have h := hR k (Pi.single l 1 + Pi.single l 0) (gcd_filter_eq_one hkl (by simp))
  rw [quad_single_add_single] at h
  simpa using h

/-- **The diagonal of a reduced form is nondecreasing.** Let `g ≥ 1` and let `Y = (y_{ij})` be a
positive definite real symmetric `g × g` matrix that is reduced in the sense of Minkowski
(`Matrix.IsMinkowskiReduced`). Then

$$0 < y_{11} \le y_{22} \le \dots \le y_{gg};$$

in zero-based indices, `0 < Y 0 0` and `k ↦ Y k k` is monotone.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, p. 157 (for `y` satisfying (S.3), `0 < y₁ ≤ ⋯ ≤ y_g`, stated
without proof). -/
theorem pos_and_monotone_diag [NeZero g] (hR : Y.IsMinkowskiReduced) (hY : Y.PosDef) :
    0 < Y 0 0 ∧ Monotone fun k : Fin g ↦ Y k k :=
  ⟨hY.diag_pos, hR.monotone_diag⟩

/-- **Off-diagonal entries of a reduced form**, first bound: for a real symmetric `g × g` matrix
`Y = (y_{ij})` that is reduced in the sense of Minkowski, `2 |y_{kl}| ≤ y_{kk}` for `k < l`.

For `ε = ±1`, the vector `ξ = e_l + ε e_k` has `ξ_l = 1` and `ξ_j = 0` for `j > l`, so the
reduction condition at `l` gives `y_{ll} + 2 ε y_{kl} + y_{kk} ≥ y_{ll}`. -/
theorem two_mul_abs_apply_le (hR : Y.IsMinkowskiReduced) (hY : Y.IsSymm) {k l : Fin g}
    (hkl : k < l) : 2 * |Y k l| ≤ Y k k := by
  have hsymm : Y l k = Y k l := hY.apply k l
  have hξ : ∀ s : ℤ, (Pi.single l 1 + Pi.single k s : Fin g → ℤ) l = 1 := fun s ↦ by
    simp [hkl.ne']
  have h1 := hR l _ (gcd_filter_eq_one le_rfl (hξ 1))
  have h2 := hR l _ (gcd_filter_eq_one le_rfl (hξ (-1)))
  rw [quad_single_add_single, hsymm] at h1 h2
  push_cast at h1 h2
  rcases abs_cases (Y k l) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **Off-diagonal entries of a reduced form.** Let `Y = (y_{ij})` be a positive definite real
symmetric `g × g` matrix that is reduced in the sense of Minkowski (`Matrix.IsMinkowskiReduced`).
Then

$$2 \, |y_{kl}| \le y_{kk} \qquad (k < l),$$

and so `|y_{ij}| ≤ ½ min(y_{ii}, y_{jj})` for all `i ≠ j`.

The second bound follows from the first, the symmetry of `Y` and the monotonicity of the diagonal
(`Matrix.IsMinkowskiReduced.monotone_diag`): for `k < l`, `y_{kk}` is the smaller of the two
diagonal entries.

Source: S. David, *Fonctions thêta et points de torsion des variétés abéliennes*, Compositio
Math. 78 (1991), 121–160, §6, p. 157 (for `y` satisfying (S.3), `|y_{i,j}| ≤ ½ y_i`, stated
without proof). -/
theorem two_mul_abs_apply_le_and_abs_apply_le_half_min (hR : Y.IsMinkowskiReduced)
    (hY : Y.PosDef) :
    (∀ {k l : Fin g}, k < l → 2 * |Y k l| ≤ Y k k) ∧
      ∀ {i j : Fin g}, i ≠ j → |Y i j| ≤ min (Y i i) (Y j j) / 2 := by
  have hS : Y.IsSymm := hY.isHermitian.isSymm
  refine ⟨fun hkl ↦ hR.two_mul_abs_apply_le hS hkl, fun {i j} hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · rw [min_eq_left (hR.monotone_diag h.le)]
    linarith [hR.two_mul_abs_apply_le hS h]
  · rw [min_eq_right (hR.monotone_diag h.le), ← hS.apply i j]
    linarith [hR.two_mul_abs_apply_le hS h]

end Matrix.IsMinkowskiReduced
