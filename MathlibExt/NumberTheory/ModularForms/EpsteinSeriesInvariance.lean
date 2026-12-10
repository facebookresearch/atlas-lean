/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Epstein
public import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# Invariance of the Epstein zeta function under `SL₂(ℤ)`

For `w` in the upper half-plane, `γ ∈ SL₂(ℤ)` and every `s`, the Epstein series
`Z(w, s) = ∑_{(m, n) ≠ 0} Im(w)^s / |m + nw|^{2s}` (`MetaMathlibExt.epsteinSeries`) satisfies
`Z(γw, s) = Z(w, s)` (`MetaMathlibExt.epsteinSeries_smul`), through the bijection
`MetaMathlibExt.latticeEquiv γ` of the nonzero pairs of integers.

## References

* H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 22
  (notes by B. Mirza).
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane
open scoped MatrixGroups

namespace MetaMathlibExt

/-- The map $(m, n) \mapsto (m d + n b,\ m c + n a)$ of $\mathbb{Z}^2$ for
$\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$. -/
def latticeMap (γ : SL(2, ℤ)) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * γ 1 1 + p.2 * γ 0 1, p.1 * γ 1 0 + p.2 * γ 0 0)

/-- `latticeMap γ⁻¹` is a right inverse of `latticeMap γ`. -/
theorem latticeMap_latticeMap_inv (γ : SL(2, ℤ)) (p : ℤ × ℤ) :
    latticeMap γ (latticeMap γ⁻¹ p) = p := by
  have hdet := γ.2
  rw [Matrix.det_fin_two] at hdet
  simp only [latticeMap, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ext
  · linear_combination p.1 * hdet
  · linear_combination p.2 * hdet

/-- `latticeMap γ⁻¹` is a left inverse of `latticeMap γ`. -/
theorem latticeMap_inv_latticeMap (γ : SL(2, ℤ)) (p : ℤ × ℤ) :
    latticeMap γ⁻¹ (latticeMap γ p) = p := by
  simpa using latticeMap_latticeMap_inv γ⁻¹ p

/-- `latticeMap γ` maps nonzero pairs to nonzero pairs. -/
theorem latticeMap_ne_zero (γ : SL(2, ℤ)) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    latticeMap γ p ≠ (0, 0) := by
  intro h
  apply hp
  rw [← latticeMap_inv_latticeMap γ p, h]
  simp [latticeMap]

/-- `latticeMap γ` as a bijection of the nonzero pairs of integers. -/
def latticeEquiv (γ : SL(2, ℤ)) : {p : ℤ × ℤ // p ≠ (0, 0)} ≃ {p : ℤ × ℤ // p ≠ (0, 0)} where
  toFun p := ⟨latticeMap γ p, latticeMap_ne_zero γ p.2⟩
  invFun p := ⟨latticeMap γ⁻¹ p, latticeMap_ne_zero γ⁻¹ p.2⟩
  left_inv p := Subtype.ext (latticeMap_inv_latticeMap γ p)
  right_inv p := Subtype.ext (latticeMap_latticeMap_inv γ p)

/-- For $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $w$ in the upper half-plane,
$|m + n \gamma w|^2 / \operatorname{Im}(\gamma w) = |m' + n' w|^2 / \operatorname{Im}(w)$ with
$(m', n')$ the image of $(m, n)$ under `latticeMap γ`: both numerator and denominator are divided by
$|c w + d|^2$. The proof uses the identity $m + n \gamma w = (m' + n' w) / (c w + d)$, which needs
$c w + d \ne 0$. -/
theorem normSq_div_im_smul (γ : SL(2, ℤ)) (w : ℍ) (p : ℤ × ℤ) :
    Complex.normSq ((p.1 : ℂ) + (p.2 : ℂ) * ((γ • w : ℍ) : ℂ)) / (γ • w : ℍ).im =
      Complex.normSq (((latticeMap γ p).1 : ℂ) + ((latticeMap γ p).2 : ℂ) * (w : ℂ)) / w.im := by
  set D : ℂ := (γ 1 0 : ℂ) * w + γ 1 1 with hD
  have hD0 : D ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero
      (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) w
    simpa [UpperHalfPlane.denom, hD] using this
  have hnD : 0 < Complex.normSq D := Complex.normSq_pos.2 hD0
  have him : (γ • w : ℍ).im = w.im / Complex.normSq D := by
    rw [ModularGroup.im_smul_eq_div_normSq]
    simp [UpperHalfPlane.denom, hD]
  have hcoe : ((γ • w : ℍ) : ℂ) = ((γ 0 0 : ℂ) * w + γ 0 1) / D := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [hD]
  have hnum : (p.1 : ℂ) + (p.2 : ℂ) * ((γ • w : ℍ) : ℂ) =
      (((latticeMap γ p).1 : ℂ) + ((latticeMap γ p).2 : ℂ) * (w : ℂ)) / D := by
    rw [hcoe, eq_div_iff hD0, add_mul, mul_assoc, div_mul_cancel₀ _ hD0]
    simp only [latticeMap, Int.cast_add, Int.cast_mul, hD]
    ring
  rw [hnum, him, Complex.normSq_div]
  have hw := w.im_pos
  field_simp

/-- **Invariance of the Epstein terms.** The term of $Z(\gamma w, s)$ at $(m, n)$ is the term of
$Z(w, s)$ at the image of $(m, n)$ under `latticeMap γ`, for every $s$. -/
theorem epsteinTerm_smul (γ : SL(2, ℤ)) (w : ℍ) (s : ℂ) (p : ℤ × ℤ) :
    epsteinTerm ((γ • w : ℍ) : ℂ) s p = epsteinTerm (w : ℂ) s (latticeMap γ p) := by
  rw [epsteinTerm_eq, epsteinTerm_eq, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im,
    normSq_div_im_smul γ w p]

/-- **Invariance of the Epstein zeta function under $\mathrm{SL}_2(\mathbb{Z})$.** For $w$ in the
upper half-plane, $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $s \in \mathbb{C}$,
$Z(\gamma w, s) = Z(w, s)$, where
$Z(w, s) = \sum_{(m, n) \ne (0, 0)} \operatorname{Im}(w)^s |m + n w|^{-2s}$ is
`MetaMathlibExt.epsteinSeries`. The map $(m, n) \mapsto (m d + n b,\ m c + n a)$ is a bijection of
the nonzero pairs, under which the terms agree; the identity holds for the series as defined, for
every $s$. That the series converges absolutely for $\operatorname{Re}(s) > 1$ is a separate fact,
not proved here (it follows from `MetaMathlibExt.summable_norm_oggTerm` by swapping coordinates and
restricting to nonzero pairs).

Source: H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture
22 (notes by B. Mirza): "$G$, as a function of $z$ satisfies $G(\frac{az + b}{cz + d}, s) = G(z, s)$
for all $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$", for
$G(z, s) = \sum' y^s / |m z + n|^{2s}$ on $\operatorname{Re}(s) > 1$. -/
theorem epsteinSeries_smul (γ : SL(2, ℤ)) (w : ℍ) (s : ℂ) :
    epsteinSeries ((γ • w : ℍ) : ℂ) s = epsteinSeries (w : ℂ) s := by
  rw [epsteinSeries, epsteinSeries]
  conv_rhs => rw [← (latticeEquiv γ).tsum_eq]
  exact tsum_congr fun p => epsteinTerm_smul γ w s p

end MetaMathlibExt

end
