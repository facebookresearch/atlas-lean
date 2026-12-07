/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ScreenJacobiRaychaudhuri

import MathlibExt.Analysis.ODE.RiccatiLifespan

/-!
# Focal points of a `2 × 2` matrix Jacobi equation

Let `J : ℝ → Matrix (Fin 2) (Fin 2) ℝ` solve the matrix Jacobi equation `J'' = -R J` on
`[a, a + 2 / |θ₀|]`, with `R` symmetric and `trace R ≥ 0`, vanishing Wronskian
`J'ᵀ J - Jᵀ J'` at `a`, and initial expansion `θ₀ = trace (J' J⁻¹) < 0` at `a`. Then `det J`
vanishes at some time of `(a, a + 2 / |θ₀|]`. This is the matrix estimate used for null
focusing in four-dimensional spacetime. Constructing the screen Jacobi matrix from a null
normal geodesic and identifying its singular times with focal points are separate steps.

The proof combines the Raychaudhuri inequality `θ' ≤ -θ² / 2` of
`MathlibExt.Analysis.ODE.ScreenJacobiRaychaudhuri`, which holds while `J` stays invertible,
with the scalar lifespan estimate `riccati_sub_lt_of_neg` of
`MathlibExt.Analysis.ODE.RiccatiLifespan`. The bound is attained by `J t = (1 - t) • 1`, with
`R = 0`, `a = 0` and `θ₀ = -2`, whose determinant vanishes first at `t = 1`.

## Reference

* E. Witten, *Light Rays, Singularities, and All That*, §§5.4–5.6,
  <https://arxiv.org/abs/1901.03928>.
-/

@[expose] public section

open Set Matrix

namespace ScreenJacobi

/-- **Focal point of a matrix Jacobi equation.** Let `J` and `R` be real `2 × 2` matrix-valued
functions. Suppose `J'' = -R J` holds entrywise, with velocity `J'`, on `[a, a + 2 / |θ₀|]`,
where `R` is symmetric with `trace R ≥ 0`. If the Wronskian `J'ᵀ J - Jᵀ J'` vanishes at `a`
and the initial expansion `trace (J' J⁻¹)` at `a` is `θ₀ < 0`, then `det J` vanishes at some
time in `(a, a + 2 / |θ₀|]`. -/
theorem exists_det_eq_zero {J J' R : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {a θ₀ : ℝ}
    (hθ : (J' a * (J a)⁻¹).trace = θ₀) (hθ₀ : θ₀ < 0)
    (hJ : ∀ t ∈ Icc a (a + 2 / |θ₀|), ∀ i j, HasDerivAt (fun r ↦ J r i j) (J' t i j) t)
    (hJ' : ∀ t ∈ Icc a (a + 2 / |θ₀|), ∀ i j,
      HasDerivAt (fun r ↦ J' r i j) (-(R t * J t) i j) t)
    (hRs : ∀ t ∈ Icc a (a + 2 / |θ₀|), (R t)ᵀ = R t)
    (hR : ∀ t ∈ Icc a (a + 2 / |θ₀|), 0 ≤ (R t).trace)
    (hW : (J' a)ᵀ * J a = (J a)ᵀ * J' a) :
    ∃ t ∈ Ioc a (a + 2 / |θ₀|), (J t).det = 0 := by
  set T := a + 2 / |θ₀| with hT
  have haT : a ≤ T := le_add_of_nonneg_right (div_nonneg zero_le_two (abs_nonneg _))
  have ha : a ∈ Icc a T := ⟨le_rfl, haT⟩
  -- `det J a ≠ 0`, since otherwise `J a⁻¹ = 0` and the expansion at `a` would vanish.
  have hdeta : (J a).det ≠ 0 := by
    intro h
    have hinv : (J a)⁻¹ = 0 :=
      nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact h)
    rw [hinv, Matrix.mul_zero, trace_zero] at hθ
    exact hθ₀.ne hθ.symm
  by_contra! hno
  have hdet : ∀ t ∈ Icc a T, (J t).det ≠ 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · exact h ▸ hdeta
    · exact hno t ⟨h, ht.2⟩
  have key := fun t (ht : t ∈ Icc a T) ↦
    raychaudhuri_le_of_mem ordConnected_Icc hJ hJ' hRs hR ha hW ht (hdet t ht)
  have hlt := riccati_sub_lt_of_neg (u := fun r ↦ (J' r * (J r)⁻¹).trace)
    (v := fun t ↦ -(R t).trace - (J' t * (J t)⁻¹ * (J' t * (J t)⁻¹)).trace) two_pos
    (by simpa [hθ] using hθ₀)
    (fun t ht ↦ (key t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (key t (Ioo_subset_Icc_self ht)).1)
    (fun t ht ↦ (key t (Ioo_subset_Icc_self ht)).2)
  simp only [hθ, hT, add_sub_cancel_left, lt_self_iff_false] at hlt

end ScreenJacobi
