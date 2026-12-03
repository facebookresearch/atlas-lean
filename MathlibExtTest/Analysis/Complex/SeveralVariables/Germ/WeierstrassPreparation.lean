/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.WeierstrassPreparation
import Mathlib.Tactic.ComputeDegree

@[expose] public section

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables holomorphicGerms MvPowerSeries

/-! The Taylor series of the germ of `z₁² + a(w) z₁` has `a` as its coefficient of `z₁`, and no
terms of degree `≥ 3` in `z₁`. -/

example {n : ℕ} (a : holomorphicGerms n) :
    z1Coeff (taylorMap (polyEmbed (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X))) 1 =
      taylorMap a := by
  rw [z1Coeff_taylorMap_polyEmbed]
  simp

example {n : ℕ} (a : holomorphicGerms n) {j : ℕ} (hj : 3 ≤ j) :
    z1Coeff (taylorMap (polyEmbed (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X))) j = 0 := by
  refine z1Coeff_taylorMap_polyEmbed_eq_zero (k := 3) ?_ hj
  compute_degree!

/-! The embedding of polynomials over `𝒪ₙ` in `𝒪ₙ₊₁` is injective. -/

example {n : ℕ} {P Q : Polynomial (holomorphicGerms n)} (h : polyEmbed P = polyEmbed Q) : P = Q :=
  polyEmbed_injective h

/-! **Weierstrass preparation.** A germ regular of order `k` in `z₁` is a unit times a Weierstrass
polynomial of degree `k`, in a unique way. -/

example {n k : ℕ} {g : holomorphicGerms (n + 1)} (hg : IsRegularInZ1 g k) :
    ∃! uP : holomorphicGerms (n + 1) × Polynomial (holomorphicGerms n),
      IsUnit uP.1 ∧ IsWeierstrassPolynomial uP.2 k ∧ g = uP.1 * polyEmbed uP.2 := by
  obtain ⟨u, P, hu, hP, hg'⟩ := exists_weierstrass_preparation hg
  refine ⟨(u, P), ⟨hu, hP, hg'⟩, fun ⟨u', P'⟩ ⟨hu', hP', hg''⟩ => ?_⟩
  obtain ⟨rfl, rfl⟩ := weierstrass_preparation_unique hg hu' hu hP' hP hg'' hg'
  rfl

/-! After a linear change of coordinates, every nonzero germ is a unit times a Weierstrass
polynomial whose degree is the order of vanishing of the germ. -/

example {n : ℕ} {g : holomorphicGerms (n + 1)} (hg : g ≠ 0) :
    ∃ (A : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ)) (k : ℕ) (u : holomorphicGerms (n + 1))
      (P : Polynomial (holomorphicGerms n)), (k : ℕ∞) = (taylorMap g).order ∧ IsUnit u ∧
      IsWeierstrassPolynomial P k ∧ comapEquiv A g = u * polyEmbed P := by
  obtain ⟨A, k, hreg, hk⟩ := exists_isRegularInZ1_comapEquiv hg
  obtain ⟨u, P, hu, hP, h⟩ := exists_weierstrass_preparation hreg
  exact ⟨A, k, u, P, hk, hu, hP, h⟩

end MathlibExtTest.SeveralComplexVariables
