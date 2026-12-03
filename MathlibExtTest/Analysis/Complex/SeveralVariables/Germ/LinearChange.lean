/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.LinearChange

@[expose] public section

open Filter Topology

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables holomorphicGerms

/-! Composing with a linear map is computed on representatives, and the evaluation at the origin
is unchanged. -/

example {m n : ℕ} (L : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ)) (g : holomorphicGerms n) :
    evalAtZero (comap L g) = evalAtZero g := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_ofAnalyticAt g
  rw [comap_ofAnalyticAt, evalAtZero_ofAnalyticAt, evalAtZero_ofAnalyticAt, Function.comp_apply,
    map_zero]

/-! A linear change of coordinates induces a ring automorphism of `𝒪_{ℂⁿ,0}`; in particular it
preserves units and the maximal ideal. -/

example {n : ℕ} (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) (g : holomorphicGerms n) :
    IsUnit (comapEquiv A g) ↔ IsUnit g :=
  isUnit_map_iff (comapEquiv A) g

example {n : ℕ} (A : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) (g : holomorphicGerms n) :
    (comapEquiv A).symm (comapEquiv A g) = g :=
  (comapEquiv A).symm_apply_apply g

/-! Every nonzero germ is regular in `z₁` after a linear change of coordinates, of order equal to
the order of its Taylor series; so the Weierstrass division theorem applies after a change of
coordinates. -/

example {n : ℕ} {g : holomorphicGerms (n + 1)} (hg : g ≠ 0) (f : holomorphicGerms (n + 1)) :
    ∃ (A : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ)) (k : ℕ) (q r : holomorphicGerms (n + 1)),
      (k : ℕ∞) = (taylorMap g).order ∧
      (∀ j, k ≤ j → z1Coeff (taylorMap r) j = 0) ∧ comapEquiv A f = q * comapEquiv A g + r := by
  obtain ⟨A, k, hreg, hk⟩ := exists_isRegularInZ1_comapEquiv hg
  obtain ⟨q, r, hr, hdiv⟩ := exists_weierstrass_division hreg (comapEquiv A f)
  exact ⟨A, k, q, r, hk, hr, hdiv⟩

/-! The coefficient of `z₁ʲ w⁰` only involves derivatives along the `z₁`-axis. -/

example {n : ℕ} (f : (Fin (n + 1) → ℂ) → ℂ) :
    taylorCoeff f (Finsupp.cons 0 0) = f 0 := by
  rw [taylorCoeff_cons_zero, iteratedFDeriv_zero_apply]
  simp

end MathlibExtTest.SeveralComplexVariables
