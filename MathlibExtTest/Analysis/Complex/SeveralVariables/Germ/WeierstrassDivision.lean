/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.WeierstrassDivision

@[expose] public section

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables MvPowerSeries

/-! The series `z₁² + w` in `ℂ²` is regular of order `2` in `z₁`. -/

example : IsRegularInZ1 (X 0 ^ 2 + X 1 : MvPowerSeries (Fin 2) ℂ) 2 := by
  have hX0 : ∀ j, coeff (Finsupp.cons j 0) (X 0 ^ 2 : MvPowerSeries (Fin 2) ℂ) =
      if j = 2 then 1 else 0 := fun j => by
    rw [← coeff_z1Coeff, z1Coeff_X_zero_pow]
    split_ifs <;> simp
  have hX1 : ∀ j, coeff (Finsupp.cons j 0) (X 1 : MvPowerSeries (Fin 2) ℂ) = 0 := fun j => by
    rw [coeff_X, ite_eq_right]
    intro h
    have := DFunLike.congr_fun h (Fin.succ 0)
    rw [Finsupp.cons_succ] at this
    simp at this
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [map_add, hX0, hX1, ite_eq_right (by omega), add_zero]
  · rw [map_add, hX0, hX1, ite_eq_left rfl, add_zero]
    exact one_ne_zero

/-! Division of convergent germs by a germ regular of order `k` in `z₁`: the quotient and the
remainder are unique, and the remainder is a polynomial in `z₁` of degree `< k` whose coefficients
are convergent germs in the other variables. -/

example {n k : ℕ} {g : holomorphicGerms (n + 1)} (hg : holomorphicGerms.IsRegularInZ1 g k)
    (f : holomorphicGerms (n + 1)) :
    ∃ q r : holomorphicGerms (n + 1), (∀ j, k ≤ j → z1Coeff (holomorphicGerms.taylorMap r) j = 0) ∧
      (∀ j, ∃ a : holomorphicGerms n,
        holomorphicGerms.taylorMap a = z1Coeff (holomorphicGerms.taylorMap r) j) ∧
      f = q * g + r := by
  obtain ⟨q, r, hr, hf⟩ := holomorphicGerms.exists_weierstrass_division hg f
  exact ⟨q, r, hr, holomorphicGerms.exists_taylorMap_eq_z1Coeff r, hf⟩

example {n k : ℕ} {g : holomorphicGerms (n + 1)} (hg : holomorphicGerms.IsRegularInZ1 g k)
    (f : holomorphicGerms (n + 1)) :
    ∃! qr : holomorphicGerms (n + 1) × holomorphicGerms (n + 1),
      (∀ j, k ≤ j → z1Coeff (holomorphicGerms.taylorMap qr.2) j = 0) ∧ f = qr.1 * g + qr.2 :=
  holomorphicGerms.existsUnique_weierstrass_division hg f

/-! A germ regular of order `k` in `z₁` is not a zero divisor against germs of degree `< k`: if
`q g` has degree `< k` in `z₁`, then `q = 0`. -/

example {n k : ℕ} {g q : holomorphicGerms (n + 1)} (hg : holomorphicGerms.IsRegularInZ1 g k)
    (h : ∀ j, k ≤ j → z1Coeff (holomorphicGerms.taylorMap (q * g)) j = 0) : q = 0 := by
  have h0 : ∀ j, k ≤ j → z1Coeff (holomorphicGerms.taylorMap (0 : holomorphicGerms (n + 1))) j
      = 0 := fun j _ => by simp
  exact (holomorphicGerms.weierstrass_division_unique hg h0 h (by ring)).1

/-! Shrinking a polyradius makes the norm of `w₀ + z₁³` smaller than `R₀²`: this series has no
pure power `z₁ʲ` with `j ≤ 2`. -/

example {R₀ : Fin 2 → ℝ} (hR₀ : ∀ i, 0 < R₀ i) :
    ∃ R : Fin 2 → ℝ, (∀ i, 0 < R i) ∧ (∀ i, R i ≤ R₀ i) ∧
      l1Norm R (MvPowerSeries.X 1 + MvPowerSeries.X 0 ^ 3 : MvPowerSeries (Fin 2) ℂ) < R 0 ^ 2 := by
  refine exists_polyradius_l1Norm_lt hR₀
    ((hasL1Bound_X 1 R₀).add (fun i => (hR₀ i).le) (hasL1Bound_X_zero_pow R₀ 3)) fun j hj => ?_
  rw [map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X_pow,
    ite_eq_right fun h => by
      have h1 := DFunLike.congr_fun h 1
      rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Finsupp.cons_succ] at h1
      simp at h1,
    ite_eq_right fun h => by have := DFunLike.congr_fun h 0; simp at this; omega, add_zero]

end MathlibExtTest.SeveralComplexVariables
