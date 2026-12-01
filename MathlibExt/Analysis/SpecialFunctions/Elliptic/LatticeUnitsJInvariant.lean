/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariant
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeUnits

import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantDeterminesHomothety

/-!
# The `j`-invariants of the square and hexagonal lattices

The square lattice `ℤ + ℤi` (`PeriodPair.square`) has `j`-invariant `1728` and the hexagonal
lattice `ℤ + ℤe^{πi/3}` (`PeriodPair.hexagonal`) has `j`-invariant `0`
(`PeriodPair.jInvariant_square`, `PeriodPair.jInvariant_hexagonal`). Since the `j`-invariant
determines a lattice up to homothety (`PeriodPair.jInvariant_eq_iff_isHomothetic`), a period pair is
square if and only if `j = 1728`, and hexagonal if and only if `j = 0`
(`PeriodPair.isHomothetic_square_iff_jInvariant_eq`,
`PeriodPair.isHomothetic_hexagonal_iff_jInvariant_eq`).

The proofs use the multipliers `i` and `e^{πi/3}` of these lattices
(`MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeUnits`): by the homogeneity of the Eisenstein
invariants, the multiplier `i` forces `g₃ = 0` and the multiplier `e^{πi/3}` forces `g₂ = 0`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Graduate Texts in Mathematics 7, Springer (1973),
  Chapter VII, §3.3 (the values `j(ρ) = 0` and `j(i) = 1728`).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Complex
open scoped Real

namespace PeriodPair

/-- The square lattice `ℤ + ℤi` has `j`-invariant `1728`. -/
theorem jInvariant_square : square.jInvariant = 1728 := by
  have h3 := g₃_eq_of_lattice_eq_smul I_ne_zero I_smul_square_lattice.symm
  have hI : I⁻¹ ^ 6 = -1 := by
    rw [inv_I, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, neg_sq, I_sq]
    norm_num
  rw [hI] at h3
  have hg₃ : square.g₃ = 0 := by linear_combination h3 / 2
  have hΔ := discriminant_ne_zero square
  rw [hg₃] at hΔ
  rw [jInvariant, hg₃]
  field_simp [hΔ]
  ring

/-- The hexagonal lattice `ℤ + ℤe^{πi/3}` has `j`-invariant `0`. -/
theorem jInvariant_hexagonal : hexagonal.jInvariant = 0 := by
  have hρ0 : exp (π / 3 * I) ≠ 0 := Complex.exp_ne_zero _
  have h2 := g₂_eq_of_lattice_eq_smul hρ0 exp_pi_div_three_mul_I_smul_hexagonal_lattice.symm
  have hne : (exp (π / 3 * I))⁻¹ ^ 4 ≠ 1 := by
    rw [inv_pow, Ne, inv_eq_one]
    exact isPrimitiveRoot_exp_pi_div_three_mul_I.pow_ne_one_of_pos_of_lt (by norm_num)
      (by norm_num)
  have hg₂ : hexagonal.g₂ = 0 := by
    have : ((exp (π / 3 * I))⁻¹ ^ 4 - 1) * hexagonal.g₂ = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  rw [jInvariant, hg₂]
  simp

/-- **Square lattices and `j = 1728`.** A period pair `L` is square (homothetic to `(1, i)`) if
and only if its `j`-invariant is `1728`. -/
theorem isHomothetic_square_iff_jInvariant_eq {L : PeriodPair} :
    L.IsHomothetic square ↔ L.jInvariant = 1728 := by
  rw [← jInvariant_eq_iff_isHomothetic, jInvariant_square]

/-- **Hexagonal lattices and `j = 0`.** A period pair `L` is hexagonal (homothetic to
`(1, e^{πi/3})`) if and only if its `j`-invariant is `0`. -/
theorem isHomothetic_hexagonal_iff_jInvariant_eq {L : PeriodPair} :
    L.IsHomothetic hexagonal ↔ L.jInvariant = 0 := by
  rw [← jInvariant_eq_iff_isHomothetic, jInvariant_hexagonal]

end PeriodPair
