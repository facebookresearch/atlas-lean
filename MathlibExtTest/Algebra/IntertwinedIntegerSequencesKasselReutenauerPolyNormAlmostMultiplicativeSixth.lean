/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.IntertwinedIntegerSequencesKasselReutenauerPolyNormAlmostMultiplicativeSixth
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sixth-root norm identities on coprime pairs

These tests exercise the five ordered residue pairs at a concrete primitive sixth root.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*, Journal of Integer
Sequences 29 (2026), Article 26.4.4, Proposition 2.3 (`jis-2026-26.4.4-prop-3`).
-/

open Polynomial MetaMathlibExt

namespace MathlibExtTest.Algebra
namespace IntertwinedIntegerSequencesKasselReutenauerPolyNormAlmostMultiplicativeSixth

private noncomputable def sixthRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)

private theorem sixthRoot_primitive : IsPrimitiveRoot sixthRoot 6 :=
  Complex.isPrimitiveRoot_exp 6 (by decide)

example :
    ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 9)‖ *
      ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 13)‖ =
        ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 117)‖ := by
  exact (kasselReutenauerPoly_norm_almost_multiplicative_sixth sixthRoot sixthRoot_primitive
    9 13 (by decide) (by decide) (by decide)).1 (Or.inl ⟨rfl, rfl⟩)

example :
    ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 13)‖ *
      ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 25)‖ =
        ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 325)‖ := by
  exact (kasselReutenauerPoly_norm_almost_multiplicative_sixth sixthRoot sixthRoot_primitive
    13 25 (by decide) (by decide) (by decide)).1 (Or.inr (Or.inl ⟨rfl, rfl⟩))

example :
    ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 13)‖ *
      ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 5)‖ =
        ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 65)‖ := by
  exact (kasselReutenauerPoly_norm_almost_multiplicative_sixth sixthRoot sixthRoot_primitive
    13 5 (by decide) (by decide) (by decide)).1 (Or.inr (Or.inr ⟨rfl, rfl⟩))

example :
    ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 9)‖ *
      ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 5)‖ =
        2 * ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 45)‖ := by
  exact (kasselReutenauerPoly_norm_almost_multiplicative_sixth sixthRoot sixthRoot_primitive
    9 5 (by decide) (by decide) (by decide)).2.1 (⟨rfl, rfl⟩)

example :
    ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 5)‖ *
      ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 17)‖ =
        4 * ‖aeval (sixthRoot + sixthRoot⁻¹) (kasselReutenauerPoly 85)‖ := by
  exact (kasselReutenauerPoly_norm_almost_multiplicative_sixth sixthRoot sixthRoot_primitive
    5 17 (by decide) (by decide) (by decide)).2.2 (⟨rfl, rfl⟩)

end IntertwinedIntegerSequencesKasselReutenauerPolyNormAlmostMultiplicativeSixth
end MathlibExtTest.Algebra
