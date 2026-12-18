/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.PositionalMacWilliams
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Independent indeterminates and coordinate-sensitive substitutions -/

namespace Cslib.CodingTheory.PositionalMacWilliamsTests

open PositionalMacWilliams LinearCode Finset

-- Independent variables for every coordinate and each of its two symbols, over the integers.
example {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι) :
    let X : ι → MvPolynomial (ι ⊕ ι) ℤ := fun i ↦ MvPolynomial.X (Sum.inl i)
    let Y : ι → MvPolynomial (ι ⊕ ι) ℤ := fun i ↦ MvPolynomial.X (Sum.inr i)
    (Nat.card C : MvPolynomial (ι ⊕ ι) ℤ) * enumerator (dual C) X Y =
      enumerator C (X + Y) (X - Y) := positional_identity C _ _

private abbrev F := ZMod 2
private def enc (i : Fin 2) := LinearMap.single F (fun _ : Fin 2 ↦ F) i
private abbrev axis (i : Fin 2) := (enc i).range

private lemma axis_formula {R : Type*} [CommRing R] (i : Fin 2) (X Y : Fin 2 → R) :
    enumerator (axis i) X Y = X 0 * X 1 + (if i = 0 then Y 0 * X 1 else X 0 * Y 1) := by
  classical
  have hinj : Function.Injective (enc i) := fun x y h ↦ by
    simpa [enc, LinearMap.single_apply] using congrFun h i
  let e := (LinearEquiv.ofInjective (enc i) hinj).toEquiv
  let f (w : axis i) := ∏ j, if w.val j = 0 then X j else Y j
  have hf : enumerator (axis i) X Y = ∑ w, f w := by
    unfold enumerator
    exact sum_congr (by ext; simp) (fun _ _ ↦ rfl)
  rw [hf, ← e.sum_comp f, show (univ : Finset F) = {0, 1} by decide,
    sum_pair (by decide : (0 : F) ≠ 1)]
  change (∏ j, if (enc i) 0 j = 0 then X j else Y j) +
    (∏ j, if (enc i) 1 j = 0 then X j else Y j) = _
  fin_cases i <;> simp [Fin.prod_univ_two, enc, LinearMap.single_apply, Pi.single_apply]

-- The two coordinate axes have the identical ordinary weight polynomial 1+z.
example {R : Type*} [CommRing R] (z : R) :
    enumerator (axis 0) 1 (fun _ ↦ z) = 1 + z ∧ enumerator (axis 1) 1 (fun _ ↦ z) = 1 + z := by
  simp [axis_formula]

-- Both nonconstant substitutions distinguish the two codes, in opposite numerical order.
example : enumerator (axis 0) 1 (![2, 5] : Fin 2 → ℤ) = 3 ∧
    enumerator (axis 1) 1 (![2, 5] : Fin 2 → ℤ) = 6 ∧
    enumerator (axis 0) ![2, 3] (![5, 7] : Fin 2 → ℤ) = 21 ∧
    enumerator (axis 1) ![2, 3] (![5, 7] : Fin 2 → ℤ) = 20 := by
  simp only [axis_formula]
  decide

end Cslib.CodingTheory.PositionalMacWilliamsTests
