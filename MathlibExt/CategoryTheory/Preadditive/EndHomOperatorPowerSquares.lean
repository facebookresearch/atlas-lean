/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomSequenceSquares
public import MathlibExt.CategoryTheory.Preadditive.EndHomPowerKernelSequences

/-!
# Actual operator squares preserve native End powers

An original integer-linear Hom map intertwining two native End-Hom operators
intertwines every original native End power. The actual kernel and range
restriction maps in each power therefore retain the same original Hom map.

This is operator-square data, not a comparison-isomorphism premise. All
endpoints live in the same original preadditive category and retain its Hom
carrier universe; no flatness or scalar-linear functor is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X X' Y Y' : E}

/-- **An actual original Hom-operator square propagates to every native End power.**
From \(L\circ P_e=P_{e'}\circ L\), one obtains
\(L\circ P_{e^n}=P_{e'^n}\circ L\) for every \(n\).

**Context.** The original Hom map is integer-linear, with actual
End-Hom endpoints; native power multiplication retains the operator order.

Source: derived here. -/
theorem operatorSquare_powers (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) (n : ℕ) :
    L.comp (postOperator X (e ^ n)) = (postOperator X' (e' ^ n)).comp L := by
  induction n with
  | zero =>
      apply LinearMap.ext
      intro f
      change L (f ≫ 𝟙 Y) = L f ≫ 𝟙 Y'
      rw [Category.comp_id, Category.comp_id]
  | succ n ih =>
      apply LinearMap.ext
      intro f
      rw [postOperator_power_succ, postOperator_power_succ]
      change L (postOperator X e (postOperator X (e ^ n) f)) =
        postOperator X' e' (postOperator X' (e' ^ n) (L f))
      have hb := LinearMap.congr_fun hL (postOperator X (e ^ n) f)
      have hp := LinearMap.congr_fun ih f
      exact hb.trans (congrArg (postOperator X' e') hp)

/-- **The actual power-kernel restriction retains the original Hom value.**
Its underlying target Hom map is \(L(f)\), for each original power-kernel element \(f\).

**Context.** The native actual kernel restriction is used with the
proved power square, without changing the kernel or adding an outcome premise.

Source: derived here. -/
@[simp] theorem squareKernelMap_power_value (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) (n : ℕ)
    (f : (postOperator X (e ^ n)).ker) :
    (squareKernelMap (e ^ n) (e' ^ n) L (operatorSquare_powers e e' L hL n) f : X' ⟶ Y') =
      L f := rfl

/-- **The actual power-range restriction retains the same original Hom value.**
For each original range element \(f\), its native target range value is \(L(f)\).

**Context.** The native restriction map uses the actual original power
range and its retained Hom witness, without a desired range comparison.

Source: derived here. -/
@[simp] theorem squareRangeMap_power_value (e : End Y) (e' : End Y')
    (L : (X ⟶ Y) →ₗ[ℤ] (X' ⟶ Y'))
    (hL : L.comp (postOperator X e) = (postOperator X' e').comp L) (n : ℕ)
    (f : (postOperator X (e ^ n)).range) :
    (squareRangeMap (e ^ n) (e' ^ n) L (operatorSquare_powers e e' L hL n) f : X' ⟶ Y') =
      L f := rfl

end MathlibExt.EndHom
