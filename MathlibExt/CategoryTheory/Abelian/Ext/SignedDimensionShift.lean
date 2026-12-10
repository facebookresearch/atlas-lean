/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveDimensionShift
public import Mathlib.Algebra.Group.Action.Basic

/-!
# The signed native contravariant Ext dimension shift

The standard native boundary is the Yoneda precomposition multiplied by
`(-1)^(n+2)` when it raises positive degree n+1 to n+2. That scalar is a
unit, so the actual projective-middle Yoneda isomorphism gives a bijection
for the signed native boundary as well. The sign is retained literally.

The signed equivalence preserves the actual coefficient maps and reflects
zero. In degrees one to two its sign is positive, so it sends the original
self-extension class to its literal Yoneda square.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The signed native contravariant boundary is bijective in positive degrees
when the actual short exact sequence has projective middle term. -/
theorem standardBoundary_bijective {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    Function.Bijective (Ext.δ (Y := Y) hS (n + 1) (n + 2) rfl) := by
  have hunit : Function.Bijective
      (fun x : Ext S.X₃ Y (n + 2) => Int.negOnePow (n + 2) • x) :=
    MulAction.bijective (Int.negOnePow (n + 2))
  change Function.Bijective ((fun x : Ext S.X₃ Y (n + 2) =>
      Int.negOnePow (n + 2) • x) ∘ hS.extClass.precomp Y (Nat.add_comm 1 (n + 1)))
  exact hunit.comp (yoneda_precomp_bijective hS Y n)

/-- The actual standard signed boundary, as an additive equivalence. -/
def standardDimensionShiftEquiv {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) :
    Ext S.X₁ Y (n + 1) ≃+ Ext S.X₃ Y (n + 2) :=
  AddEquiv.ofBijective (Ext.δ hS (n + 1) (n + 2) rfl) (standardBoundary_bijective hS Y n)

/-- The equivalence retains the original native signed boundary as its actual function. -/
@[simp]
theorem standardDimensionShiftEquiv_apply {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) (x : Ext S.X₁ Y (n + 1)) :
    standardDimensionShiftEquiv hS Y n x = Ext.δ hS (n + 1) (n + 2) rfl x := rfl

/-- Literal comparison with the actual Yoneda precomposition includes the native sign. -/
theorem standardDimensionShiftEquiv_eq_signed_yoneda {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) (x : Ext S.X₁ Y (n + 1)) :
    standardDimensionShiftEquiv hS Y n x =
      Int.negOnePow (n + 2) • yonedaDimensionShiftEquiv hS Y n x := by
  rw [standardDimensionShiftEquiv_apply, yonedaDimensionShiftEquiv_apply]
  rfl

/-- The actual signed boundary reflects zero. -/
@[simp]
theorem standardBoundary_eq_zero_iff {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (Y : C) (n : ℕ) (x : Ext S.X₁ Y (n + 1)) :
    Ext.δ hS (n + 1) (n + 2) rfl x = 0 ↔ x = 0 :=
  (standardDimensionShiftEquiv hS Y n).map_eq_zero_iff

/-- The signed boundary preserves every actual coefficient morphism. -/
theorem standardDimensionShiftEquiv_coefficient_naturality {S : ShortComplex C}
    (hS : S.ShortExact) [Projective S.X₂] {Y Y' : C} (g : Y ⟶ Y') (n : ℕ)
    (x : Ext S.X₁ Y (n + 1)) :
    standardDimensionShiftEquiv hS Y' n (x.comp (Ext.mk₀ g) (add_zero (n + 1))) =
      (standardDimensionShiftEquiv hS Y n x).comp (Ext.mk₀ g) (add_zero (n + 2)) := by
  rw [standardDimensionShiftEquiv_eq_signed_yoneda,
    standardDimensionShiftEquiv_eq_signed_yoneda, yonedaDimensionShiftEquiv_apply,
    yonedaDimensionShiftEquiv_apply]
  rw [← Ext.comp_assoc_of_third_deg_zero]
  change Int.negOnePow (n + 2) •
      ((Ext.mk₀ g).postcomp S.X₃ (add_zero (n + 2))
        (hS.extClass.comp x (Nat.add_comm 1 (n + 1)))) =
    (Ext.mk₀ g).postcomp S.X₃ (add_zero (n + 2))
      (Int.negOnePow (n + 2) • hS.extClass.comp x (Nat.add_comm 1 (n + 1)))
  simp only [Units.smul_def, map_zsmul]

/-- The signed positive boundary is a natural isomorphism of coefficient Ext functors. -/
def standardDimensionShiftNatIso {S : ShortComplex C} (hS : S.ShortExact)
    [Projective S.X₂] (n : ℕ) : extFunctorObj S.X₁ (n + 1) ≅ extFunctorObj S.X₃ (n + 2) :=
  NatIso.ofComponents (fun Y => (standardDimensionShiftEquiv hS Y n).toAddCommGrpIso)
    (fun {_ _} g => by
      ext x
      exact standardDimensionShiftEquiv_coefficient_naturality hS g n x)

/-- The standard boundary from degree one to degree two is the actual Yoneda product. -/
theorem standardBoundary_one_two {S : ShortComplex C} (hS : S.ShortExact)
    (Y : C) (x : Ext S.X₁ Y 1) : Ext.δ hS 1 2 rfl x = hS.extClass.comp x rfl := by
  change Int.negOnePow 2 • hS.extClass.comp x rfl = _
  rw [show Int.negOnePow 2 = (1 : ℤˣ) from by decide, one_smul]

end CategoryTheory.Abelian.Ext
