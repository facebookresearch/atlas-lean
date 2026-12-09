/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua, Avocado
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Equiv
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Reframing

/-!
# Negation of framed square-zero extensions

Negation changes the kernel framing by additive inverse while retaining
the extending algebra, projection, kernel, and canonical lift action.
It is compatible with framed equivalence and descends to extension classes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-- Negate the kernel framing while retaining the extending algebra and its
projection. This is the representative used for Baer inversion. -/
noncomputable def FramedSquareZeroExtension.neg {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e : FramedSquareZeroExtension S M) : FramedSquareZeroExtension S M :=
  e.reframe (LinearEquiv.neg ↥S)

/-- Negating the framing negates its value on each kernel element. -/
@[simp]
theorem FramedSquareZeroExtension.neg_kerIso {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e : FramedSquareZeroExtension S M) (x : ↥e.ker) :
    e.neg.kerIso x = -(e.kerIso x) :=
  rfl

/-- Framed negation respects the equivalence relation on extensions. -/
theorem FramedSquareZeroExtension.Equiv.neg {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} {e₁ e₂ : FramedSquareZeroExtension S M}
    (h : FramedSquareZeroExtension.Equiv e₁ e₂) :
    FramedSquareZeroExtension.Equiv e₁.neg e₂.neg := by
  obtain ⟨φ, hφ, hker⟩ := h
  refine ⟨φ, hφ, ?_⟩
  intro x hx
  change -(e₂.kerIso ⟨φ.hom x.val, hx⟩) = -(e₁.kerIso x)
  exact congrArg Neg.neg (hker x hx)

/-- Double framed negation is equivalent to the original extension. -/
theorem FramedSquareZeroExtension.neg_neg_equiv {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} (e : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension.Equiv e.neg.neg e := by
  let φ : e.neg.neg.E ≅ e.E := Iso.refl e.E
  refine ⟨φ, ?_, ?_⟩
  · change (𝟙 e.E) ≫ e.proj = e.proj
    simp
  intro x hx
  change e.kerIso ⟨x.val, hx⟩ = -(-(e.kerIso ⟨x.val, x.property⟩))
  rw [neg_neg]

/-- Framed negation descends to the actual extension classes. -/
noncomputable def exalcommNeg (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) : Exalcomm S M → Exalcomm S M :=
  Quotient.map FramedSquareZeroExtension.neg (fun _ _ h => FramedSquareZeroExtension.Equiv.neg h)

/-- The descended map negates the representative's kernel framing. -/
@[simp]
theorem exalcommNeg_mk (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (e : FramedSquareZeroExtension S M) :
    exalcommNeg S M (Quotient.mk' e) = Quotient.mk' e.neg :=
  rfl

/-- Framed negation is an involution on extension classes. -/
theorem exalcommNeg_involutive (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) : Function.Involutive (exalcommNeg S M) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro e
  change Quotient.mk' e.neg.neg = Quotient.mk' e
  exact Quotient.sound e.neg_neg_equiv

end CommAlgCat
