/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerGroup
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Split

/-!
# Natural-cast obstructions to a zero extension class

An extension represents the zero Baer class exactly when it is equivalent
to the canonical split extension. In the split algebra, a natural cast
has coordinates `(n,0)`. If this cast is zero in the base algebra but
nonzero in the extending algebra, no algebra isomorphism to the split
extension can exist, so the framed extension class is nonzero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-- A representative has zero Baer class exactly when a projection- and
framing-preserving algebra isomorphism identifies it with the split extension. -/
theorem exalcomm_mk_eq_zero_iff_equiv_split (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (e : FramedSquareZeroExtension S M) :
    (Quotient.mk' e : Exalcomm S M) = 0 ↔
      FramedSquareZeroExtension.Equiv e (FramedSquareZeroExtension.split S M) := by
  constructor
  · intro h
    have h' : (Quotient.mk' e : Exalcomm S M) =
        Quotient.mk' (FramedSquareZeroExtension.split S M) := by
      simpa only [exalcomm_zero_eq] using h
    exact Quotient.exact h'
  · intro h
    have h' : (Quotient.mk' e : Exalcomm S M) =
        Quotient.mk' (FramedSquareZeroExtension.split S M) := Quotient.sound h
    simpa only [exalcomm_zero_eq] using h'

/-- A natural cast vanishing in the base also vanishes in its canonical split algebra. -/
theorem FramedSquareZeroExtension.split_natCast_eq_zero (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (n : ℕ) (hn : (n : ↥S) = 0) :
    (n : ↥(FramedSquareZeroExtension.split S M).E) = 0 := by
  change (n : TrivSqZeroExt ↥S M.carrier) = 0
  apply TrivSqZeroExt.ext <;> simp [hn]

/-- If a natural number vanishes in the base algebra but survives in the
extending algebra, the framed extension represents a nonzero Baer class. -/
theorem exalcomm_mk_ne_zero_of_natCast (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (e : FramedSquareZeroExtension S M) (n : ℕ)
    (hnS : (n : ↥S) = 0) (hnE : (n : ↥e.E) ≠ 0) :
    (Quotient.mk' e : Exalcomm S M) ≠ 0 := by
  intro hzero
  obtain ⟨φ, _, _⟩ := (exalcomm_mk_eq_zero_iff_equiv_split S M e).mp hzero
  let f : ↥e.E ≃ₐ[k] ↥(FramedSquareZeroExtension.split S M).E :=
    CommAlgCat.algEquivOfIso φ
  have hsplit := FramedSquareZeroExtension.split_natCast_eq_zero S M n hnS
  have hnat : f (n : ↥e.E) = f (0 : ↥e.E) := by
    simpa only [map_natCast, map_zero] using hsplit
  exact hnE (f.injective hnat)

end CommAlgCat
