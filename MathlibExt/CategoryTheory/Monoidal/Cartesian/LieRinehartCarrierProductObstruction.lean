/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartTerminalDerivationsType
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# The carrier functor need not preserve an internal Lie–Rinehart product

Over `ℚ → ℚ[X]`, the product of the terminal derivation object with itself has two
identity projections. The carrier comparison to the ordinary product of sets is thus
the diagonal on derivations, which misses `(0, ∂/∂X)`. The internal binary product
exists, but this particular product is not preserved by the carrier functor.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Polynomial
open scoped RingObj CommRingObj

namespace CategoryTheory.LieRinehartObjCat.TypeDerivations

attribute [local instance] commRingObj

local notation "D" => Derivation ℚ ℚ[X] ℚ[X]

/-- The terminal derivation object over the rational polynomial algebra. -/
abbrev polynomialDerivations : LieRinehartObjCat (algebraArrow ℚ ℚ[X]) :=
  derivationsObj ℚ ℚ[X]

/-- The product cone of the terminal derivation object with itself. -/
def polynomialDerivationFan : BinaryFan polynomialDerivations polynomialDerivations :=
  BinaryFan.mk (𝟙 polynomialDerivations) (𝟙 polynomialDerivations)

/-- Both projection legs are identities, so the fan is limiting by terminality. -/
def polynomialDerivationFanIsLimit : IsLimit polynomialDerivationFan :=
  ((BinaryFan.isLimit_iff_isIso_fst derivationsIsTerminal polynomialDerivationFan).2
    (show IsIso (𝟙 polynomialDerivations) from inferInstance)).some

/-- The carrier functor on the fixed-scalar category over `ℚ → ℚ[X]`. -/
abbrev polynomialDerivationForget := forget (algebraArrow ℚ ℚ[X])

/-- The carrier projections, expressed as a binary fan in `Type`. -/
abbrev polynomialDerivationCarrierFan : BinaryFan (D : Type) D :=
  BinaryFan.mk (polynomialDerivationForget.map polynomialDerivationFan.fst)
    (polynomialDerivationForget.map polynomialDerivationFan.snd)

/-- Comparison of the underlying carrier cone with the ordinary product of derivation types. -/
def polynomialDerivationCarrierDiagonal : (D : Type) ⟶ D × D :=
  BinaryFan.IsLimit.lift (Types.binaryProductLimit D D)
    polynomialDerivationCarrierFan.fst polynomialDerivationCarrierFan.snd

/-- The carrier comparison is the diagonal. -/
@[simp] theorem polynomialDerivationCarrierDiagonal_apply (d : D) :
    polynomialDerivationCarrierDiagonal d = (d, d) := rfl

/-- The pair of zero and polynomial differentiation is not in the image of the comparison. -/
theorem polynomialDerivationCarrierDiagonal_misses :
    ((0 : D), (Polynomial.derivative' : D)) ∉ Set.range polynomialDerivationCarrierDiagonal := by
  rintro ⟨d, hd⟩
  have hzero : d = 0 := congrArg (_root_.Prod.fst : D × D → D) hd
  have hderiv : d = Polynomial.derivative' := congrArg (_root_.Prod.snd : D × D → D) hd
  have he := congrArg (fun e : D ↦ e (Polynomial.X : ℚ[X])) (hzero.symm.trans hderiv)
  rw [Polynomial.derivative'_apply, Polynomial.derivative_X] at he
  exact zero_ne_one he

/-- The actual image of the limiting cone is not limiting in `Type`. -/
theorem polynomialDerivationMappedFan_not_limit :
    ¬ Nonempty (IsLimit (polynomialDerivationForget.mapCone polynomialDerivationFan)) := by
  rintro ⟨h⟩
  let h' : IsLimit polynomialDerivationCarrierFan :=
    isLimitMapConeBinaryFanEquiv polynomialDerivationForget _ _ h
  let f : PUnit ⟶ D := constantPoint (0 : D)
  let g : PUnit ⟶ D := constantPoint (Polynomial.derivative' : D)
  let l := BinaryFan.IsLimit.lift h' f g
  have hl : l PUnit.unit = (0 : D) :=
    ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift_fst h' f g) PUnit.unit
  have hr : l PUnit.unit = (Polynomial.derivative' : D) :=
    ConcreteCategory.congr_hom (BinaryFan.IsLimit.lift_snd h' f g) PUnit.unit
  exact polynomialDerivationCarrierDiagonal_misses ⟨l PUnit.unit, Prod.ext hl hr⟩

/-- The carrier forgetful functor does not preserve the binary product of the terminal
polynomial derivation object with itself. -/
theorem polynomialDerivationForget_not_preserves_pair :
    ¬ PreservesLimit (pair polynomialDerivations polynomialDerivations)
      polynomialDerivationForget := by
  intro h
  let := h
  exact polynomialDerivationMappedFan_not_limit
    ⟨isLimitOfPreserves polynomialDerivationForget polynomialDerivationFanIsLimit⟩

end CategoryTheory.LieRinehartObjCat.TypeDerivations
