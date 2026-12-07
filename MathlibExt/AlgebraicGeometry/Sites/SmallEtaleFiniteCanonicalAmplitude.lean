/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteCohomologicalAmplitude
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleFiniteGammaDerivedBound

/-!
# The literal finite-CD P264 lower-tail consequences

The input is `τ≤−1(A[2])`: shift by two first, then apply the native smart
upper truncation. A may be unbounded below. A supplied uniform ordinary
right-derived Γ bound on the stated abelian-sheaf category gives total RΓ
upper amplitude d−1. Hence d≤3 gives H³=H⁴=0, and d≤4 gives H⁴=0.
No nonzero top-degree witness or geometric cohomological-dimension estimate is
assumed or manufactured. The arbitrary input A may later be instantiated by
the actual two-local weight-two object; no quasi-coherence or O_X-module
condition replaces the abelian-sheaf coefficient category.

The actual functorial K-injective factory is used in the cochain clients.
The existing unit and map equations retain the same shifted/truncated input.
Scheme, coefficient and derived-localization universes are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})
local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- Upper amplitude for arbitrary derived abelian sheaves, with no lower bound. -/
theorem smallEtaleCanonicalFiniteCD_upperAmplitude
    (K : DerivedCategory Sh) (b : ℤ) [K.IsLE b] (d : ℕ)
    (hΓ : Γ.RightDerivedVanishingAbove d) : (RΓ.obj K).IsLE (b + (d : ℤ)) :=
  Γ.canonicalTotalRightDerived_isLE K b d hΓ

/-- The literal P264 derived input: truncation encloses the shifted object. -/
abbrev smallEtaleP264DerivedShiftTwoTruncNegOne (A : DerivedCategory Sh) : DerivedCategory Sh :=
  (DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)

/-- The same actual lower tail has canonical total RΓ upper amplitude d−1. -/
theorem smallEtaleP264_shiftTwo_truncNegOne_upperAmplitude
    (A : DerivedCategory Sh) (d : ℕ) (hΓ : Γ.RightDerivedVanishingAbove d) :
    (RΓ.obj (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X A)).IsLE ((d : ℤ) - 1) := by
  have h := Γ.canonicalTotalRightDerived_shift_truncLE_isLE A 2 (-1) d hΓ
  simpa only [smallEtaleP264DerivedShiftTwoTruncNegOne, sub_eq_add_neg, add_comm] using h

/-- Uniform dimension at most three gives the literal H³ and H⁴ lower-tail consequences. -/
theorem smallEtaleP264_shiftTwo_truncNegOne_dimensionThree
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 3) (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsZero ((H 3).obj (RΓ.obj (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X A))) ∧
      IsZero ((H 4).obj (RΓ.obj (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X A))) := by
  exact ⟨Γ.canonicalTotalRightDerived_isZero_above _ (-1) 3 (hΓ.mono hd) 3 (by decide),
    Γ.canonicalTotalRightDerived_isZero_above _ (-1) 3 (hΓ.mono hd) 4 (by decide)⟩

/-- Uniform dimension at most four gives H⁴ of the same literal input. -/
theorem smallEtaleP264_shiftTwo_truncNegOne_dimensionFour
    (A : DerivedCategory Sh) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsZero ((H 4).obj (RΓ.obj (smallEtaleP264DerivedShiftTwoTruncNegOne.{u, w} X A))) :=
  Γ.canonicalTotalRightDerived_isZero_above _ (-1) 4 (hΓ.mono hd) 4 (by decide)

/-- The cochain lower tail uses the actual canonical factory, with shift two inside truncation. -/
theorem smallEtaleP264_cochain_shiftTwo_truncNegOne_dimensionThree
    (A : CochainComplex Sh ℤ) (d : ℕ) (hd : d ≤ 3) (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsZero ((H 3).obj (RΓ.obj (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient Sh (.up ℤ)).obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))))) ∧
      IsZero ((H 4).obj (RΓ.obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient Sh (.up ℤ)).obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))))) :=
  smallEtaleP264_derivedSections_three_four.{u, w} X
    (CochainComplex.functorialKInjectiveResolution Sh) A 2 d hd hΓ

/-- In the cochain convention the dimension-four statement also claims only H⁴ vanishing. -/
theorem smallEtaleP264_cochain_shiftTwo_truncNegOne_dimensionFour
    (A : CochainComplex Sh ℤ) (d : ℕ) (hd : d ≤ 4) (hΓ : Γ.RightDerivedVanishingAbove d) :
    IsZero ((H 4).obj (RΓ.obj (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient Sh (.up ℤ)).obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))))) :=
  smallEtaleP264_derivedSections_four.{u, w} X
    (CochainComplex.functorialKInjectiveResolution Sh) A 2 d hd hΓ

end AlgebraicGeometry.Scheme.DerivedSections
