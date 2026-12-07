/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleFiniteCanonicalAmplitude

/-!
# Literal d3/d4 abelian small-étale lower-tail clients

Every input A is unrestricted below. The finite-CD hypothesis is uniform
ordinary Γ vanishing on the explicitly typed abelian-sheaf category. The
parentheses shift A first and truncate second. No nonzero top-degree premise,
field estimate, quasi-coherence or assumed total-model isomorphism is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false
universe u w vR vAb
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.DerivedSections
namespace MathlibExtTest.SmallEtaleFiniteCanonicalAmplitude
variable (X : AlgebraicGeometry.Scheme.{u})
local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- The actual d3 expression has both H³ and H⁴ zero. -/
example (A : DerivedCategory Sh) (hΓ : Γ.RightDerivedVanishingAbove 3) :
    IsZero ((H 3).obj (RΓ.obj
      ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) ∧
      IsZero ((H 4).obj (RΓ.obj
        ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  smallEtaleP264_shiftTwo_truncNegOne_dimensionThree.{u, w} X A 3 le_rfl hΓ

/-- The actual d4 expression has H⁴ zero, with no H³ conclusion. -/
example (A : DerivedCategory Sh) (hΓ : Γ.RightDerivedVanishingAbove 4) :
    IsZero ((H 4).obj (RΓ.obj
      ((DerivedCategory.TStructure.t.truncLE (-1)).obj (A⟦(2 : ℤ)⟧)))) :=
  smallEtaleP264_shiftTwo_truncNegOne_dimensionFour.{u, w} X A 4 le_rfl hΓ

/-- The same expression for a cochain A uses the actual canonical factory model. -/
example (A : CochainComplex Sh ℤ) (hΓ : Γ.RightDerivedVanishingAbove 3) :
    IsZero ((H 3).obj (RΓ.obj (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient Sh (.up ℤ)).obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))))) ∧
      IsZero ((H 4).obj (RΓ.obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient Sh (.up ℤ)).obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))))) :=
  smallEtaleP264_cochain_shiftTwo_truncNegOne_dimensionThree.{u, w} X A 3 le_rfl hΓ

/-- The literal cochain d4 expression gives H⁴ under the same actual factory. -/
example (A : CochainComplex Sh ℤ) (hΓ : Γ.RightDerivedVanishingAbove 4) :
    IsZero ((H 4).obj (RΓ.obj (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient Sh (.up ℤ)).obj ((A⟦(2 : ℤ)⟧).truncLE (-1)))))) :=
  smallEtaleP264_cochain_shiftTwo_truncNegOne_dimensionFour.{u, w} X A 4 le_rfl hΓ

/-- Arbitrary full-derived upper-bounded inputs have the same additive amplitude bound. -/
example (K : DerivedCategory Sh) (b : ℤ) [K.IsLE b] (d : ℕ)
    (hΓ : Γ.RightDerivedVanishingAbove d) : (RΓ.obj K).IsLE (b + (d : ℤ)) :=
  smallEtaleCanonicalFiniteCD_upperAmplitude.{u, w} X K b d hΓ

/-- The strict dimension-four bound excludes degree three at this truncation boundary. -/
example : ¬((-1 : ℤ) + (4 : ℤ) < 3) :=
  Functor.degree_three_not_above_neg_one_plus_four

end MathlibExtTest.SmallEtaleFiniteCanonicalAmplitude
