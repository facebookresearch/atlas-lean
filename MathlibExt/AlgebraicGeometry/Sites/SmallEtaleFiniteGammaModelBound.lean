/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveComplexCohomologyBound
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Finite global-sections dimension on the actual truncated resolution model

The literal input is a shifted complex followed by smart truncation at b.
The supplied functorial K-injective resolution gives its actual unit and
termwise injective model. The unit quasi-isomorphism transports the earned
smart-truncation cohomology bound to that same model. The existing generic
injective-complex bound then applies to full small étale global sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

private abbrev C := Sheaf X.smallEtaleTopology AddCommGrpCat.{max u w}

/-- The actual shifted and smart-truncated input, with no model substitution. -/
abbrev smallEtaleP264Input (K : CochainComplex (C.{u, w} X) ℤ) (s b : ℤ) :=
  (K⟦s⟧).truncLE b

/-- The model is the value of the supplied real functorial resolution on that input. -/
abbrev smallEtaleP264Model (κ : CochainComplex.FunctorialKInjectiveResolution (C.{u, w} X))
    (K : CochainComplex (C.{u, w} X) ℤ) (s b : ℤ) :=
  κ.functor.obj (smallEtaleP264Input.{u, w} X K s b)

/-- The source unit is the supplied factory's actual natural transformation. -/
abbrev smallEtaleP264Unit (κ : CochainComplex.FunctorialKInjectiveResolution (C.{u, w} X))
    (K : CochainComplex (C.{u, w} X) ℤ) (s b : ℤ) :=
  κ.unit.app (smallEtaleP264Input.{u, w} X K s b)

/-- The literal smart-truncation map into the shifted input. -/
abbrev smallEtaleP264InputMap (K : CochainComplex (C.{u, w} X) ℤ) (s b : ℤ) :=
  (K⟦s⟧).ιTruncLE b

/-- Global sections of the actual source unit; no isomorphism assertion is made for this map. -/
abbrev smallEtaleP264SectionsUnit
    (κ : CochainComplex.FunctorialKInjectiveResolution (C.{u, w} X))
    (K : CochainComplex (C.{u, w} X) ℤ) (s b : ℤ) :=
  ((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (smallEtaleP264Unit.{u, w} X κ K s b)

/-- Smart truncation and the actual unit quasi-isomorphism earn the model's upper bound. -/
theorem smallEtaleP264Model_homology_above
    (κ : CochainComplex.FunctorialKInjectiveResolution (C.{u, w} X))
    (K : CochainComplex (C.{u, w} X) ℤ) (s b q : ℤ) (hq : b < q) :
    IsZero ((smallEtaleP264Model.{u, w} X κ K s b).homology q) := by
  let T := smallEtaleP264Input.{u, w} X K s b
  let η := smallEtaleP264Unit.{u, w} X κ K s b
  haveI : T.IsLE b := by dsimp only [T, smallEtaleP264Input]; infer_instance
  haveI : QuasiIso η := κ.quasiIso T
  have hT : IsZero (T.homology q) := T.isZero_of_isLE b q hq
  exact hT.of_iso (asIso (HomologicalComplex.homologyMap η q)).symm

/-- Uniform dimension at most three gives H3 and H4 on the same actual model. -/
theorem smallEtaleP264Model_sections_three_four
    (κ : CochainComplex.FunctorialKInjectiveResolution (C.{u, w} X))
    (K : CochainComplex (C.{u, w} X) ℤ) (s : ℤ) (d : ℕ) (hd : d ≤ 3)
    (hΓ : (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).RightDerivedVanishingAbove d) :
    IsZero ((((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (smallEtaleP264Model.{u, w} X κ K s (-1))).homology 3) ∧
    IsZero ((((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (smallEtaleP264Model.{u, w} X κ K s (-1))).homology 4) := by
  let T := smallEtaleP264Input.{u, w} X K s (-1)
  let J := smallEtaleP264Model.{u, w} X κ K s (-1)
  haveI : ∀ q : ℤ, Injective (J.X q) := fun q => κ.injective T q
  have hJ : ∀ q : ℤ, (-1 : ℤ) < q → IsZero (J.homology q) :=
    fun q hq => smallEtaleP264Model_homology_above.{u, w} X κ K s (-1) q hq
  exact CategoryTheory.Functor.isZero_homology_three_and_four_of_dimension_three
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}) J hJ (hΓ.mono hd)

/-- Dimension at most four gives H4; the strict bound does not give H3 at this boundary. -/
theorem smallEtaleP264Model_sections_four
    (κ : CochainComplex.FunctorialKInjectiveResolution (C.{u, w} X))
    (K : CochainComplex (C.{u, w} X) ℤ) (s : ℤ) (d : ℕ) (hd : d ≤ 4)
    (hΓ : (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).RightDerivedVanishingAbove d) :
    IsZero ((((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (smallEtaleP264Model.{u, w} X κ K s (-1))).homology 4) := by
  let T := smallEtaleP264Input.{u, w} X K s (-1)
  let J := smallEtaleP264Model.{u, w} X κ K s (-1)
  haveI : ∀ q : ℤ, Injective (J.X q) := fun q => κ.injective T q
  have hJ : ∀ q : ℤ, (-1 : ℤ) < q → IsZero (J.homology q) :=
    fun q hq => smallEtaleP264Model_homology_above.{u, w} X κ K s (-1) q hq
  exact CategoryTheory.Functor.isZero_homology_four_of_dimension_four
    (Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{max u w}) J hJ (hΓ.mono hd)

end AlgebraicGeometry.Scheme.DerivedSections
