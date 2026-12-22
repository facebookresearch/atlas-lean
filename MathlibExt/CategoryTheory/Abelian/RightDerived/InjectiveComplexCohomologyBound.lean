/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.Additive
public import MathlibExt.CategoryTheory.Abelian.RightDerived.InjectiveCycleTail
public meta import Lean.Elab.Tactic.Omega

/-!
# Finite cohomological dimension and injective cochain tails

Let F:A → B be additive between abelian categories, with injective resolutions
in A. A finite cohomological-dimension bound d means R^rF(X)=0 for every X
and every natural degree r>d. The strict inequality in an upper bound b+d
gives the positive derived degree p=n−b>d, even when b and n are negative.
The source and target object and morphism universes are independent.

For an arbitrary integer cochain complex J of injectives, vanishing of H^q(J)
for q>b makes its actual tail starting at b an injective resolution of Z^b(J).
In positive degree p the native supplied-resolution computation identifies
H^(b+p)(FJ) with R^pF(Z^b(J)). Consequently the strict degree bound n>b+d
forces H^n(FJ)=0. No condition on the terms below b or on infinite products
is used, and additivity of F suffices for the positive-degree computation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

universe uA vA uB vB

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] [Abelian A] [HasInjectiveResolutions A]
variable {B : Type uB} [Category.{vB} B] [Abelian B]

/-- A uniform upper bound on the positive ordinary right-derived degrees
of an additive functor. The condition concerns every source object. -/
def RightDerivedVanishingAbove (F : A ⥤ B) [F.Additive] (d : ℕ) : Prop :=
  ∀ (X : A) (r : ℕ), d < r → IsZero ((F.rightDerived r).obj X)

/-- Increasing a finite cohomological-dimension bound retains its vanishing
condition. No exactness or limit-preservation hypothesis is added. -/
theorem RightDerivedVanishingAbove.mono {F : A ⥤ B} [F.Additive]
    {d e : ℕ} (hF : F.RightDerivedVanishingAbove d) (hde : d ≤ e) :
    F.RightDerivedVanishingAbove e := by
  intro X r hr
  exact hF X r (lt_of_le_of_lt hde hr)

/-- Above the strict integer bound b+d, the offset from b is a positive
natural derived degree strictly greater than d, and recovers n exactly. -/
theorem derivedOffset_of_strict_upper_bound (b n : ℤ) (d : ℕ)
    (hn : b + (d : ℤ) < n) :
    0 < (n - b).toNat ∧ d < (n - b).toNat ∧ b + ((n - b).toNat : ℤ) = n := by
  have hnonneg : 0 ≤ n - b := by omega
  have hcast : ((n - b).toNat : ℤ) = n - b := Int.toNat_of_nonneg hnonneg
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- The identity functor has vanishing positive right-derived values,
computed from the actual exact positive degrees of an injective resolution. -/
theorem identity_rightDerivedVanishingAbove_zero :
    (𝟭 A).RightDerivedVanishingAbove 0 := by
  intro X r hr
  cases r with
  | zero => omega
  | succ r =>
    let I := injectiveResolution X
    let e := I.isoRightDerivedObj (𝟭 A) (r + 1) ≪≫
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) (r + 1)).mapIso
        ((Functor.mapHomologicalComplexIdIso A (ComplexShape.up ℕ)).app I.cocomplex)
    exact (I.cocomplex_exactAt_succ r).isZero_homology.of_iso e

/-- Applying an additive functor of finite right-derived dimension d to an
unbounded degreewise injective cochain complex with cohomology zero above b
has cohomology zero in every strict degree n>b+d. -/
theorem isZero_homology_map_of_rightDerivedVanishingAbove
    (F : A ⥤ B) [F.Additive] (J : CochainComplex A ℤ)
    [∀ q : ℤ, Injective (J.X q)] (b : ℤ) (d : ℕ)
    (hJ : ∀ q : ℤ, b < q → IsZero (J.homology q))
    (hF : F.RightDerivedVanishingAbove d) (n : ℤ)
    (hn : b + (d : ℤ) < n) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology n) := by
  obtain ⟨hp, hpd, heq⟩ := derivedOffset_of_strict_upper_bound b n d hn
  have hExact : ∀ q : ℤ, b < q → J.ExactAt q := by
    intro q hq
    exact (J.exactAt_iff_isZero_homology q).2 (hJ q hq)
  let e := mapHomologyIsoRightDerivedCyclesOfExactTail F J b hExact (n - b).toNat hp
  have hR := hF (J.cycles b) (n - b).toNat hpd
  have hH := hR.of_iso e
  simpa only [heq] using hH

/-- A nonzero positive right-derived value on the actual cycle object is
transported to nonzero cohomology of the mapped injective tail. This also
records why vanishing above d does not supply vanishing in degree d. -/
theorem not_isZero_homology_map_of_rightDerived_cycles
    (F : A ⥤ B) [F.Additive] (J : CochainComplex A ℤ)
    [∀ q : ℤ, Injective (J.X q)] (b : ℤ)
    (hJ : ∀ q : ℤ, b < q → IsZero (J.homology q))
    (p : ℕ) (hp : 0 < p)
    (hR : ¬IsZero ((F.rightDerived p).obj (J.cycles b))) :
    ¬IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology
      (b + (p : ℤ))) := by
  have hExact : ∀ q : ℤ, b < q → J.ExactAt q := by
    intro q hq
    exact (J.exactAt_iff_isZero_homology q).2 (hJ q hq)
  let e := mapHomologyIsoRightDerivedCyclesOfExactTail F J b hExact p hp
  intro hH
  exact hR (hH.of_iso e.symm)

/-- If J is degreewise injective and has no cohomology in degrees q>-1,
and the right-derived degrees of F vanish above three, both mapped
cohomology degrees three and four vanish by the strict bound. -/
theorem isZero_homology_three_and_four_of_dimension_three
    (F : A ⥤ B) [F.Additive] (J : CochainComplex A ℤ)
    [∀ q : ℤ, Injective (J.X q)]
    (hJ : ∀ q : ℤ, (-1 : ℤ) < q → IsZero (J.homology q))
    (hF : F.RightDerivedVanishingAbove 3) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 3) ∧
      IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 4) := by
  exact ⟨isZero_homology_map_of_rightDerivedVanishingAbove F J (-1) 3 hJ hF 3 (by omega),
    isZero_homology_map_of_rightDerivedVanishingAbove F J (-1) 3 hJ hF 4 (by omega)⟩

/-- Under the same q>-1 cohomology condition, dimension at most four
gives vanishing in degree four. Degree three is the excluded boundary. -/
theorem isZero_homology_four_of_dimension_four
    (F : A ⥤ B) [F.Additive] (J : CochainComplex A ℤ)
    [∀ q : ℤ, Injective (J.X q)]
    (hJ : ∀ q : ℤ, (-1 : ℤ) < q → IsZero (J.homology q))
    (hF : F.RightDerivedVanishingAbove 4) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 4) := by
  exact isZero_homology_map_of_rightDerivedVanishingAbove F J (-1) 4 hJ hF 4 (by omega)

/-- If the fourth right-derived value at Z^-1(J) is nonzero, the
dimension-four situation has nonzero H^3(FJ) and zero H^4(FJ). The
nonvanishing is earned from a derived cycle value, not supplied for FJ. -/
theorem homology_three_nonzero_four_zero_of_dimension_four
    (F : A ⥤ B) [F.Additive] (J : CochainComplex A ℤ)
    [∀ q : ℤ, Injective (J.X q)]
    (hJ : ∀ q : ℤ, (-1 : ℤ) < q → IsZero (J.homology q))
    (hF : F.RightDerivedVanishingAbove 4)
    (hR : ¬IsZero ((F.rightDerived 4).obj (J.cycles (-1)))) :
    (¬IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 3)) ∧
      IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 4) := by
  have h3 := not_isZero_homology_map_of_rightDerived_cycles F J (-1) hJ 4 (by omega) hR
  have h3' : ¬IsZero (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology 3) := by
    have hdegree : (-1 : ℤ) + (4 : ℤ) = (3 : ℤ) := by omega
    exact hdegree ▸ h3
  exact ⟨h3', isZero_homology_four_of_dimension_four F J hJ hF⟩

/-- The strict dimension-four bound above -1 excludes degree three. -/
theorem degree_three_not_above_neg_one_plus_four : ¬((-1 : ℤ) + (4 : ℤ) < 3) := by
  omega

end CategoryTheory.Functor
