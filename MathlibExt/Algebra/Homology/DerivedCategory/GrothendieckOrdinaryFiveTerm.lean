/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.GrothendieckOrdinaryCompositionIso

/-!
# The five-term sequence with ordinary composite abutment

Under source-injective \(G\)-acyclicity, the original second unit identifies
the iterated target with \(R^n(GF)(X)\). Transporting the existing native
five-term rows gives the ordinary composite abutment and the same signed
\(d_2\). Every target Iso is computed from the chosen resolution and unit.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD uA vA wA

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{wC} C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasDerivedCategory.{wD} D] [EnoughInjectives D]
  {A : Type uA} [Category.{vA} A] [Abelian A] [HasDerivedCategory.{wA} A]
  [LocallySmall.{vA} A] [WellPowered.{vA} A] [HasWidePullbacks.{vA} A]
  [HasCoproducts.{vA} A]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ A) [G.Additive] [PreservesFiniteLimits G]
  (hA : ∀ (J : C) [Injective J] (p : ℕ),
    IsZero ((G.rightDerived (p + 1)).obj (F.obj J)))

/-- **Ordinary initial edge.** The original map from
\(R^1G(R^0F(X))\) lands in \(R^1(GF)(X)\) through the computed abutment Iso.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermFirst (X : C) :
    (G.rightDerived 1).obj ((F.rightDerived 0).obj X) ⟶
      ((F ⋙ G).rightDerived 1).obj X :=
  nativeGrothendieckFiveTermFirst F G X ≫
    (nativeGrothendieckOrdinaryCompositionIso F G hA X 1).inv

/-- **Ordinary degree-one edge.** The original zero-column edge is read
from \(R^1(GF)(X)\) using the computed forward comparison.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermDegreeOne (X : C) :
    ((F ⋙ G).rightDerived 1).obj X ⟶
      (G.rightDerived 0).obj ((F.rightDerived 1).obj X) :=
  (nativeGrothendieckOrdinaryCompositionIso F G hA X 1).hom ≫
    nativeGrothendieckFiveTermDegreeOne F G X

/-- **Ordinary degree-two edge.** The quotient of the same native
transgression maps into \(R^2(GF)(X)\) through the computed abutment Iso.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermDegreeTwo (X : C) :
    (G.rightDerived 2).obj ((F.rightDerived 0).obj X) ⟶
      ((F ⋙ G).rightDerived 2).obj X :=
  nativeGrothendieckFiveTermDegreeTwo F G X ≫
    (nativeGrothendieckOrdinaryCompositionIso F G hA X 2).inv

/-- **The ordinary initial row.** The first two maps of the five-term
sequence have zero composite at the ordinary composite degree-one target.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermInitialRow (X : C) : ShortComplex A := by
  refine ShortComplex.mk (nativeGrothendieckOrdinaryFiveTermFirst F G hA X)
    (nativeGrothendieckOrdinaryFiveTermDegreeOne F G hA X) ?_
  simp only [nativeGrothendieckOrdinaryFiveTermFirst,
    nativeGrothendieckOrdinaryFiveTermDegreeOne, Category.assoc,
    Iso.inv_hom_id_assoc, (nativeGrothendieckFiveTermInitialRow F G X).zero]

/-- **The ordinary transgression kernel row.** The degree-one edge
followed by the unchanged native \(d_2\) has zero composite.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermKernelRow (X : C) : ShortComplex A := by
  refine ShortComplex.mk (nativeGrothendieckOrdinaryFiveTermDegreeOne F G hA X)
    (nativeGrothendieckFiveTermTransgression F G X) ?_
  simp only [nativeGrothendieckOrdinaryFiveTermDegreeOne, Category.assoc,
    (nativeGrothendieckFiveTermKernelRow F G X).zero, comp_zero]

/-- **The ordinary transgression quotient row.** The unchanged native
\(d_2\) followed by the ordinary degree-two edge has zero composite.

Source: derived here. -/
def nativeGrothendieckOrdinaryFiveTermCokernelRow (X : C) : ShortComplex A := by
  refine ShortComplex.mk (nativeGrothendieckFiveTermTransgression F G X)
    (nativeGrothendieckOrdinaryFiveTermDegreeTwo F G hA X) ?_
  simp only [nativeGrothendieckOrdinaryFiveTermDegreeTwo, ← Category.assoc,
    (nativeGrothendieckFiveTermCokernelRow F G X).zero, zero_comp]

/-- **Exactness at \(R^1(GF)(X)\).** Transport the original native exact
row through the earned degree-one abutment Iso.

Source: derived here. -/
theorem nativeGrothendieckOrdinaryFiveTermInitialRow_exact (X : C) :
    (nativeGrothendieckOrdinaryFiveTermInitialRow F G hA X).Exact := by
  let e : nativeGrothendieckFiveTermInitialRow F G X ≅
      nativeGrothendieckOrdinaryFiveTermInitialRow F G hA X :=
    ShortComplex.isoMk (Iso.refl _)
      (nativeGrothendieckOrdinaryCompositionIso F G hA X 1).symm (Iso.refl _)
      (by simp [nativeGrothendieckOrdinaryFiveTermInitialRow,
        nativeGrothendieckOrdinaryFiveTermFirst, Category.assoc])
      (by simp [nativeGrothendieckOrdinaryFiveTermInitialRow,
        nativeGrothendieckOrdinaryFiveTermDegreeOne, Category.assoc])
  exact (ShortComplex.exact_iff_of_iso e).mp
    (nativeGrothendieckFiveTermInitialRow_exact F G X)

/-- **Exactness at \(R^0G(R^1F(X))\).** The unchanged transgression
kernel is read from the ordinary degree-one composite abutment.

Source: derived here. -/
theorem nativeGrothendieckOrdinaryFiveTermKernelRow_exact (X : C) :
    (nativeGrothendieckOrdinaryFiveTermKernelRow F G hA X).Exact := by
  let e : nativeGrothendieckFiveTermKernelRow F G X ≅
      nativeGrothendieckOrdinaryFiveTermKernelRow F G hA X :=
    ShortComplex.isoMk
      (nativeGrothendieckOrdinaryCompositionIso F G hA X 1).symm
      (Iso.refl _) (Iso.refl _)
      (by simp [nativeGrothendieckOrdinaryFiveTermKernelRow,
        nativeGrothendieckOrdinaryFiveTermDegreeOne, Category.assoc])
      (by simp [nativeGrothendieckOrdinaryFiveTermKernelRow])
  exact (ShortComplex.exact_iff_of_iso e).mp
    (nativeGrothendieckFiveTermKernelRow_exact F G X)

/-- **Exactness at \(R^2G(R^0F(X))\).** The unchanged transgression
quotient maps into the ordinary degree-two composite abutment.

Source: derived here. -/
theorem nativeGrothendieckOrdinaryFiveTermCokernelRow_exact (X : C) :
    (nativeGrothendieckOrdinaryFiveTermCokernelRow F G hA X).Exact := by
  let e : nativeGrothendieckFiveTermCokernelRow F G X ≅
      nativeGrothendieckOrdinaryFiveTermCokernelRow F G hA X :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (nativeGrothendieckOrdinaryCompositionIso F G hA X 2).symm
      (by simp [nativeGrothendieckOrdinaryFiveTermCokernelRow])
      (by simp [nativeGrothendieckOrdinaryFiveTermCokernelRow,
        nativeGrothendieckOrdinaryFiveTermDegreeTwo, Category.assoc])
  exact (ShortComplex.exact_iff_of_iso e).mp
    (nativeGrothendieckFiveTermCokernelRow_exact F G X)

/-- **Monic ordinary initial edge.** The computed target Iso preserves
the monomorphism of the original first-pole edge.

Source: derived here. -/
instance nativeGrothendieckOrdinaryFiveTermFirst_mono (X : C) :
    Mono (nativeGrothendieckOrdinaryFiveTermFirst F G hA X) := by
  unfold nativeGrothendieckOrdinaryFiveTermFirst
  infer_instance

end CategoryTheory.Functor
