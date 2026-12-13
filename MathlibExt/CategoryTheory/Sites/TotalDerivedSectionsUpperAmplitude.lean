/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.TotalDerivedSectionsCochainUnit
public import MathlibExt.CategoryTheory.Abelian.RightDerived.UpperAmplitude
public import Mathlib.CategoryTheory.EssentialImage
public meta import Lean.Elab.Tactic.Omega

/-!
# Upper amplitude of actual unbounded derived sections

On an essentially small site with Grothendieck abelian coefficients, the
existing functorial Spaltenstein resolution is K-injective and has injective
terms. The native right-derived unit computes total sections on that actual
resolution. A uniform bound on the ordinary right-derived functors of Γ
therefore gives upper amplitude b+d for every object with cohomology at most b,
including objects with an unbounded lower tail.

The cochain-to-homotopy comparison retains the original unit of total RΓ.
The coefficient bound is explicit; the site supplies the resolution, not a
bound on its cohomological dimension. Category and derived universes remain
independent. No replacement functor, model agreement or output isomorphism
is an input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SmallSiteDerivedSections

universe uC vC uA vA wS wA

variable {C : Type uC} [Category.{vC} C] (J : GrothendieckTopology C)
  (A : Type uA) [Category.{vA} A] [Abelian A]
  [EssentiallySmall.{vA} C] [IsGrothendieckAbelian.{vA} A]
  [HasSheafify ((equivSmallModel.{vA} C).inverse.inducedTopology J) A]
  [HasDerivedCategory.{wS} (Sheaf J A)] [HasDerivedCategory.{wA} A]

/-- On a K-injective complex, the original cochain sections unit followed by
its canonical comparison with actual total sections is invertible. -/
theorem isIso_totalDerivedSections_cochainUnit_of_isKInjective
    (I : CochainComplex (Sheaf J A) ℤ) [I.IsKInjective] :
    IsIso ((cochainTermwiseToTotal J A).app I ≫
      (cochainTotalDerivedSectionsIso J A).hom.app (DerivedCategory.Q.obj I)) := by
  let F := globalSections J A
  let G := F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  let R := totalDerivedSections J A
  let α := G.totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Sheaf J A) (.up ℤ))
  haveI : IsIso (α.app ((HomotopyCategory.quotient (Sheaf J A) (.up ℤ)).obj I)) :=
    G.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh R α I
  rw [cochainTotalDerivedSectionsIso_unit_app, Functor.cochainUnitOfHomotopy_app]
  infer_instance

private theorem totalDerivedSections_isLE_Q_obj_of_vanishesAbove
    (d : ℕ) (hΓ : FunctorFamily.VanishesAbove (globalSections J A).rightDerived d)
    (K : CochainComplex (Sheaf J A) ℤ) (b : ℤ)
    (hK : (DerivedCategory.Q.obj K).IsLE b) :
    ((totalDerivedSections J A).obj (DerivedCategory.Q.obj K)).IsLE (b + (d : ℤ)) := by
  letI := hK
  let F := globalSections J A
  let I := (CochainComplex.kInjectiveResolutionFunctor (Sheaf J A)).obj K
  let q := (CochainComplex.kInjectiveResolutionInclusion (Sheaf J A)).app K
  letI : QuasiIso q := by
    dsimp only [q]
    infer_instance
  let e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj I :=
    asIso (DerivedCategory.Q.map q)
  letI : (DerivedCategory.Q.obj I).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso e b
  letI (n : ℤ) : Injective (I.X n) := by
    dsimp only [I]
    infer_instance
  letI : I.IsKInjective := by
    dsimp only [I]
    infer_instance
  letI : (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I)).IsLE
      (b + (d : ℤ)) :=
    F.isLE_Q_mapHomologicalComplex_of_injective d hΓ I b inferInstance
  let u := (cochainTermwiseToTotal J A).app I ≫
    (cochainTotalDerivedSectionsIso J A).hom.app (DerivedCategory.Q.obj I)
  letI : IsIso u := isIso_totalDerivedSections_cochainUnit_of_isKInjective J A I
  let eI : DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj I) ≅
      (totalDerivedSections J A).obj (DerivedCategory.Q.obj I) := asIso u
  exact DerivedCategory.TStructure.t.isLE_of_iso
    (eI ≪≫ ((totalDerivedSections J A).mapIso e).symm) (b + (d : ℤ))

/-- If the ordinary right-derived functors of the original Γ vanish above d,
actual total derived sections send every unbounded derived object K≤b to
an object with cohomology at most b+d. The Grothendieck site structure earns
its K-injective model with injective terms and the original computing unit. -/
theorem totalDerivedSections_isLE_of_vanishesAbove
    (d : ℕ) (hΓ : FunctorFamily.VanishesAbove (globalSections J A).rightDerived d)
    (K : DerivedCategory (Sheaf J A)) (b : ℤ) (hK : K.IsLE b) :
    ((totalDerivedSections J A).obj K).IsLE (b + (d : ℤ)) := by
  letI := hK
  let Q : CochainComplex (Sheaf J A) ℤ ⥤ DerivedCategory (Sheaf J A) := DerivedCategory.Q
  let e := Q.objObjPreimageIso K
  letI : (Q.obj (Q.objPreimage K)).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso e.symm b
  letI : ((totalDerivedSections J A).obj (Q.obj (Q.objPreimage K))).IsLE
      (b + (d : ℤ)) :=
    totalDerivedSections_isLE_Q_obj_of_vanishesAbove J A d hΓ
      (Q.objPreimage K) b inferInstance
  exact DerivedCategory.TStructure.t.isLE_of_iso
    ((totalDerivedSections J A).mapIso e) (b + (d : ℤ))

/-- A coefficient bound d≤3 makes both H³ and H⁴ of actual total derived
sections of τ≤−1(X[2]) zero. The derived object X may be unbounded below;
the truncation supplies the upper bound, while the coefficient bound is explicit. -/
theorem totalDerivedSections_three_four_truncLE_shift_two
    (d : ℕ) (hΓ : FunctorFamily.VanishesAbove (globalSections J A).rightDerived d)
    (X : DerivedCategory (Sheaf J A)) (hd : d ≤ 3) :
    IsZero ((DerivedCategory.homologyFunctor A 3).obj
      ((totalDerivedSections J A).obj
        ((DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)))) ∧
    IsZero ((DerivedCategory.homologyFunctor A 4).obj
      ((totalDerivedSections J A).obj
        ((DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)))) := by
  let K := (DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)
  have hK : K.IsLE (-1) := inferInstance
  letI : ((totalDerivedSections J A).obj K).IsLE (-1 + (d : ℤ)) :=
    totalDerivedSections_isLE_of_vanishesAbove J A d hΓ K (-1) hK
  constructor
  · exact DerivedCategory.isZero_of_isLE ((totalDerivedSections J A).obj K)
      (-1 + (d : ℤ)) 3 (by omega)
  · exact DerivedCategory.isZero_of_isLE ((totalDerivedSections J A).obj K)
      (-1 + (d : ℤ)) 4 (by omega)

/-- A coefficient bound d≤4 makes H⁴ of actual total derived sections of
τ≤−1(X[2]) zero for any unbounded derived object X. Degree three is the
possible upper endpoint under this bound. -/
theorem totalDerivedSections_four_truncLE_shift_two
    (d : ℕ) (hΓ : FunctorFamily.VanishesAbove (globalSections J A).rightDerived d)
    (X : DerivedCategory (Sheaf J A)) (hd : d ≤ 4) :
    IsZero ((DerivedCategory.homologyFunctor A 4).obj
      ((totalDerivedSections J A).obj
        ((DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)))) := by
  let K := (DerivedCategory.TStructure.t.truncLE (-1)).obj (X⟦(2 : ℤ)⟧)
  have hK : K.IsLE (-1) := inferInstance
  letI : ((totalDerivedSections J A).obj K).IsLE (-1 + (d : ℤ)) :=
    totalDerivedSections_isLE_of_vanishesAbove J A d hΓ K (-1) hK
  exact DerivedCategory.isZero_of_isLE ((totalDerivedSections J A).obj K)
    (-1 + (d : ℤ)) 4 (by omega)

end CategoryTheory.SmallSiteDerivedSections
