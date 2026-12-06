/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Ext
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Coefficients in the Hom complex of a projective resolution

Postcomposition is a cochain map and commutes with precomposition by every
chain map. Native homotopies therefore give comparisons in cohomology which
are natural in the coefficient object. When the chain complexes are projective
resolutions, the comparison is independent of the chosen lift of the identity.
-/

@[expose] public noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

namespace ChainComplex

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear R C]

/-- Actual postcomposition on the native linear Hom complex. -/
def linearYonedaCoefficientMap (P : ChainComplex C ℕ) {A B : C} (f : A ⟶ B) :
    P.linearYonedaObj R A ⟶ P.linearYonedaObj R B where
  f i := ((linearYoneda R C).map f).app (op (P.X i))
  comm' i j _ := ((linearYoneda R C).map f).naturality (P.d j i).op

@[simp]
lemma linearYonedaCoefficientMap_apply (P : ChainComplex C ℕ) {A B : C}
    (f : A ⟶ B) (i : ℕ) (h : P.X i ⟶ A) :
    ((linearYonedaCoefficientMap R P f).f i).hom h = h ≫ f := rfl

@[simp]
lemma linearYonedaCoefficientMap_id (P : ChainComplex C ℕ) (A : C) :
    linearYonedaCoefficientMap R P (𝟙 A) = 𝟙 (P.linearYonedaObj R A) := by
  apply HomologicalComplex.Hom.ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  change h ≫ 𝟙 A = h
  exact Category.comp_id h

lemma linearYonedaCoefficientMap_comp (P : ChainComplex C ℕ) {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) :
    linearYonedaCoefficientMap R P (f ≫ g) =
      linearYonedaCoefficientMap R P f ≫ linearYonedaCoefficientMap R P g := by
  apply HomologicalComplex.Hom.ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  change h ≫ (f ≫ g) = (h ≫ f) ≫ g
  exact (Category.assoc h f g).symm

@[simp]
lemma linearYonedaCoefficientMap_zero (P : ChainComplex C ℕ) (A B : C) :
    linearYonedaCoefficientMap R P (0 : A ⟶ B) = 0 := by
  apply HomologicalComplex.Hom.ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  change h ≫ 0 = 0
  exact comp_zero

/-- The native Hom complex, made functorial in its coefficient object. -/
def linearYonedaCoefficientFunctor (P : ChainComplex C ℕ) :
    C ⥤ CochainComplex (ModuleCat.{v} R) ℕ where
  obj A := P.linearYonedaObj R A
  map f := linearYonedaCoefficientMap R P f
  map_id A := linearYonedaCoefficientMap_id R P A
  map_comp f g := linearYonedaCoefficientMap_comp R P f g

instance (P : ChainComplex C ℕ) : (linearYonedaCoefficientFunctor R P).Additive where
  map_add f g := by
    apply HomologicalComplex.Hom.ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    change h ≫ (f + g) = h ≫ f + h ≫ g
    exact Preadditive.comp_add _ _ _

/-- Precomposition by an actual chain map, using the native opposite Hom functor. -/
def linearYonedaPrecomposition {P Q : ChainComplex C ℕ} (f : P ⟶ Q) (A : C) :
    Q.linearYonedaObj R A ⟶ P.linearYonedaObj R A :=
  (HomologicalComplex.unopFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ)).map
    (((((linearYoneda R C).obj A).rightOp).mapHomologicalComplex _).map f).op

@[simp]
lemma linearYonedaPrecomposition_apply {P Q : ChainComplex C ℕ}
    (f : P ⟶ Q) (A : C) (i : ℕ) (h : Q.X i ⟶ A) :
    ((linearYonedaPrecomposition R f A).f i).hom h = f.f i ≫ h := rfl

@[simp]
lemma linearYonedaPrecomposition_id (P : ChainComplex C ℕ) (A : C) :
    linearYonedaPrecomposition R (𝟙 P) A = 𝟙 (P.linearYonedaObj R A) := by
  simp [linearYonedaPrecomposition]

lemma linearYonedaPrecomposition_comp {P Q T : ChainComplex C ℕ}
    (f : P ⟶ Q) (g : Q ⟶ T) (A : C) :
    linearYonedaPrecomposition R (f ≫ g) A =
      linearYonedaPrecomposition R g A ≫ linearYonedaPrecomposition R f A := by
  simp only [linearYonedaPrecomposition, Functor.map_comp, op_comp]

/-- Postcomposition commutes with precomposition, before passing to cohomology. -/
@[reassoc]
lemma linearYonedaPrecomposition_naturality {P Q : ChainComplex C ℕ}
    (p : P ⟶ Q) {A B : C} (f : A ⟶ B) :
    linearYonedaCoefficientMap R Q f ≫ linearYonedaPrecomposition R p B =
      linearYonedaPrecomposition R p A ≫ linearYonedaCoefficientMap R P f := by
  apply HomologicalComplex.Hom.ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  change p.f i ≫ (h ≫ f) = (p.f i ≫ h) ≫ f
  exact (Category.assoc (p.f i) h f).symm

/-- A homotopy of chain maps gives the actual homotopy of their Hom cochain maps. -/
def linearYonedaPrecompositionHomotopy {P Q : ChainComplex C ℕ}
    {f g : P ⟶ Q} (h : Homotopy f g) (A : C) :
    Homotopy (linearYonedaPrecomposition R f A) (linearYonedaPrecomposition R g A) := by
  simpa only [linearYonedaPrecomposition] using
    ((((linearYoneda R C).obj A).rightOp).mapHomotopy h).unop

/-- A native homotopy equivalence supplies a Hom cochain homotopy equivalence. -/
def linearYonedaHomotopyEquiv {P Q : ChainComplex C ℕ}
    (h : HomotopyEquiv P Q) (A : C) :
    HomotopyEquiv (Q.linearYonedaObj R A) (P.linearYonedaObj R A) where
  hom := linearYonedaPrecomposition R h.hom A
  inv := linearYonedaPrecomposition R h.inv A
  homotopyHomInvId := by
    simpa only [linearYonedaPrecomposition_comp, linearYonedaPrecomposition_id] using
      linearYonedaPrecompositionHomotopy R h.homotopyInvHomId A
  homotopyInvHomId := by
    simpa only [linearYonedaPrecomposition_comp, linearYonedaPrecomposition_id] using
      linearYonedaPrecompositionHomotopy R h.homotopyHomInvId A

/-- The resulting cohomology comparison is constructed from the native homotopies. -/
def linearYonedaHomologyIso {P Q : ChainComplex C ℕ}
    (h : HomotopyEquiv P Q) (A : C) (n : ℕ) :
    (Q.linearYonedaObj R A).homology n ≅ (P.linearYonedaObj R A).homology n :=
  (linearYonedaHomotopyEquiv R h A).toHomologyIso n

@[reassoc]
lemma linearYonedaHomologyIso_naturality {P Q : ChainComplex C ℕ}
    (h : HomotopyEquiv P Q) {A B : C} (f : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap (linearYonedaCoefficientMap R Q f) n ≫
        (linearYonedaHomologyIso R h B n).hom =
      (linearYonedaHomologyIso R h A n).hom ≫
        HomologicalComplex.homologyMap (linearYonedaCoefficientMap R P f) n := by
  have w := congrArg
    (fun t : Q.linearYonedaObj R A ⟶ P.linearYonedaObj R B =>
      HomologicalComplex.homologyMap t n)
    (linearYonedaPrecomposition_naturality R h.hom f)
  simpa only [HomologicalComplex.homologyMap_comp, linearYonedaHomologyIso,
    linearYonedaHomotopyEquiv, HomotopyEquiv.toHomologyIso] using w

/-- Cohomology of the native Hom complex as a coefficient functor. -/
def linearYonedaHomologyFunctor (P : ChainComplex C ℕ) (n : ℕ) :
    C ⥤ ModuleCat.{v} R :=
  linearYonedaCoefficientFunctor R P ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.up ℕ) n

/-- The homotopy comparison, with all coefficient squares included. -/
def linearYonedaHomologyNatIso {P Q : ChainComplex C ℕ}
    (h : HomotopyEquiv P Q) (n : ℕ) :
    linearYonedaHomologyFunctor R Q n ≅ linearYonedaHomologyFunctor R P n :=
  NatIso.ofComponents (fun A => linearYonedaHomologyIso R h A n)
    (fun f => linearYonedaHomologyIso_naturality R h f n)

end ChainComplex

namespace CategoryTheory.ProjectiveResolution

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear R C] {X : C}

/-- Canonical cohomology comparison of two actual projective resolutions. -/
def coefficientHomologyNatIso (P Q : ProjectiveResolution X) (n : ℕ) :
    ChainComplex.linearYonedaHomologyFunctor R Q.complex n ≅
      ChainComplex.linearYonedaHomologyFunctor R P.complex n :=
  ChainComplex.linearYonedaHomologyNatIso R (ProjectiveResolution.homotopyEquiv P Q) n

/-- The comparison in cohomology depends only on the augmented lift. -/
lemma coefficientHomologyMap_eq_of_lifts (P Q : ProjectiveResolution X)
    (p q : P.complex ⟶ Q.complex) (hp : p ≫ Q.π = P.π) (hq : q ≫ Q.π = P.π)
    (A : C) (n : ℕ) :
    HomologicalComplex.homologyMap (ChainComplex.linearYonedaPrecomposition R p A) n =
      HomologicalComplex.homologyMap (ChainComplex.linearYonedaPrecomposition R q A) n := by
  have h : Homotopy p q := ProjectiveResolution.liftHomotopy (𝟙 X) p q
    (by simpa using hp) (by simpa using hq)
  exact (ChainComplex.linearYonedaPrecompositionHomotopy R h A).homologyMap_eq n

end CategoryTheory.ProjectiveResolution
