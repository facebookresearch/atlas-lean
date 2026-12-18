/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates
public import MathlibExt.AlgebraicGeometry.RelativeWittIndRealizations
public import MathlibExt.AlgebraicGeometry.RelativeWittLoopCorrespondences

/-!
# Original general-linear Witt loops and their lattice orbit comparison

Positive loops and loops evaluate the determinant-localized native
general linear scheme on the original ramified Witt rings. The matrix
of a loop is obtained from the normalized all-algebra point dictionary.
Its lattice is the actual native matrix image of the standard lattice.

The quotient comparison is an isomorphism from the actual fpqc right
action quotient to the actual lattice sheaf. Its square fixes the map on
every original loop before and after sheafification. This forbids an
unrelated orbit-to-lattice assignment or a merely named Grassmannian.

Source: Zhu, arXiv:1407.8519v3, Lemma 1.3 and Section 1.2.1,
pp. 8--9; all original Witt scalar maps are retained.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits

open _root_.CategoryTheory _root_.AlgebraicGeometry
open RelativeWittLoopTests RelativeWittLatticeModels RelativeWittIndRealizations
open NativeGeneralLinearSchemeCoordinates

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k]
  (B : Type) [CommRing B] [Algebra (WittVector p k) B] (pi : B) (n : ℕ)

/-- Integral coefficient algebras use the exact original right tensor map. -/
def integralAlgebra (R : PerfectAlgebra p k) : CommAlgCat B :=
  letI : Algebra B (Integral p k B R) := (coefficient p k B R).toAlgebra
  CommAlgCat.of B (Integral p k B R)

/-- Rational coefficient algebras use that same map after actual localization. -/
def rationalAlgebra (R : PerfectAlgebra p k) : CommAlgCat B :=
  letI : Algebra B (Rational p k B pi R) :=
    ((algebraMap (Integral p k B R) (Rational p k B pi R)).comp
      (coefficient p k B R)).toAlgebra
  CommAlgCat.of B (Rational p k B pi R)

variable (P : PointRealization B n)

/-- Actual positive-loop points of the fixed native general linear scheme. -/
abbrev PositivePoints (R : PerfectAlgebra p k) :=
  letI := P.group
  (positiveLoops p k B (scheme B n)).obj R

/-- Actual localized-loop points of the same scheme and coefficient tests. -/
abbrev LoopPoints (R : PerfectAlgebra p k) :=
  letI := P.group
  (loops p k B pi (scheme B n)).obj R

/-- A positive loop's matrix is evaluated on its original integral test algebra. -/
def positiveMatrix (R : PerfectAlgebra p k) (g : PositivePoints p k B n P R) :
    GL (Fin n) (Integral p k B R) :=
  (P.points.hom.app (integralAlgebra p k B R)).hom g

/-- A loop's matrix is evaluated on its original localized test algebra. -/
def loopMatrix (R : PerfectAlgebra p k) (g : LoopPoints p k B pi n P R) :
    GL (Fin n) (Rational p k B pi R) :=
  (P.points.hom.app (rationalAlgebra p k B pi R)).hom g

/-- The original loop presheaf, lifted only to the native sheaf universe. -/
abbrev loopPresheaf : PerfectAlgebra p k ⥤ Type 1 :=
  letI := P.group
  RelativeWittLoopCorrespondences.loopSets p k B pi (scheme B n)

/-- The actual presheaf right quotient by the original positive-loop action. -/
abbrev quotientPresheaf : PerfectAlgebra p k ⥤ Type 1 :=
  letI := P.group
  RelativeWittLoopCorrespondences.grassmannianPresheaf p k B pi (scheme B n)

/-- The fixed coequalizer map on every original general-linear loop. -/
def quotientMap : loopPresheaf p k B pi n P ⟶ quotientPresheaf p k B pi n P :=
  letI := P.group
  RelativeWittLoopCorrespondences.quotient p k B pi (scheme B n)

/-- The genuine fpqc loop quotient, independent of any geometric model. -/
abbrev quotientSheaf :=
  letI := P.group
  RelativeWittLoopCorrespondences.grassmannian p k B pi (scheme B n)

variable (D : ScalarExtension p k B pi n) (A : MatrixAction p k B pi n D)

/-- The prescribed loop lattice is the original matrix-translated standard lattice. -/
def loopLattice (R : PerfectAlgebra p k) (g : LoopPoints p k B pi n P R) :
    RelativeWittLatticeModels.Lattice p k B pi R n :=
  A.act R (loopMatrix p k B pi n P R g) (A.standard R)

/-- A natural orbit map is fixed on every loop by its actual standard-lattice image. -/
structure OrbitCoordinates where
  map : loopPresheaf p k B pi n P ⟶ D.functor
  normalized : ∀ (R : PerfectAlgebra p k) (g : (loopPresheaf p k B pi n P).obj R),
    (map.app R g).down = loopLattice p k B pi n P D A R g.down

/-- The quotient comparison retains the exact prequotient orbit square. -/
structure QuotientComparison (C : OrbitCoordinates p k B pi n P D A) where
  comparison : quotientSheaf p k B pi n P ≅ latticeSheaf p k B pi n D
  normalized :
    (sheafification p k).map (quotientMap p k B pi n P) ≫ comparison.hom =
      (sheafification p k).map C.map

end MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits

namespace MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits

open _root_.CategoryTheory _root_.AlgebraicGeometry
open RelativeWittLoopTests RelativeWittLatticeModels RelativeWittIndRealizations
open NativeGeneralLinearSchemeCoordinates

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k]
  (B : Type) [CommRing B] [Algebra (WittVector p k) B] (pi : B) (n : ℕ)

/-- **The rational test algebra map of a perfect-algebra map.** For a map $f : R \to S$ of
perfect algebras, the $B$-algebra map `rationalAlgebra R → rationalAlgebra S` given by
`rationalMap f`. -/
def rationalAlgebraMap {R S : PerfectAlgebra p k} (f : R ⟶ S) :
    rationalAlgebra p k B pi R ⟶ rationalAlgebra p k B pi S :=
  letI : Algebra B (Rational p k B pi R) :=
    ((algebraMap (Integral p k B R) (Rational p k B pi R)).comp (coefficient p k B R)).toAlgebra
  letI : Algebra B (Rational p k B pi S) :=
    ((algebraMap (Integral p k B S) (Rational p k B pi S)).comp (coefficient p k B S)).toAlgebra
  CommAlgCat.ofHom
    { toRingHom := rationalMap p k B pi f
      commutes' := fun b ↦ by
        change rationalMap p k B pi f (algebraMap _ _ (coefficient p k B R b)) =
          algebraMap _ _ (coefficient p k B S b)
        rw [rationalMap_unit, integralMap_coefficient] }

variable (P : PointRealization B n)

/-- **Loop matrices are natural.** For a map $f : R \to S$ of perfect algebras and a loop $g$ over
$R$, the matrix of the image of $g$ over $S$ is the image under `rationalMap f` of the matrix of
$g$. -/
theorem loopMatrix_map {R S : PerfectAlgebra p k} (f : R ⟶ S) (g : LoopPoints p k B pi n P R) :
    loopMatrix p k B pi n P S
        (letI := P.group; (RelativeWittLoopTests.loops p k B pi (scheme B n)).map f g) =
      Matrix.GeneralLinearGroup.map (rationalMap p k B pi f) (loopMatrix p k B pi n P R g) := by
  let _ : GrpObj (scheme B n) := P.group
  exact ConcreteCategory.congr_hom (P.points.hom.naturality (rationalAlgebraMap p k B pi f)) g

variable (D : ScalarExtension p k B pi n) (A : MatrixAction p k B pi n D)

/-- **The natural orbit map of loops.** The map from the loop presheaf of the general linear group
to the lattice functor sending a loop to its matrix-translated standard lattice
(`loopLattice`); it is natural because the matrix action and the standard lattice are natural
and loop matrices are natural (`loopMatrix_map`). -/
def orbitMap : loopPresheaf p k B pi n P ⟶ D.functor where
  app R := ↾fun g ↦ ULift.up (loopLattice p k B pi n P D A R g.down)
  naturality {R S} f := by
    apply ConcreteCategory.hom_ext
    intro g
    apply ULift.ext
    change loopLattice p k B pi n P D A S
        (letI := P.group; (RelativeWittLoopTests.loops p k B pi (scheme B n)).map f g.down) =
      D.map f (loopLattice p k B pi n P D A R g.down)
    simp only [loopLattice]
    rw [A.naturality, A.standard_naturality, loopMatrix_map]

end MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits

namespace WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry

open MathlibExt.AlgebraicGeometry.RelativeWittLatticeModels
open MathlibExt.AlgebraicGeometry.RelativeWittCoefficientDVRModels
open MathlibExt.AlgebraicGeometry.RelativeWittGeneralLinearOrbits
open MathlibExt.AlgebraicGeometry.NativeGeneralLinearSchemeCoordinates

/-- The natural map on loops is their original matrix-translated standard lattice. -/
def loopLatticeCoordinates (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    (B : Type) [CommRing B] [IsDomain B] [Algebra (WittVector p k) B] (pi : B) (n : ℕ)
    (D : ScalarExtension p k B pi n) (P : PointRealization B n) (A : MatrixAction p k B pi n D)
    (_C : CoefficientData p k B pi) : OrbitCoordinates p k B pi n P D A where
  map := orbitMap p k B pi n P D A
  normalized _ _ := rfl

end WantedExt.AlgebraicGeometry.RelativeWittNativeGeometry
