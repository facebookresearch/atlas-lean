/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Codex
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.Int
public import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveSplitting
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegreeImages
public import MathlibExt.Algebra.Homology.CartanEilenberg.SecondPage

/-!
# The integer Cartan--Eilenberg signed row comparison

The supplied boundary and homology resolutions give projectivity in each
nonnegative resolution row. The negative rows vanish. Consequently the
actual rows are split and the canonical mapped row-homology comparison
applies. Its all-integer sign normalization and the supplied homology
resolution compute the ordinary derived-functor objects.

No existence, column/cycle-resolution, total-augmentation or spectral-sequence
theorem is used as a proof provider.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory

universe u v uD vD

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A A' : ChainComplex C ℤ}

/-- The actual nonnegative resolution row splits by projectivity extracted
from the supplied boundary and homology resolutions. -/
def CartanEilenbergResolutionInt.rowSplittingNat
    (Q : CartanEilenbergResolutionInt A) (n : ℕ) :
    Splitting ((Q.bicomplex.flip).X (n : ℤ)) := by
  let K := (Q.bicomplex.flip).X (n : ℤ)
  have hB (q : ℤ) : Projective (kernel (K.homologyπ q)) := by
    obtain ⟨R, hR, _⟩ := Q.boundaries_resolution q
    have h : Projective ((hBoundaries Q.bicomplex q).X n) := by
      rw [← hR]
      exact R.projective n
    exact h
  have hH (q : ℤ) : Projective (K.homology q) := by
    obtain ⟨R, hR, _⟩ := Q.homology_resolution q
    have h : Projective ((hHomologyCx Q.bicomplex q).X n) := by
      rw [← hR]
      exact R.projective n
    exact h
  exact Splitting.ofProjectiveImagesAndHomology K (fun q => by
    have hnext : (ComplexShape.down ℤ).next q = q - 1 :=
      (ComplexShape.down ℤ).next_eq' (by change (q - 1) + 1 = q; omega)
    have hprev : (ComplexShape.down ℤ).prev (q - 1) = q :=
      (ComplexShape.down ℤ).prev_eq' (by change (q - 1) + 1 = q; omega)
    have hImage :
        Abelian.image (K.d ((ComplexShape.down ℤ).prev (q - 1)) (q - 1)) =
          Abelian.image (K.d q ((ComplexShape.down ℤ).next q)) :=
      (congrArg (fun i : ℤ => Abelian.image (K.d i (q - 1))) hprev).trans
        (congrArg (fun j : ℤ => Abelian.image (K.d q j)) hnext).symm
    exact Projective.of_iso
      ((incomingImageKernelIso K (q - 1)).symm ≪≫ eqToIso hImage) (hB (q - 1))) hH

/-- Every actual integer resolution row splits; negative rows use the
recorded upper-half-plane vanishing rather than an existence theorem. -/
def CartanEilenbergResolutionInt.rowSplitting (Q : CartanEilenbergResolutionInt A) :
    ∀ p : ℤ, Splitting ((Q.bicomplex.flip).X p)
  | Int.ofNat n => Q.rowSplittingNat n
  | Int.negSucc n => Splitting.ofZero (fun i _ =>
      (Q.vanishes i (Int.negSucc n) (by omega)).eq_zero_of_src _)

variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The actual signed mapped row-homology complex compares with the
termwise image of the original row-homology complex, in every integer degree. -/
def CartanEilenbergResolutionInt.signedRowHomologyComplexIsoInt
    (Q : CartanEilenbergResolutionInt A) (F : C ⥤ D) [F.Additive] (q : ℤ) :
    signedVerticalHomologyComplex
        (((F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
          (ComplexShape.down ℤ)).obj Q.bicomplex.flip) q ≅
      (F.mapHomologicalComplex (ComplexShape.down ℤ)).obj
        (Q.bicomplex.flip.verticalHomologyComplexOfShapes q) :=
  signedVerticalHomologyComplexIso
      (((F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
        (ComplexShape.down ℤ)).obj Q.bicomplex.flip) q ≪≫
    verticalHomologyComplexMapFunctorIso Q.bicomplex.flip q Q.rowSplitting F

/-- The integer row comparison is natural for actual bicomplex maps,
without any alignment condition on the constructed row splittings. -/
@[reassoc]
theorem CartanEilenbergResolutionInt.signedRowHomologyComplexIsoInt_naturality
    (Q : CartanEilenbergResolutionInt A) (Q' : CartanEilenbergResolutionInt A')
    (w : Q.bicomplex.flip ⟶ Q'.bicomplex.flip)
    (F : C ⥤ D) [F.Additive] (q : ℤ) :
    signedVerticalHomologyComplexMap
        (((F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
          (ComplexShape.down ℤ)).map w) q ≫
        (Q'.signedRowHomologyComplexIsoInt F q).hom =
      (Q.signedRowHomologyComplexIsoInt F q).hom ≫
        (F.mapHomologicalComplex (ComplexShape.down ℤ)).map
          (verticalHomologyComplexMapOfShapes w q) := by
  let G := (F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
    (ComplexShape.down ℤ)
  have hsign := signedVerticalHomologyComplexIso_naturality (G.map w) q
  have hmap := verticalHomologyComplexMapFunctorIso_naturality
    Q.rowSplitting Q'.rowSplitting w q F
  change signedVerticalHomologyComplexMap (G.map w) q ≫
      ((signedVerticalHomologyComplexIso (G.obj Q'.bicomplex.flip) q).hom ≫
        (verticalHomologyComplexMapFunctorIso Q'.bicomplex.flip q Q'.rowSplitting F).hom) =
    ((signedVerticalHomologyComplexIso (G.obj Q.bicomplex.flip) q).hom ≫
      (verticalHomologyComplexMapFunctorIso Q.bicomplex.flip q Q.rowSplitting F).hom) ≫ _
  rw [← Category.assoc, hsign, Category.assoc, hmap]
  exact (Category.assoc _ _ _).symm

/-- Nonnegative restriction of the signed row comparison targets the degreewise
image under `F` of the supplied horizontal-homology resolution complex. -/
def CartanEilenbergResolutionInt.signedRowHomologyComplexIso
    (Q : CartanEilenbergResolutionInt A) (F : C ⥤ D) [F.Additive] (q : ℤ) :
    (ComplexShape.embeddingDownNatToInt.restrictionFunctor D).obj
        (signedVerticalHomologyComplex
          (((F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
            (ComplexShape.down ℤ)).obj Q.bicomplex.flip) q) ≅
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (hHomologyCx Q.bicomplex q) :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor D).mapIso
    (Q.signedRowHomologyComplexIsoInt F q)

/-- The signed mapped row homology computes the ordinary left-derived
functor using exactly the projective resolution supplied by `Q`. -/
def CartanEilenbergResolutionInt.signedRowLeftDerivedIso [HasProjectiveResolutions C]
    (Q : CartanEilenbergResolutionInt A) (F : C ⥤ D) [F.Additive] (q : ℤ) (n : ℕ) :
    ((ComplexShape.embeddingDownNatToInt.restrictionFunctor D).obj
      (signedVerticalHomologyComplex
        (((F.mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
          (ComplexShape.down ℤ)).obj Q.bicomplex.flip) q)).homology n ≅
      (F.leftDerived n).obj (A.homology q) := by
  let R := Classical.choose (Q.homology_resolution q)
  have hR : R.complex = hHomologyCx Q.bicomplex q := by
    obtain ⟨hR, _⟩ := Classical.choose_spec (Q.homology_resolution q)
    exact hR
  exact signedVerticalHomologyLeftDerivedIso Q.bicomplex.flip q Q.rowSplitting F R hR n

end CategoryTheory

end
