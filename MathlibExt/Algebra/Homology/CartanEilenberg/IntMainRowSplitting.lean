/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModels
public import MathlibExt.Algebra.Homology.HomologicalComplex.ProjectiveBoundaryKernelSplitting
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyFunctor

/-!
# Integer CE rows through Main's arbitrary-shape splitting owner

The stored CE boundary and homology resolutions have projective terms.
Their original complex equations therefore give projectivity of the
boundary kernels and homology in every nonnegative resolution row.
Main's arbitrary-shape constructor gives an actual splitting of those
rows. Negative rows have zero terms by the original CE support field.

Main's canonical mapped-homology isomorphism is natural for independently
chosen splittings. It gives the coefficient row comparison and its actual
vertical-map square without integer-specific contraction or an additional
zero-homology owner. No input bound, field or splitting certificate is added.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A : ChainComplex C ℤ} (Q : CartanEilenbergResolutionInt A)

/-- Original horizontal boundary projectivity is the same projectivity
of terms in the stored native boundary resolution. -/
theorem rowBoundaryKernel_projective_main (r : ℕ) (q : ℤ) :
    Projective (((Q.bicomplex.flip).X (r : ℤ)).boundaries q) := by
  change Projective ((hBoundaries Q.bicomplex q).X r)
  rw [← Q.boundaryResolution_complex q]
  infer_instance

/-- Original horizontal homology projectivity comes from the stored
homology resolution, with no changed original object or degree. -/
theorem rowHomology_projective_main (r : ℕ) (q : ℤ) :
    Projective (((Q.bicomplex.flip).X (r : ℤ)).homology q) := by
  change Projective ((hHomologyCx Q.bicomplex q).X r)
  rw [← Q.homologyResolution_complex q]
  infer_instance

/-- The actual CE row is split by Main's arbitrary-shape owner. -/
def rowMainSplitting (r : ℤ) : HomologicalComplex.Splitting ((Q.bicomplex.flip).X r) := by
  cases r with
  | ofNat r =>
      exact HomologicalComplex.Splitting.ofProjectiveBoundaryKernelsAndHomology
        ((Q.bicomplex.flip).X (r : ℤ))
        (Q.rowBoundaryKernel_projective_main r) (Q.rowHomology_projective_main r)
  | negSucc r =>
      exact HomologicalComplex.Splitting.ofZero
        (fun i j => (Q.vanishes i (Int.negSucc r) (by omega)).eq_of_src _ _)

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  (G : C ⥤ D) [G.Additive]

/-- The canonical native coefficient-homology comparison of the SAME
original row. Its existence is earned from the stored CE fields. -/
def rowMainCoefficientHomologyIso (r q : ℤ) :
    (((G.mapBicomplexInt Q.bicomplex).flip).X r).homology q ≅
      G.obj (((Q.bicomplex.flip).X r).homology q) :=
  (Q.rowMainSplitting r).mapHomologyIso G q

/-- The canonical row comparison is independent of the splitting used
to earn preservation; no chosen splitting is part of the E₂ data. -/
theorem rowMainCoefficientHomologyIso_eq (r q : ℤ)
    (s : HomologicalComplex.Splitting ((Q.bicomplex.flip).X r)) :
    Q.rowMainCoefficientHomologyIso G r q = s.mapHomologyIso G q :=
  HomologicalComplex.Splitting.mapHomologyIso_eq (Q.rowMainSplitting r) s G q

/-- Actual vertical bicomplex maps commute with the canonical row
comparison even though the row splittings were chosen independently. -/
@[reassoc]
theorem rowMainCoefficientHomologyIso_naturality (r s q : ℤ) :
    homologyMap ((G.mapBicomplexInt Q.bicomplex).flip.d r s) q ≫
        (Q.rowMainCoefficientHomologyIso G s q).hom =
      (Q.rowMainCoefficientHomologyIso G r q).hom ≫
        G.map (homologyMap (Q.bicomplex.flip.d r s) q) :=
  HomologicalComplex.Splitting.mapHomologyIso_naturality
    (Q.rowMainSplitting r) (Q.rowMainSplitting s) (Q.bicomplex.flip.d r s) G q

/-- The original all-integer horizontal-homology resolution complex
comparison retains its actual differentials, not just its objects. -/
def mappedRowMainHomologyComplexIso (q : ℤ) :
    (G.mapBicomplexInt Q.bicomplex).flip.verticalHomologyComplexOfShapes q ≅
      (G.mapHomologicalComplex (.down ℤ)).obj
        (Q.bicomplex.flip.verticalHomologyComplexOfShapes q) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => Q.rowMainCoefficientHomologyIso G r q)
    (fun r s _ => (Q.rowMainCoefficientHomologyIso_naturality G r s q).symm)

/-- The complex comparison has the same canonical native row map at
each original resolution degree. -/
@[simp]
theorem mappedRowMainHomologyComplexIso_hom_f (q r : ℤ) :
    (Q.mappedRowMainHomologyComplexIso G q).hom.f r =
      (Q.rowMainCoefficientHomologyIso G r q).hom := rfl

end CategoryTheory.CartanEilenbergResolutionInt
