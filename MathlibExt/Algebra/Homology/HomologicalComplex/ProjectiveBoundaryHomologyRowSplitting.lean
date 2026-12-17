/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectiveImageCokernelGeneralizedInverse
public import MathlibExt.Algebra.Homology.ProjectiveBoundaryHomologyImageData
public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting
public import Mathlib.Algebra.Homology.Opposite

/-!
# Actual projective boundary and homology data split the whole original row

For an integer chain complex $K$ in an abelian category, projectivity of its
actual boundary and homology objects gives projective images and cokernels
of every incoming differential. Their earned generalized inverses supply the
existing public edgewise splitting. For $K$ over an opposite category, unop
of those actual inverse maps supplies the splitting of the same native unop
row. The existing normalization is applied after that construction.

Source: derived here.
-/

@[expose] public noncomputable section

universe u v uD vD

namespace ChainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex C ℤ)

/-- **Actual projective boundary and homology objects earn the whole row splitting.**
If all original $B_n=\ker(K.\pi_{H,n})$ and $H_n$ are projective, every
incoming differential has projective image and cokernel. Its actual generalized
inverse gives a splitting of the original integer row $K$.

Source: derived here. -/
def splittingOfProjectiveBoundaryHomology
    (hB : ∀ n : ℤ, Projective (kernel (K.homologyπ n)))
    (hH : ∀ n : ℤ, Projective (K.homology n)) : Splitting K :=
  Splitting.ofEdgewise (fun i j hij => by
    change j + 1 = i at hij
    subst i
    letI : Projective (kernel (K.homologyπ j)) := hB j
    letI : Projective (Abelian.image (K.d (j + 1) j)) :=
      HomologicalComplex.originalDifferentialImage_projective_of_boundary K
        (show (ComplexShape.down ℤ).Rel (j + 1) j by change j + 1 = j + 1; rfl)
    letI : Projective (cokernel (K.d (j + 1) j)) :=
      originalIncomingCokernel_projective_of_boundaries_homology K hB hH j
    exact ⟨Abelian.generalizedInverseOfProjectiveImageCokernel (K.d (j + 1) j),
      Abelian.generalizedInverseOfProjectiveImageCokernel_outer (K.d (j + 1) j)⟩)

end ChainComplex

namespace ChainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : ChainComplex Cᵒᵖ ℤ)

/-- **The original opposite row earns a splitting of its actual native unop row.**
For projective original $B_n,H_n$ in $C^{\mathrm{op}}$, take the generalized
inverse of $K.d_{n+1,n}$ and unop its actual $dgd=d$ identity. This directly
splits $K^{\mathrm{unop}}$, without relabelling an opposite-cycle object.

Source: derived here. -/
def unopSplittingOfProjectiveBoundaryHomology
    (hB : ∀ n : ℤ, Projective (kernel (K.homologyπ n)))
    (hH : ∀ n : ℤ, Projective (K.homology n)) : Splitting K.unop :=
  Splitting.ofEdgewise (fun i j hij => by
    change i + 1 = j at hij
    subst j
    letI : Projective (kernel (K.homologyπ i)) := hB i
    letI : Projective (Abelian.image (K.d (i + 1) i)) :=
      HomologicalComplex.originalDifferentialImage_projective_of_boundary K
        (show (ComplexShape.down ℤ).Rel (i + 1) i by change i + 1 = i + 1; rfl)
    letI : Projective (cokernel (K.d (i + 1) i)) :=
      originalIncomingCokernel_projective_of_boundaries_homology K hB hH i
    let g := Abelian.generalizedInverseOfProjectiveImageCokernel (K.d (i + 1) i)
    refine ⟨g.unop, ?_⟩
    have h := congrArg (fun f : K.X (i + 1) ⟶ K.X i => f.unop)
      (Abelian.generalizedInverseOfProjectiveImageCokernel_outer (K.d (i + 1) i))
    simpa only [unop_comp, Category.assoc] using h)

/-- **The same native unop row has an earned normalized splitting.** For the
actual opposite boundary/homology hypotheses above, normalize the constructed
splitting of $K^{\mathrm{unop}}$; its terms and differentials remain unchanged.

Source: derived here. -/
def normalizedUnopSplittingOfProjectiveBoundaryHomology
    (hB : ∀ n : ℤ, Projective (kernel (K.homologyπ n)))
    (hH : ∀ n : ℤ, Projective (K.homology n)) : Splitting K.unop :=
  (unopSplittingOfProjectiveBoundaryHomology K hB hH).normalize

/-- **Mapping the actual split unop row requires no exact coefficient functor.**
For a zero-preserving $F:C\to D$ between abelian categories, the original
splitting maps to the actual mapped unop row. Its normalization in $D$ is earned
from those same maps, with no exactness or splitting premise on $F$.

Source: derived here. -/
def mappedNormalizedUnopSplittingOfProjectiveBoundaryHomology
    (hB : ∀ n : ℤ, Projective (kernel (K.homologyπ n)))
    (hH : ∀ n : ℤ, Projective (K.homology n))
    {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    Splitting ((F.mapHomologicalComplex (ComplexShape.down ℤ).symm).obj K.unop) :=
  ((unopSplittingOfProjectiveBoundaryHomology K hB hH).map F).normalize

end ChainComplex
