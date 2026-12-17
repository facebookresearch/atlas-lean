/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.InjectiveKernelImageGeneralizedInverse
public import MathlibExt.Algebra.Homology.HomologicalComplex.Splitting

/-!
# Actual injective differential kernels and images earn normalized splitting

For a complex $K$ in an abelian category, assume the original kernel and image
of each allowed differential are injective. The actual generalized inverses
give its edgewise splitting. The existing normalization then supplies a
reflexive splitting with square-zero consecutive inverse components.
The complex, its terms and its original differentials are unchanged.

Source: derived here.
-/

@[expose] public section

universe u v w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι} (K : HomologicalComplex C c)

/-- **Injective original cycle and boundary objects earn an edgewise splitting.**
For every allowed differential $d_{ij}:K_i\to K_j$, assume the actual objects
$\ker d_{ij}$ and $\operatorname{im}d_{ij}$ are injective. The earned inverse
$g_{ij}$ satisfies $d_{ij}g_{ij}d_{ij}=d_{ij}$, giving a splitting of the same $K$.

Source: derived here. -/
def splittingOfInjectiveDifferentialKernelsImages
    (hK : ∀ i j, c.Rel i j → Injective (kernel (K.d i j)))
    (hB : ∀ i j, c.Rel i j → Injective (Abelian.image (K.d i j))) : Splitting K :=
  Splitting.ofEdgewise (fun i j hij => by
    letI : Injective (kernel (K.d i j)) := hK i j hij
    letI : Injective (Abelian.image (K.d i j)) := hB i j hij
    exact ⟨Abelian.generalizedInverseOfInjectiveKernelImage (K.d i j),
      Abelian.generalizedInverseOfInjectiveKernelImage_outer (K.d i j)⟩)

/-- **The actual complex is split under the two local injectivity conditions.**
The same original $K$ admits reverse-degree inverse components, with zero
components off the shape relation, whenever its original differential kernels
and images are injective on every allowed edge.

Source: derived here. -/
lemma isSplit_of_injectiveDifferentialKernelsImages
    (hK : ∀ i j, c.Rel i j → Injective (kernel (K.d i j)))
    (hB : ∀ i j, c.Rel i j → Injective (Abelian.image (K.d i j))) : IsSplit K :=
  ⟨splittingOfInjectiveDifferentialKernelsImages K hK hB⟩

/-- **Normalization is earned from the actual injective cycle and boundary objects.**
Under the same local hypotheses, normalize the constructed edgewise splitting.
It is a splitting of the original $K$, with unchanged terms and differentials.

Source: derived here. -/
def normalizedSplittingOfInjectiveDifferentialKernelsImages
    (hK : ∀ i j, c.Rel i j → Injective (kernel (K.d i j)))
    (hB : ∀ i j, c.Rel i j → Injective (Abelian.image (K.d i j))) : Splitting K :=
  (splittingOfInjectiveDifferentialKernelsImages K hK hB).normalize

/-- **The normalized inverse components satisfy the reflexive law.** For
the earned splitting $s$, the original maps satisfy
$s_{ij}d_{ji}s_{ij}=s_{ij}$ for all indices $i,j$.

Source: derived here. -/
lemma normalizedSplittingOfInjectiveDifferentialKernelsImages_reflexive
    (hK : ∀ i j, c.Rel i j → Injective (kernel (K.d i j)))
    (hB : ∀ i j, c.Rel i j → Injective (Abelian.image (K.d i j))) (i j : ι) :
    (normalizedSplittingOfInjectiveDifferentialKernelsImages K hK hB).hom i j ≫
        K.d j i ≫
      (normalizedSplittingOfInjectiveDifferentialKernelsImages K hK hB).hom i j =
      (normalizedSplittingOfInjectiveDifferentialKernelsImages K hK hB).hom i j :=
  Splitting.normalize_h_d_h (splittingOfInjectiveDifferentialKernelsImages K hK hB) i j

/-- **Consecutive normalized inverse components have zero composite.** For
the same earned splitting and all $i,j,k$,
$s_{ij}s_{jk}=0$ on the original complex objects.

Source: derived here. -/
lemma normalizedSplittingOfInjectiveDifferentialKernelsImages_squareZero
    (hK : ∀ i j, c.Rel i j → Injective (kernel (K.d i j)))
    (hB : ∀ i j, c.Rel i j → Injective (Abelian.image (K.d i j))) (i j k : ι) :
    (normalizedSplittingOfInjectiveDifferentialKernelsImages K hK hB).hom i j ≫
      (normalizedSplittingOfInjectiveDifferentialKernelsImages K hK hB).hom j k = 0 :=
  Splitting.normalize_hom_comp_hom
    (splittingOfInjectiveDifferentialKernelsImages K hK hB) i j k

end

end HomologicalComplex

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- **Actual injective cochain cycles and boundaries earn normalized row splitting.**
For all $n\in\mathbb Z$, assume the original objects
$Z^n=\ker(d_n)$ and $B^{n+1}=\operatorname{im}(d_n)$ are injective, where
$d_n:K^n\to K^{n+1}$. These two original families give a normalized splitting
of the same unbounded integer-indexed cochain complex.

Source: derived here. -/
def normalizedSplittingOfInjectiveCyclesBoundaries
    (hZ : ∀ n : ℤ, Injective (kernel (K.d n (n + 1))))
    (hB : ∀ n : ℤ, Injective (Abelian.image (K.d n (n + 1)))) :
    HomologicalComplex.Splitting K :=
  HomologicalComplex.normalizedSplittingOfInjectiveDifferentialKernelsImages K
    (fun i j hij => by
      change i + 1 = j at hij
      subst j
      exact hZ i)
    (fun i j hij => by
      change i + 1 = j at hij
      subst j
      exact hB i)

end

end CochainComplex
