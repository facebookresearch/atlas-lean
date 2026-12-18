/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ArrowKernelCokernelSequences
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Native homology defects of original arrow sequences

For additive \(F:C\to D\) between abelian categories and an actual
\(f:X\to Y\), take the native homology of the original kernel or cokernel
sequence mapped by \(F\). These defects are functorial in actual arrow squares.

Their actual original models are respectively
\(\operatorname{coker}(F\ker f\to\ker(Ff))\) and
\(\ker(\operatorname{coker}(Ff)\to F\operatorname{coker}f)\).
All arrows in these formulas are the native kernel and cokernel comparisons.
No exactness of \(F\) is assumed for constructing either defect.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- **Original mapped kernel-sequence homology is a functor of actual source squares.**
For \(f:X\to Y\) in \(\operatorname{Arrow}(C)\), its object is the native
\(H(F(\ker f\to X\to Y))\). On a genuine source square use the original
native kernel-sequence morphism, its mapped short complex and native homology map.

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\).

Source: derived here.
-/
def kernelSequenceDefectFunctor : Arrow C ⥤ D :=
  kernelSequenceFunctor ⋙ F.mapShortComplex ⋙ homologyFunctor D

/-- **Original mapped cokernel-sequence homology is a functor of actual source squares.**
For \(f:X\to Y\), its object is the native
\(H(F(X\to Y\to\operatorname{coker}f))\). Its source maps retain the
original arrows and the native cokernel-sequence map before taking homology.

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\).

Source: derived here.
-/
def cokernelSequenceDefectFunctor : Arrow C ⥤ D :=
  cokernelSequenceFunctor ⋙ F.mapShortComplex ⋙ homologyFunctor D

/-- **The original kernel-sequence defect is the actual cokernel of the native comparison.**
For additive \(F\) and original \(f:X\to Y\), the native incoming cycle lift
is exactly \(\kappa_{F,f}:F(\ker f)\to\ker(Ff)\). Native short-complex homology
gives \(H(F(\ker f\to X\to Y))\cong\operatorname{coker}\kappa_{F,f}\).

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\).

Source: derived here.
-/
def kernelSequenceDefectComparisonIso (f : Arrow C) :
    (kernelSequenceDefectFunctor F).obj f ≅ cokernel (kernelComparison f.hom F) := by
  exact ((kernelSequence f.hom).map F).homologyIsoCokernelLift

/-- **The original cokernel-sequence defect is the actual kernel of the native comparison.**
For the same additive \(F\), the original outgoing cokernel descent is
\(\gamma_{F,f}:\operatorname{coker}(Ff)\to F(\operatorname{coker}f)\).
Native homology gives \(H(F(X\to Y\to\operatorname{coker}f))\cong\ker\gamma_{F,f}\).

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\).

Source: derived here.
-/
def cokernelSequenceDefectComparisonIso (f : Arrow C) :
    (cokernelSequenceDefectFunctor F).obj f ≅ kernel (cokernelComparison f.hom F) := by
  exact ((cokernelSequence f.hom).map F).homologyIsoKernelDesc

/-- **Preservation of the actual original kernel annihilates the kernel-sequence defect.**
If additive \(F\) preserves finite limits, its native kernel comparison is
an isomorphism for every original \(f\). The actual comparison cokernel and
hence the original mapped kernel-sequence homology are zero.

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\). In this declaration \(F\) additionally
preserves finite limits.

Source: derived here.
-/
theorem kernelSequenceDefect_isZero [PreservesFiniteLimits F] (f : Arrow C) :
    IsZero ((kernelSequenceDefectFunctor F).obj f) :=
  (isZero_cokernel_of_epi (kernelComparison f.hom F)).of_iso
    (kernelSequenceDefectComparisonIso F f)

/-- **Preservation of the actual original cokernel annihilates the cokernel-sequence defect.**
For finite-colimit preserving additive \(F\), the native cokernel comparison
is an isomorphism. Its actual kernel and the original mapped cokernel-sequence
homology are therefore zero.

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\). In this declaration \(F\) additionally
preserves finite colimits.

Source: derived here.
-/
theorem cokernelSequenceDefect_isZero [PreservesFiniteColimits F] (f : Arrow C) :
    IsZero ((cokernelSequenceDefectFunctor F).obj f) :=
  (isZero_kernel_of_mono (cokernelComparison f.hom F)).of_iso
    (cokernelSequenceDefectComparisonIso F f)

/-- **An actual additive coefficient transformation acts on the original kernel defect.**
For \(F,G:C\to D\) additive and \(\tau:F\to G\), map the same original
kernel short complex by the native coefficient transformation and apply
native short-complex homology. This defines its actual defect morphism.

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\). The additional \(G,H:C\to D\) are
additive and \(\tau:F\to G\), \(\upsilon:G\to H\) are the indicated actual coefficient
transformations.

Source: derived here.
-/
def kernelSequenceDefectCoefficientMap {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (f : Arrow C) :
    (kernelSequenceDefectFunctor F).obj f ⟶ (kernelSequenceDefectFunctor G).obj f :=
  homologyMap ((kernelSequence f.hom).mapNatTrans τ)

/-- **An actual additive coefficient transformation acts on the original cokernel defect.**
Map the same original cokernel sequence by \(\tau:F\to G\), then apply its
native homology map. Neither coefficient functor needs to be exact.

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\). The additional \(G,H:C\to D\) are
additive and \(\tau:F\to G\), \(\upsilon:G\to H\) are the indicated actual coefficient
transformations.

Source: derived here.
-/
def cokernelSequenceDefectCoefficientMap {F G : C ⥤ D} [F.Additive] [G.Additive]
    (τ : F ⟶ G) (f : Arrow C) :
    (cokernelSequenceDefectFunctor F).obj f ⟶ (cokernelSequenceDefectFunctor G).obj f :=
  homologyMap ((cokernelSequence f.hom).mapNatTrans τ)

/-- **The original kernel-defect coefficient identity is the actual identity morphism.**
For the same additive \(F\) and original arrow \(f\), use the native identity
transformation on all three original kernel-sequence objects before taking homology.

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\). The additional \(G,H:C\to D\) are
additive and \(\tau:F\to G\), \(\upsilon:G\to H\) are the indicated actual coefficient
transformations.

Source: derived here.
-/
theorem kernelSequenceDefectCoefficientMap_id (f : Arrow C) :
    kernelSequenceDefectCoefficientMap (𝟙 F) f = 𝟙 _ := by
  have h : (kernelSequence f.hom).mapNatTrans (𝟙 F) =
      𝟙 ((kernelSequence f.hom).map F) := by
    apply ShortComplex.hom_ext <;> rfl
  rw [kernelSequenceDefectCoefficientMap, h, homologyMap_id]

/-- **Actual kernel-defect coefficient composition retains the original ordered maps.**
For additive \(F,G,H\) and \(\tau:F\to G\), \(\upsilon:G\to H\), the original
coefficient map of \(\upsilon\circ\tau\) is the composite of their actual maps
on \(H(F(\ker f\to X\to Y))\).

Let \(C,D\) be abelian with independent object and morphism universes, \(F:C\to D\) additive,
and \(f:X\to Y\) the original native arrow. Its defects are the native homology objects of the
original kernel and cokernel sequences mapped by \(F\). The additional \(G,H:C\to D\) are
additive and \(\tau:F\to G\), \(\upsilon:G\to H\) are the indicated actual coefficient
transformations.

Source: derived here.
-/
theorem kernelSequenceDefectCoefficientMap_comp {F G H : C ⥤ D}
    [F.Additive] [G.Additive] [H.Additive] (τ : F ⟶ G) (υ : G ⟶ H) (f : Arrow C) :
    kernelSequenceDefectCoefficientMap (τ ≫ υ) f =
      kernelSequenceDefectCoefficientMap τ f ≫ kernelSequenceDefectCoefficientMap υ f := by
  have h : (kernelSequence f.hom).mapNatTrans (τ ≫ υ) =
      (kernelSequence f.hom).mapNatTrans τ ≫ (kernelSequence f.hom).mapNatTrans υ := by
    apply ShortComplex.hom_ext <;> rfl
  rw [kernelSequenceDefectCoefficientMap, h, homologyMap_comp]

end CategoryTheory.ShortComplex
