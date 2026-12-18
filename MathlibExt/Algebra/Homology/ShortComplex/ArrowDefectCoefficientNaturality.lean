/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ArrowSequenceDefectFunctors

/-!
# Actual coefficient naturality of original arrow-sequence defects

For additive \(F,G:C\to D\) between abelian categories, every actual
\(\tau:F\to G\) acts on the native homology defects of the original arrow
sequences. Its source naturality comes from the three actual coefficient
naturality squares before taking short-complex homology.

An actual coefficient natural isomorphism gives isomorphisms of these same
defect objects. Neither coefficient functor is required to be exact.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- **The actual kernel-defect coefficient maps are natural in original source squares.**
For \(\tau:F\to G\) and \(\alpha:f\to g\) in \(\operatorname{Arrow}(C)\),
first transport the original kernel sequence by \(\alpha\), then \(\tau\).
The result equals coefficient transport first and the original \(G\)-mapped square second.

Let \(C,D\) be abelian with independent universes and \(F,G:C\to D\) additive. The coefficient
input is an actual \(\tau:F\to G\), or \(\tau:F\cong G\) in the isomorphism declarations;
every original \(f\) and \(\alpha:f\to g\) is a native arrow or source square.

Source: derived here.
-/
theorem kernelSequenceDefectCoefficientMap_naturality (τ : F ⟶ G)
    {f g : Arrow C} (α : f ⟶ g) :
    (kernelSequenceDefectFunctor F).map α ≫ kernelSequenceDefectCoefficientMap τ g =
      kernelSequenceDefectCoefficientMap τ f ≫ (kernelSequenceDefectFunctor G).map α := by
  have h : F.mapShortComplex.map (kernelSequenceMap α) ≫
      (kernelSequence g.hom).mapNatTrans τ =
        (kernelSequence f.hom).mapNatTrans τ ≫
          G.mapShortComplex.map (kernelSequenceMap α) := by
    apply ShortComplex.hom_ext
    · exact τ.naturality (kernelSequenceMap α).τ₁
    · exact τ.naturality α.left
    · exact τ.naturality α.right
  change homologyMap (F.mapShortComplex.map (kernelSequenceMap α)) ≫
      homologyMap ((kernelSequence g.hom).mapNatTrans τ) =
        homologyMap ((kernelSequence f.hom).mapNatTrans τ) ≫
          homologyMap (G.mapShortComplex.map (kernelSequenceMap α))
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg homologyMap h

/-- **The actual cokernel-defect coefficient maps are natural in original source squares.**
Use the original \(a,b\) and native cokernel map of \(\alpha\). Naturality of
\(\tau\) on those three arrows gives the actual short-complex square and hence
its original mapped homology square.

Let \(C,D\) be abelian with independent universes and \(F,G:C\to D\) additive. The coefficient
input is an actual \(\tau:F\to G\), or \(\tau:F\cong G\) in the isomorphism declarations;
every original \(f\) and \(\alpha:f\to g\) is a native arrow or source square.

Source: derived here.
-/
theorem cokernelSequenceDefectCoefficientMap_naturality (τ : F ⟶ G)
    {f g : Arrow C} (α : f ⟶ g) :
    (cokernelSequenceDefectFunctor F).map α ≫ cokernelSequenceDefectCoefficientMap τ g =
      cokernelSequenceDefectCoefficientMap τ f ≫ (cokernelSequenceDefectFunctor G).map α := by
  have h : F.mapShortComplex.map (cokernelSequenceMap α) ≫
      (cokernelSequence g.hom).mapNatTrans τ =
        (cokernelSequence f.hom).mapNatTrans τ ≫
          G.mapShortComplex.map (cokernelSequenceMap α) := by
    apply ShortComplex.hom_ext
    · exact τ.naturality α.left
    · exact τ.naturality α.right
    · exact τ.naturality (cokernelSequenceMap α).τ₃
  change homologyMap (F.mapShortComplex.map (cokernelSequenceMap α)) ≫
      homologyMap ((cokernelSequence g.hom).mapNatTrans τ) =
        homologyMap ((cokernelSequence f.hom).mapNatTrans τ) ≫
          homologyMap (G.mapShortComplex.map (cokernelSequenceMap α))
  rw [← homologyMap_comp, ← homologyMap_comp]
  exact congrArg homologyMap h

/-- **An actual additive coefficient transformation is a kernel-defect natural transformation.**
Its component at each original \(f\) is the native homology coefficient map
of the same kernel sequence, and its naturality is the just-proved actual square.

Let \(C,D\) be abelian with independent universes and \(F,G:C\to D\) additive. The coefficient
input is an actual \(\tau:F\to G\), or \(\tau:F\cong G\) in the isomorphism declarations;
every original \(f\) and \(\alpha:f\to g\) is a native arrow or source square.

Source: derived here.
-/
def kernelSequenceDefectCoefficientNat (τ : F ⟶ G) :
    kernelSequenceDefectFunctor F ⟶ kernelSequenceDefectFunctor G where
  app f := kernelSequenceDefectCoefficientMap τ f
  naturality α := kernelSequenceDefectCoefficientMap_naturality τ α

/-- **An actual additive coefficient transformation is a cokernel-defect natural transformation.**
Its component at \(f\) is the native homology coefficient map of the same
original cokernel sequence, with the original source-square naturality.

Let \(C,D\) be abelian with independent universes and \(F,G:C\to D\) additive. The coefficient
input is an actual \(\tau:F\to G\), or \(\tau:F\cong G\) in the isomorphism declarations;
every original \(f\) and \(\alpha:f\to g\) is a native arrow or source square.

Source: derived here.
-/
def cokernelSequenceDefectCoefficientNat (τ : F ⟶ G) :
    cokernelSequenceDefectFunctor F ⟶ cokernelSequenceDefectFunctor G where
  app f := cokernelSequenceDefectCoefficientMap τ f
  naturality α := cokernelSequenceDefectCoefficientMap_naturality τ α

/-- **An actual coefficient natural isomorphism identifies the original kernel-defect objects.**
For \(\tau:F\cong G\) and original \(f\), apply the native homology functor
to the native short-complex isomorphism of the original kernel sequence.

Let \(C,D\) be abelian with independent universes and \(F,G:C\to D\) additive. The coefficient
input is an actual \(\tau:F\to G\), or \(\tau:F\cong G\) in the isomorphism declarations;
every original \(f\) and \(\alpha:f\to g\) is a native arrow or source square.

Source: derived here.
-/
def kernelSequenceDefectCoefficientIso (τ : F ≅ G) (f : Arrow C) :
    (kernelSequenceDefectFunctor F).obj f ≅ (kernelSequenceDefectFunctor G).obj f :=
  (homologyFunctor D).mapIso ((kernelSequence f.hom).mapNatIso τ)

/-- **An actual coefficient natural isomorphism identifies the original cokernel-defect objects.**
Use the native short-complex isomorphism on the same original cokernel
sequence and its native homology isomorphism.

Let \(C,D\) be abelian with independent universes and \(F,G:C\to D\) additive. The coefficient
input is an actual \(\tau:F\to G\), or \(\tau:F\cong G\) in the isomorphism declarations;
every original \(f\) and \(\alpha:f\to g\) is a native arrow or source square.

Source: derived here.
-/
def cokernelSequenceDefectCoefficientIso (τ : F ≅ G) (f : Arrow C) :
    (cokernelSequenceDefectFunctor F).obj f ≅ (cokernelSequenceDefectFunctor G).obj f :=
  (homologyFunctor D).mapIso ((cokernelSequence f.hom).mapNatIso τ)

/-- **The coefficient kernel-defect isomorphism has the original coefficient map as its forward
  map.**
For actual \(\tau:F\cong G\), the forward component is precisely the
original kernel-sequence homology map of \(\tau_{\mathrm{hom}}\).

Let \(C,D\) be abelian with independent universes and \(F,G:C\to D\) additive. The coefficient
input is an actual \(\tau:F\to G\), or \(\tau:F\cong G\) in the isomorphism declarations;
every original \(f\) and \(\alpha:f\to g\) is a native arrow or source square.

Source: derived here.
-/
theorem kernelSequenceDefectCoefficientIso_hom (τ : F ≅ G) (f : Arrow C) :
    (kernelSequenceDefectCoefficientIso τ f).hom =
      kernelSequenceDefectCoefficientMap τ.hom f := rfl

/-- **The coefficient cokernel-defect isomorphism has the original coefficient map as its forward
  map.**
The forward component is the original cokernel-sequence homology map of
\(\tau_{\mathrm{hom}}\), retaining the original sequence and its objects.

Let \(C,D\) be abelian with independent universes and \(F,G:C\to D\) additive. The coefficient
input is an actual \(\tau:F\to G\), or \(\tau:F\cong G\) in the isomorphism declarations;
every original \(f\) and \(\alpha:f\to g\) is a native arrow or source square.

Source: derived here.
-/
theorem cokernelSequenceDefectCoefficientIso_hom (τ : F ≅ G) (f : Arrow C) :
    (cokernelSequenceDefectCoefficientIso τ f).hom =
      cokernelSequenceDefectCoefficientMap τ.hom f := rfl

end CategoryTheory.ShortComplex
