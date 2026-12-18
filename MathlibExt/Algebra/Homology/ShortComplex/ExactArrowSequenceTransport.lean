/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ArrowKernelCokernelSequences
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual exact-functor transport of original arrow sequences

Let \(F:C\to D\) be additive between abelian categories. Preservation of
finite limits gives the native original kernel comparison isomorphism;
finite-colimit preservation gives its native cokernel counterpart.
Together with identity maps on the original images of the arrow objects,
these give isomorphisms of the native original short complexes.

The comparisons commute with actual arrow squares. No original arrow,
kernel inclusion, cokernel projection or model is replaced.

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

/-- **Finite-limit preservation gives the actual original kernel-sequence isomorphism.**
For the original \(f:X\to Y\), its first component is the native
\(F(\ker f)\cong\ker(Ff)\); its remaining components are identities on
\(FX,FY\). Thus the original augmentation maps are retained.

Let \(C,D\) be abelian with independent object and morphism universes and \(F:C\to D\)
additive, preserving finite limits. The input \(f:X\to Y\) and every \(\alpha:f\to g\) below
are the original native arrow and actual source square.

Source: derived here.
-/
def kernelSequenceExactIso [PreservesFiniteLimits F] {X Y : C} (f : X ⟶ Y) :
    (kernelSequence f).map F ≅ kernelSequence (F.map f) :=
  ShortComplex.isoMk (PreservesKernel.iso F f) (Iso.refl _) (Iso.refl _)
    (by simp only [kernelSequence, ShortComplex.map, PreservesKernel.iso_hom,
      kernelComparison_comp_ι, Category.comp_id])
    (by simp only [kernelSequence, ShortComplex.map, Category.comp_id, Category.id_comp])

/-- **Finite-colimit preservation gives the actual original cokernel-sequence isomorphism.**
For the same original \(f\), its first two components are identities on
\(FX,FY\), and its third is the native \(F(\operatorname{coker}f)\cong
\operatorname{coker}(Ff)\). The original cokernel projection is retained.

Let \(C,D\) be abelian with independent object and morphism universes and \(F:C\to D\)
additive, preserving finite colimits. The input \(f:X\to Y\) and every \(\alpha:f\to g\) below
are the original native arrow and actual source square.

Source: derived here.
-/
def cokernelSequenceExactIso [PreservesFiniteColimits F] {X Y : C} (f : X ⟶ Y) :
    (cokernelSequence f).map F ≅ cokernelSequence (F.map f) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (PreservesCokernel.iso F f)
    (by simp only [cokernelSequence, ShortComplex.map, Category.comp_id, Category.id_comp])
    (by simp only [cokernelSequence, ShortComplex.map, Category.id_comp,
      PreservesCokernel.π_iso_hom])

/-- **The actual kernel-sequence comparison has its literal native first component.**
For \(f:X\to Y\) and finite-limit preserving additive \(F\), this component
is the native kernel comparison \(F(\ker f)\to\ker(Ff)\).

Let \(C,D\) be abelian with independent object and morphism universes and \(F:C\to D\)
additive, preserving finite limits. The input \(f:X\to Y\) and every \(\alpha:f\to g\) below
are the original native arrow and actual source square.

Source: derived here.
-/
theorem kernelSequenceExactIso_first [PreservesFiniteLimits F] {X Y : C} (f : X ⟶ Y) :
    (kernelSequenceExactIso F f).hom.τ₁ = kernelComparison f F := by
  simp only [kernelSequenceExactIso, isoMk_hom_τ₁, PreservesKernel.iso_hom]

/-- **The actual cokernel-sequence comparison has its literal native third component.**
For \(f\) and finite-colimit preserving additive \(F\), it is the native
cokernel-preservation isomorphism \(F(\operatorname{coker}f)\to\operatorname{coker}(Ff)\).

Let \(C,D\) be abelian with independent object and morphism universes and \(F:C\to D\)
additive, preserving finite colimits. The input \(f:X\to Y\) and every \(\alpha:f\to g\) below
are the original native arrow and actual source square.

Source: derived here.
-/
theorem cokernelSequenceExactIso_third [PreservesFiniteColimits F] {X Y : C} (f : X ⟶ Y) :
    (cokernelSequenceExactIso F f).hom.τ₃ = (PreservesCokernel.iso F f).hom := rfl

/-- **Actual source arrow squares commute with the native kernel-sequence comparisons.**
For \(\alpha:f\to g\) in \(\operatorname{Arrow}(C)\), map the original square
by \(F\). The original mapped sequence square followed by the target chart
is the original source chart followed by the mapped native kernel-sequence square.

Let \(C,D\) be abelian with independent object and morphism universes and \(F:C\to D\)
additive, preserving finite limits. The input \(f:X\to Y\) and every \(\alpha:f\to g\) below
are the original native arrow and actual source square.

Source: derived here.
-/
theorem kernelSequenceExactIso_naturality [PreservesFiniteLimits F]
    {f g : Arrow C} (α : f ⟶ g) :
    F.mapShortComplex.map (kernelSequenceMap α) ≫ (kernelSequenceExactIso F g.hom).hom =
      (kernelSequenceExactIso F f.hom).hom ≫ kernelSequenceMap (F.mapArrow.map α) := by
  apply ShortComplex.hom_ext
  · change F.map (kernel.map f.hom g.hom α.left α.right α.w.symm) ≫
      kernelComparison g.hom F = kernelComparison f.hom F ≫
        kernel.map (F.map f.hom) (F.map g.hom) (F.map α.left) (F.map α.right) _
    exact (kernelComparison_comp_kernel_map f.hom F g.hom α.left α.right α.w.symm).symm
  · simp only [Functor.mapShortComplex, kernelSequenceMap, kernelSequenceExactIso,
      isoMk_hom_τ₂, Category.comp_id, Category.id_comp]
  · simp only [Functor.mapShortComplex, kernelSequenceMap, kernelSequenceExactIso,
      isoMk_hom_τ₃, Category.comp_id, Category.id_comp]

/-- **Actual source arrow squares commute with the native cokernel-sequence comparisons.**
For \(\alpha:f\to g\), retain both original cokernel projections and the
actual mapped arrow square. Cancellation by the epic mapped original
projection gives the third-component equality of the comparison square.

Let \(C,D\) be abelian with independent object and morphism universes and \(F:C\to D\)
additive, preserving finite colimits. The input \(f:X\to Y\) and every \(\alpha:f\to g\) below
are the original native arrow and actual source square.

Source: derived here.
-/
theorem cokernelSequenceExactIso_naturality [PreservesFiniteColimits F]
    {f g : Arrow C} (α : f ⟶ g) :
    F.mapShortComplex.map (cokernelSequenceMap α) ≫
        (cokernelSequenceExactIso F g.hom).hom =
      (cokernelSequenceExactIso F f.hom).hom ≫ cokernelSequenceMap (F.mapArrow.map α) := by
  apply ShortComplex.hom_ext
  · simp only [Functor.mapShortComplex, cokernelSequenceMap, cokernelSequenceExactIso,
      isoMk_hom_τ₁, Category.comp_id, Category.id_comp]
  · simp only [Functor.mapShortComplex, cokernelSequenceMap, cokernelSequenceExactIso,
      isoMk_hom_τ₂, Category.comp_id, Category.id_comp]
  · apply (cancel_epi (F.map (cokernel.π f.hom))).mp
    change F.map (cokernel.π f.hom) ≫
        (F.map (cokernel.map f.hom g.hom α.left α.right α.w.symm) ≫
          (PreservesCokernel.iso F g.hom).hom) =
      F.map (cokernel.π f.hom) ≫
        ((PreservesCokernel.iso F f.hom).hom ≫
          cokernel.map (F.map f.hom) (F.map g.hom) (F.map α.left) (F.map α.right) _)
    rw [← Category.assoc, ← F.map_comp]
    simp only [cokernel.map, cokernel.π_desc, F.map_comp, Category.assoc,
      PreservesCokernel.π_iso_hom, PreservesCokernel.π_iso_hom_assoc]

/-- **An actual original short exact kernel sequence stays short exact under exact coefficients.**
For epic \(f\) and additive \(F\) preserving finite limits and colimits,
apply the native exact-functor map to the original short exact kernel sequence.

Let \(C,D\) be abelian with independent object and morphism universes and \(F:C\to D\)
additive, preserving finite limits and colimits. The input \(f:X\to Y\) and every
\(\alpha:f\to g\) below are the original native arrow and actual source square.

Source: derived here.
-/
theorem kernelSequence_map_shortExact [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : C} (f : X ⟶ Y) [Epi f] : ((kernelSequence f).map F).ShortExact :=
  (kernelSequence_shortExact f).map_of_exact F

/-- **An actual original short exact cokernel sequence stays short exact under exact coefficients.**
For monic \(f\) and the same exact additive \(F\), apply the native
exact-functor map to the original short exact cokernel sequence.

Let \(C,D\) be abelian with independent object and morphism universes and \(F:C\to D\)
additive, preserving finite limits and colimits. The input \(f:X\to Y\) and every
\(\alpha:f\to g\) below are the original native arrow and actual source square.

Source: derived here.
-/
theorem cokernelSequence_map_shortExact [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : C} (f : X ⟶ Y) [Mono f] : ((cokernelSequence f).map F).ShortExact :=
  (cokernelSequence_shortExact f).map_of_exact F

end CategoryTheory.ShortComplex
