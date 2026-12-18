/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ModuleRangeComparisonSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Original comparison sequence extension classes and exact transport

For a module arrow \(f:M\to N\), the original native range factorization
gives two actual short exact sequences. Their native extension classes are
functorial under genuine source arrow squares.

An additive exact functor maps these original classes by native
\(\operatorname{Ext.mapExactFunctor}\). Its native kernel or cokernel comparison
then reads the extension class of the canonical mapped arrow sequence.
The same original classes admit native iterated exact target transport.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.ShortComplex

universe uR v w uD vD wD uT vT wT

variable {R : Type uR} [Ring R] [HasExt.{w} (ModuleCat.{v} R)]

/-- **The original kernel-to-range sequence has its actual native extension class.**
For \(f:M\to N\) in \(\operatorname{ModuleCat}R\), this is the class in
\(\operatorname{Ext}^1(\operatorname{im}f,\ker(f|_{\operatorname{im}f}))\)
of the original native short exact kernel-to-range sequence.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion.

Source: derived here.
-/
def moduleKernelRangeExtensionClass (f : Arrow (ModuleCat.{v} R)) :
    Ext ((moduleKernelRangeSequenceFunctor.obj f).X₃)
      ((moduleKernelRangeSequenceFunctor.obj f).X₁) 1 :=
  (moduleKernelRangeSequence_shortExact f).extClass

/-- **The original range-to-cokernel sequence has its actual native extension class.**
For the same original \(f\), this is the class in
\(\operatorname{Ext}^1(\operatorname{coker}(\operatorname{im}f\hookrightarrow N),
\operatorname{im}f)\) of its native short exact cokernel sequence.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion.

Source: derived here.
-/
def moduleRangeCokernelExtensionClass (f : Arrow (ModuleCat.{v} R)) :
    Ext ((moduleRangeCokernelSequenceFunctor.obj f).X₃)
      ((moduleRangeCokernelSequenceFunctor.obj f).X₁) 1 :=
  (moduleRangeCokernelSequence_shortExact f).extClass

/-- **Genuine original source squares retain the native kernel-to-range class equality.**
For \(\alpha:f\to g\), let \(s_1,s_3\) be its actual original kernel/range
sequence components. The equality is
\(\xi_f\circ s_1=s_3\circ\xi_g\), using native degree-zero Ext composition.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion.

Source: derived here.
-/
theorem moduleKernelRangeExtensionClass_naturality
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    (moduleKernelRangeExtensionClass f).comp
        (Ext.mk₀ ((moduleKernelRangeSequenceFunctor.map α).τ₁)) (add_zero 1) =
      (Ext.mk₀ ((moduleKernelRangeSequenceFunctor.map α).τ₃)).comp
        (moduleKernelRangeExtensionClass g) (zero_add 1) :=
  (moduleKernelRangeSequence_shortExact f).extClass_naturality
    (moduleKernelRangeSequence_shortExact g) (moduleKernelRangeSequenceFunctor.map α)

/-- **Genuine original source squares retain the native range-to-cokernel class equality.**
Its actual range and cokernel components act on the original extension
classes through the native short exact sequence naturality square.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion.

Source: derived here.
-/
theorem moduleRangeCokernelExtensionClass_naturality
    {f g : Arrow (ModuleCat.{v} R)} (α : f ⟶ g) :
    (moduleRangeCokernelExtensionClass f).comp
        (Ext.mk₀ ((moduleRangeCokernelSequenceFunctor.map α).τ₁)) (add_zero 1) =
      (Ext.mk₀ ((moduleRangeCokernelSequenceFunctor.map α).τ₃)).comp
        (moduleRangeCokernelExtensionClass g) (zero_add 1) :=
  (moduleRangeCokernelSequence_shortExact f).extClass_naturality
    (moduleRangeCokernelSequence_shortExact g) (moduleRangeCokernelSequenceFunctor.map α)

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (E : ModuleCat.{v} R ⥤ D) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- **Exact target coefficients send the original kernel-to-range extension class literally.**
Native \(\operatorname{Ext.mapExactFunctor}\) sends the original class to
that of the same short exact kernel/range sequence mapped by \(E\).
No replacement sequence or coefficient chart is supplied.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion. The
actual \(E:\operatorname{ModuleCat}(R)\to D\) is additive and exact, with \(D\) abelian and
its native \(\operatorname{HasExt}\) context.

Source: derived here.
-/
theorem moduleKernelRangeExtensionClass_map (f : Arrow (ModuleCat.{v} R)) :
    (moduleKernelRangeExtensionClass f).mapExactFunctor E =
      ((moduleKernelRangeSequence_shortExact f).map_of_exact E).extClass :=
  Ext.mapExactFunctor_extClass E (moduleKernelRangeSequence_shortExact f)

/-- **Exact target coefficients send the original range-to-cokernel extension class literally.**
The native exact-functor Ext map gives the class of the actual original
cokernel sequence mapped by \(E\), with all three mapped objects retained.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion. The
actual \(E:\operatorname{ModuleCat}(R)\to D\) is additive and exact, with \(D\) abelian and
its native \(\operatorname{HasExt}\) context.

Source: derived here.
-/
theorem moduleRangeCokernelExtensionClass_map (f : Arrow (ModuleCat.{v} R)) :
    (moduleRangeCokernelExtensionClass f).mapExactFunctor E =
      ((moduleRangeCokernelSequence_shortExact f).map_of_exact E).extClass :=
  Ext.mapExactFunctor_extClass E (moduleRangeCokernelSequence_shortExact f)

/-- **The native mapped kernel comparison reads the canonical target kernel extension.**
Let \(a_f:M\to\operatorname{im}f\) be the original range restriction.
The actual comparison \(E\ker a_f\to\ker(Ea_f)\) transports the native mapped
class to the extension class of the canonical kernel sequence of \(Ea_f\).

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion. The
actual \(E:\operatorname{ModuleCat}(R)\to D\) is additive and exact, with \(D\) abelian and
its native \(\operatorname{HasExt}\) context.

Source: derived here.
-/
theorem moduleKernelRangeExtensionClass_canonical (f : Arrow (ModuleCat.{v} R)) :
    ((moduleKernelRangeExtensionClass f).mapExactFunctor E).comp
        (Ext.mk₀ (PreservesKernel.iso E
          (moduleRangeRestrictArrowFunctor.obj f).hom).hom) (add_zero 1) =
      (kernelSequence_shortExact
        (E.map (moduleRangeRestrictArrowFunctor.obj f).hom)).extClass := by
  rw [moduleKernelRangeExtensionClass_map]
  have h := ((moduleKernelRangeSequence_shortExact f).map_of_exact E).extClass_naturality
    (kernelSequence_shortExact (E.map (moduleRangeRestrictArrowFunctor.obj f).hom))
    (kernelSequenceExactIso E (moduleRangeRestrictArrowFunctor.obj f).hom).hom
  simpa only [kernelSequenceExactIso, isoMk_hom_τ₁, isoMk_hom_τ₃,
    Ext.mk₀_id, Ext.id_comp] using h

/-- **The native mapped cokernel comparison reads the canonical target cokernel extension.**
For the original range subtype \(b_f:\operatorname{im}f\to N\), its actual
comparison \(E\operatorname{coker}b_f\to\operatorname{coker}(Eb_f)\) acts on
the canonical target extension class to return the mapped original class.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion. The
actual \(E:\operatorname{ModuleCat}(R)\to D\) is additive and exact, with \(D\) abelian and
its native \(\operatorname{HasExt}\) context.

Source: derived here.
-/
theorem moduleRangeCokernelExtensionClass_canonical (f : Arrow (ModuleCat.{v} R)) :
    (Ext.mk₀ (PreservesCokernel.iso E
      (moduleRangeSubtypeArrowFunctor.obj f).hom).hom).comp
        (cokernelSequence_shortExact
          (E.map (moduleRangeSubtypeArrowFunctor.obj f).hom)).extClass (zero_add 1) =
      (moduleRangeCokernelExtensionClass f).mapExactFunctor E := by
  rw [moduleRangeCokernelExtensionClass_map]
  have h := ((moduleRangeCokernelSequence_shortExact f).map_of_exact E).extClass_naturality
    (cokernelSequence_shortExact (E.map (moduleRangeSubtypeArrowFunctor.obj f).hom))
    (cokernelSequenceExactIso E (moduleRangeSubtypeArrowFunctor.obj f).hom).hom
  simpa only [cokernelSequenceExactIso, isoMk_hom_τ₁, isoMk_hom_τ₃,
    Ext.mk₀_id, Ext.comp_id] using h.symm

variable {T : Type uT} [Category.{vT} T] [Abelian T] [HasExt.{wT} T]
  (G : D ⥤ T) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Two actual exact target steps retain the original kernel/range extension class.**
Native Ext exact-functor composition gives the same mapped original class
whether the exact coefficients \(E,G\) are applied together or successively.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion. The
actual \(E:\operatorname{ModuleCat}(R)\to D\) is additive and exact, with \(D\) abelian and
its native \(\operatorname{HasExt}\) context. The further \(G:D\to T\) is additive and exact,
with the stated abelian \(T\) and native Ext context.

Source: derived here.
-/
theorem moduleKernelRangeExtensionClass_iterated (f : Arrow (ModuleCat.{v} R)) :
    (moduleKernelRangeExtensionClass f).mapExactFunctor (E ⋙ G) =
      ((moduleKernelRangeExtensionClass f).mapExactFunctor E).mapExactFunctor G :=
  Ext.comp_mapExactFunctor (moduleKernelRangeExtensionClass f) E G

/-- **Two actual exact target steps retain the original range/cokernel extension class.**
Use the native exact-functor composition law on the actual original class
of its canonical short exact cokernel sequence, without changing its model.

Let \(R\) be any ring, with the native \(\operatorname{HasExt}\) context on its module
category. The input \(f:M\to N\) and every source square are original module arrows. The two
sequences are the native kernel of range restriction and cokernel of range inclusion. The
actual \(E:\operatorname{ModuleCat}(R)\to D\) is additive and exact, with \(D\) abelian and
its native \(\operatorname{HasExt}\) context. The further \(G:D\to T\) is additive and exact,
with the stated abelian \(T\) and native Ext context.

Source: derived here.
-/
theorem moduleRangeCokernelExtensionClass_iterated (f : Arrow (ModuleCat.{v} R)) :
    (moduleRangeCokernelExtensionClass f).mapExactFunctor (E ⋙ G) =
      ((moduleRangeCokernelExtensionClass f).mapExactFunctor E).mapExactFunctor G :=
  Ext.comp_mapExactFunctor (moduleRangeCokernelExtensionClass f) E G

end CategoryTheory.ShortComplex
