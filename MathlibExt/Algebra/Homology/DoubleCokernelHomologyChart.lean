/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Actual native two-term integer-complex homology chart

For a morphism in an abelian category, the actual native integer double
has its first homology identified with the native cokernel of that
original morphism. The chart is built from its native term Isos,
the short-complex homology reader and the native cokernel homology data.
It assumes no expected chart and applies to arbitrary two-term maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ : C} (f : X₀ ⟶ X₁)

/-- **Actual cokernel short-complex diagram of an arbitrary native integer double.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix abelian $C$ with independent object/morphism universes and $f:X_0\to X_1$.
Let $K=\operatorname{double}(f)$ in integer degrees $0,1$.
The actual term Isos give $K.sc'(0,1,2)\cong[X_0\xrightarrow f X_1\to0]$,
with the same original morphism and native zero object.

Source: derived here.
-/
def doubleCokernelDiagramIso :
    (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).sc' 0 1 2 ≅
      ShortComplex.mk f (0 : X₁ ⟶ (0 : C)) (by simp) :=
  ShortComplex.isoMk
    (doubleXIso₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
    (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide))
    ((isZero_double_X f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
      (2 : ℤ) (by decide) (by decide)).isoZero)
    (by
      rw [double_d f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by
      simp only [double_d_eq_zero₀ f
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) 1 2 (by decide),
        comp_zero, zero_comp])

/-- **Actual degree-one cokernel homology chart of an arbitrary native double.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix abelian $C$ and $f:X_0\to X_1$ as above. For the actual native integer double $K$,
the canonical native short-complex reader and cokernel homology data give
$H^1(K)\cong\operatorname{coker}(f)$.
The original differential, native zero object and chosen homology/cokernel objects are retained.

Source: derived here.
-/
def doubleHomologyOneCokernel :
    (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).homology 1 ≅ cokernel f :=
  (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).homologyIsoSc' 0 1 2
      ((ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num)))
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (1 : ℤ) 2 (by norm_num))) ≪≫
    ShortComplex.homologyMapIso (doubleCokernelDiagramIso f) ≪≫
      (ShortComplex.HomologyData.ofHasCokernel
        (ShortComplex.mk f (0 : X₁ ⟶ (0 : C)) (by simp)) rfl).left.homologyIso

end HomologicalComplex
