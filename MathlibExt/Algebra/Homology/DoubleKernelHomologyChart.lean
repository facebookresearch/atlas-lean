/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Actual native kernel homology chart of a two-term integer complex

For an original morphism in an abelian category, the native integer
double has its degree-zero homology identified with the actual kernel.
The chart retains the native term Isos and original differential, using
the short-complex kernel homology data rather than an expected chart.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ : C} (f : X₀ ⟶ X₁)

/-- **Actual kernel short-complex diagram of a native integer double.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix abelian $C$ with independent universes and original $f:X_0\to X_1$.
For the actual native integer double $K$, its term Isos give
$K.sc'(-1,0,1)\cong[0\to X_0\xrightarrow f X_1]$.

Source: derived here.
-/
def doubleKernelDiagramIso :
    (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).sc' (-1) 0 1 ≅
      ShortComplex.mk (0 : (0 : C) ⟶ X₀) f (by simp) :=
  ShortComplex.isoMk
    ((isZero_double_X f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
      (-1 : ℤ) (by decide) (by decide)).isoZero)
    (doubleXIso₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
    (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide))
    (by
      simp only [double_d_eq_zero₀ f
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (-1) 0 (by decide),
        comp_zero, zero_comp])
    (by
      rw [double_d f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **Actual degree-zero kernel homology chart of an arbitrary native double.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,K$ as above. The actual native short-complex reader and kernel homology data give
$H^0(K)\cong\operatorname{ker}(f)$, retaining the original differential and chosen kernel.
The chart assumes neither an expected Iso nor exactness of any product functor.

Source: derived here.
-/
def doubleHomologyZeroKernel :
    (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).homology 0 ≅ kernel f :=
  (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).homologyIsoSc' (-1) 0 1
      ((ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (-1 : ℤ) 0 (by norm_num)))
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num))) ≪≫
    ShortComplex.homologyMapIso (doubleKernelDiagramIso f) ≪≫
      (ShortComplex.HomologyData.ofHasKernel
        (ShortComplex.mk (0 : (0 : C) ⟶ X₀) f (by simp)) rfl).left.homologyIso

end HomologicalComplex
