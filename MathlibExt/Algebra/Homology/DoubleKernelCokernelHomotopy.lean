/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleKernelHomologyNaturality
public import MathlibExt.Algebra.Homology.DoubleCokernelHomologyNaturality
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Actual native double homotopies retain original kernel and cokernel readers

An actual native homotopy between two integer-double cochain maps
identifies their maps on the actual original kernel and cokernel.
The proof uses the constructed native homology charts and native
homotopy invariance, retaining the original differentials and objects.
It assumes neither equality of the cochain components nor a desired
kernel/cokernel square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}
  {φ ψ : double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
    double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)}

/-- **An actual native double homotopy identifies the original kernel readers.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix abelian $C$, original $f:X_0\to X_1$, $g:Y_0\to Y_1$, actual native cochain maps
$\phi,\psi$ between their integer doubles, and an actual native homotopy $h:\phi\simeq\psi$.
Then $K_\phi=K_\psi:\operatorname{ker}f\to\operatorname{ker}g$.
The constructed degree-zero charts and native homotopy invariance earn this equality.

Source: derived here.
-/
theorem doubleReadKernel_eq_of_homotopy (h : Homotopy φ ψ) :
    doubleReadKernel φ = doubleReadKernel ψ := by
  apply (cancel_epi (doubleHomologyZeroKernel f).hom).1
  rw [← doubleHomologyZeroKernel_naturality, ← doubleHomologyZeroKernel_naturality,
    h.homologyMap_eq 0]

/-- **An actual native double homotopy identifies the original cokernel readers.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,\phi,\psi,h$ as above. Then
$L_\phi=L_\psi:\operatorname{coker}f\to\operatorname{coker}g$,
using the constructed degree-one charts and actual native homotopy invariance.

Source: derived here.
-/
theorem doubleReadCokernel_eq_of_homotopy (h : Homotopy φ ψ) :
    doubleReadCokernel φ = doubleReadCokernel ψ := by
  apply (cancel_epi (doubleHomologyOneCokernel f).hom).1
  rw [← doubleHomologyOneCokernel_naturality, ← doubleHomologyOneCokernel_naturality,
    h.homologyMap_eq 1]

/-- **Actual kernel and cokernel reader equalities identify both native supported homology maps.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,\phi,\psi$ as above and equalities $K_\phi=K_\psi$, $L_\phi=L_\psi$
of the actual original native readers. Then
$H^0(\phi)=H^0(\psi)$ and $H^1(\phi)=H^1(\psi)$ on the native chosen objects.
This is a homology equality criterion, not construction of an unprovided homotopy.

Source: derived here.
-/
theorem doubleHomologyMaps_eq_of_kernel_cokernel
    (hK : doubleReadKernel φ = doubleReadKernel ψ)
    (hL : doubleReadCokernel φ = doubleReadCokernel ψ) :
    homologyMap φ 0 = homologyMap ψ 0 ∧ homologyMap φ 1 = homologyMap ψ 1 := by
  constructor
  · apply (cancel_mono (doubleHomologyZeroKernel g).hom).1
    rw [doubleHomologyZeroKernel_naturality, doubleHomologyZeroKernel_naturality, hK]
  · apply (cancel_mono (doubleHomologyOneCokernel g).hom).1
    rw [doubleHomologyOneCokernel_naturality, doubleHomologyOneCokernel_naturality, hL]

end HomologicalComplex
