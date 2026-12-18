/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleKernelHomologyNaturality
public import MathlibExt.Algebra.Homology.DoubleCokernelHomologyNaturality
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Actual native two-term quasi-isomorphism kernel/cokernel criterion

For a cochain map between two native integer doubles, the actual kernel
and cokernel readers determine quasi-isomorphism. The constructed
degree-zero/one homology charts provide those two conditions; every other
degree has actual zero homology by the native two-term support. No
componentwise Iso or expected comparison chart is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **Actual native integer-double homology vanishes outside the two support degrees.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix abelian $C$ and original $f:X_0\to X_1$. Let $K$ be the native integer double in
degrees $0,1$ and $n\in\mathbb Z$ with $n\ne0,1$. The native term is zero,
so $K$ is exact at $n$ and $H^n(K)$ is actually zero.

Source: derived here.
-/
theorem isZero_double_homology (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    IsZero ((double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).homology n) :=
  (ExactAt.of_isZero
    (isZero_double_X f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) n h0 h1)).isZero_homology

/-- **Actual degree-zero double homology map is invertible iff its native kernel reader is.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g$ as above and an actual native cochain map $\phi$ between their doubles.
The actual kernel charts give $H^0(\phi)$ invertible iff
$K_\phi:\operatorname{ker}f\to\operatorname{ker}g$ is invertible.

Source: derived here.
-/
theorem doubleHomologyZero_isIso_iff (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    IsIso (homologyMap φ 0) ↔ IsIso (doubleReadKernel φ) := by
  let e := doubleHomologyZeroKernel f
  let e' := doubleHomologyZeroKernel g
  have h : homologyMap φ 0 ≫ e'.hom = e.hom ≫ doubleReadKernel φ :=
    doubleHomologyZeroKernel_naturality φ
  constructor
  · intro hφ
    letI : IsIso (homologyMap φ 0) := hφ
    letI : IsIso (e.hom ≫ doubleReadKernel φ) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_left e.hom (doubleReadKernel φ)
  · intro hK
    letI : IsIso (doubleReadKernel φ) := hK
    letI : IsIso (homologyMap φ 0 ≫ e'.hom) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right (homologyMap φ 0) e'.hom

/-- **Actual degree-one double homology map is invertible iff its native cokernel reader is.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g,\phi$ as above. The actual cokernel charts give $H^1(\phi)$ invertible iff
$L_\phi:\operatorname{coker}f\to\operatorname{coker}g$ is invertible.

Source: derived here.
-/
theorem doubleHomologyOne_isIso_iff (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    IsIso (homologyMap φ 1) ↔ IsIso (doubleReadCokernel φ) := by
  let e := doubleHomologyOneCokernel f
  let e' := doubleHomologyOneCokernel g
  have h : homologyMap φ 1 ≫ e'.hom = e.hom ≫ doubleReadCokernel φ :=
    doubleHomologyOneCokernel_naturality φ
  constructor
  · intro hφ
    letI : IsIso (homologyMap φ 1) := hφ
    letI : IsIso (e.hom ≫ doubleReadCokernel φ) := by rw [← h]; infer_instance
    exact IsIso.of_isIso_comp_left e.hom (doubleReadCokernel φ)
  · intro hL
    letI : IsIso (doubleReadCokernel φ) := hL
    letI : IsIso (homologyMap φ 1 ≫ e'.hom) := by rw [h]; infer_instance
    exact IsIso.of_isIso_comp_right (homologyMap φ 1) e'.hom

/-- **Actual native integer-double quasi-isomorphism kernel/cokernel criterion.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g,\phi$ as above. The actual native cochain map $\phi$ is a quasi-isomorphism iff
both original native readers $K_\phi$ and $L_\phi$ are Isos.
Only the two homology degrees matter; native support gives zero homology in every other degree.

Source: derived here.
-/
theorem double_quasiIso_iff_kernel_cokernel (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    QuasiIso φ ↔ IsIso (doubleReadKernel φ) ∧ IsIso (doubleReadCokernel φ) := by
  rw [quasiIso_iff]
  constructor
  · intro h
    exact ⟨(doubleHomologyZero_isIso_iff φ).mp
        ((quasiIsoAt_iff_isIso_homologyMap φ 0).mp (h 0)),
      (doubleHomologyOne_isIso_iff φ).mp
        ((quasiIsoAt_iff_isIso_homologyMap φ 1).mp (h 1))⟩
  · rintro ⟨hK, hL⟩ n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    by_cases h0 : n = 0
    · subst n
      exact (doubleHomologyZero_isIso_iff φ).mpr hK
    by_cases h1 : n = 1
    · subst n
      exact (doubleHomologyOne_isIso_iff φ).mpr hL
    exact (isZero_double_homology (f := f) n h0 h1).isIso
      (isZero_double_homology (f := g) n h0 h1) (homologyMap φ n)

end HomologicalComplex
