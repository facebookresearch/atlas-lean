/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleCokernelHomologyChart

/-!
# Actual original-arrow and cokernel readers of native integer-double maps

The two native term Isos recover actual source/target components from
an arbitrary cochain map between two integer doubles. Its native
differential commutation earns the original arrow square, which
induces a native cokernel map with an exact projection characteristic.
No expected homology or cokernel map is supplied as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **Actual source-object reader of a native integer-double cochain map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix abelian $C$, original morphisms $f:X_0\to X_1$, $g:Y_0\to Y_1$ and
an actual native cochain map $\phi:\operatorname{double}(f)\to\operatorname{double}(g)$.
The native degree-zero term Isos give $p_\phi:X_0\to Y_0$.

Source: derived here.
-/
def doubleReadZero (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) : X₀ ⟶ Y₀ :=
  (doubleXIso₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv ≫
    φ.f 0 ≫ (doubleXIso₀ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).hom

/-- **Actual target-object reader of a native integer-double cochain map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g,\phi$ as above. The native degree-one term Isos give
$q_\phi:X_1\to Y_1$, with the original source and target objects retained.

Source: derived here.
-/
def doubleReadOne (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) : X₁ ⟶ Y₁ :=
  (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv ≫
    φ.f 1 ≫ (doubleXIso₁ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom

/-- **Actual native differential commutation earns the original arrow square.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g,\phi$ as above and let $p_\phi,q_\phi$ be its two original-object readers.
Then $f;q_\phi=p_\phi;g$ follows from the native commutation at $(0,1)$
and actual term-Isos; no original-arrow square is assumed separately.

Source: derived here.
-/
theorem doubleRead_difference (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    f ≫ doubleReadOne φ = doubleReadZero φ ≫ g := by
  have h := congrArg
    (fun q =>
      (doubleXIso₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv ≫ q ≫
        (doubleXIso₁ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom)
    (φ.comm 0 1)
  simpa only [double_d f _ (by decide), double_d g _ (by decide),
    doubleReadZero, doubleReadOne, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id] using h.symm

/-- **Actual native cokernel reader of an arbitrary integer-double cochain map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g,\phi$ as above. The original square earned from $\phi$ induces
$L_\phi:\operatorname{coker}(f)\to\operatorname{coker}(g)$ through the native cokernel map,
with the actual reader components $p_\phi,q_\phi$.

Source: derived here.
-/
def doubleReadCokernel (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) : cokernel f ⟶ cokernel g :=
  cokernel.map f g (doubleReadZero φ) (doubleReadOne φ) (doubleRead_difference φ)

/-- **Actual native double-cokernel reader retains its quotient characteristic.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,g,\phi,p_\phi,q_\phi,L_\phi$ as above. Then
$\pi_f;L_\phi=q_\phi;\pi_g$ is the actual native projection equation.

Source: derived here.
-/
@[reassoc]
theorem doubleReadCokernel_projection (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    cokernel.π f ≫ doubleReadCokernel φ = doubleReadOne φ ≫ cokernel.π g := by
  simp only [doubleReadCokernel, cokernel.map, cokernel.π_desc]

end HomologicalComplex
