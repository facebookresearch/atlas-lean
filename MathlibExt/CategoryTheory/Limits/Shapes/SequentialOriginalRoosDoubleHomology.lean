/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleComplex
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public meta import Mathlib.Tactic.NormNum

/-!
# Actual native homology of the original integer Roos double complex

Native term isomorphisms identify the degree-zero and degree-one short
complexes with the original zero/difference and difference/zero diagrams.
Mathlib's native kernel and cokernel homology data then identify actual
cochain homology with the original kernel and cokernel. The chosen-limit
Iso is the already public original sequential kernel Iso.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- **Actual degree-zero short-complex Iso for the original native Roos complex.**
Here $C$ is abelian with countable products and $A:\mathbb N^{\mathrm{op}}\to C$.
The native degree $(-1,0,1)$ diagram of $\mathcal R(A)$ is isomorphic to
$0\to P(A)\xrightarrow{D_A}P(A)$, with the native original term Isos.

Source: derived here.
-/
def originalRoosKernelDiagramIso (A : ℕᵒᵖ ⥤ C) :
    (originalRoosComplex A).sc' (-1) 0 1 ≅
      ShortComplex.mk (0 : (0 : C) ⟶ sequentialProduct A) (sequentialDifference A)
        (by simp) :=
  ShortComplex.isoMk
    ((originalRoosComplex_isZero A (-1) (by decide) (by decide)).isoZero)
    (originalRoosTermZero A) (originalRoosTermOne A)
    (by
      change _ ≫ (0 : (0 : C) ⟶ sequentialProduct A) =
        (originalRoosComplex A).d (-1) 0 ≫ (originalRoosTermZero A).hom
      simp only [originalRoosComplex_d_zero_source A (-1) 0 (by decide),
        comp_zero, zero_comp])
    (by
      change (originalRoosTermZero A).hom ≫ sequentialDifference A =
        (originalRoosComplex A).d 0 1 ≫ (originalRoosTermOne A).hom
      simp only [originalRoosComplex_d, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **Actual degree-one short-complex Iso for the original native Roos complex.**
Here $C$ is abelian with countable products and $A:\mathbb N^{\mathrm{op}}\to C$.
The native degree $(0,1,2)$ diagram of $\mathcal R(A)$ is isomorphic to
$P(A)\xrightarrow{D_A}P(A)\to0$, with the native original term Isos.

Source: derived here.
-/
def originalRoosCokernelDiagramIso (A : ℕᵒᵖ ⥤ C) :
    (originalRoosComplex A).sc' 0 1 2 ≅
      ShortComplex.mk (sequentialDifference A) (0 : sequentialProduct A ⟶ (0 : C))
        (by simp) :=
  ShortComplex.isoMk (originalRoosTermZero A) (originalRoosTermOne A)
    ((originalRoosComplex_isZero A 2 (by decide) (by decide)).isoZero)
    (by
      change (originalRoosTermZero A).hom ≫ sequentialDifference A =
        (originalRoosComplex A).d 0 1 ≫ (originalRoosTermOne A).hom
      simp only [originalRoosComplex_d, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by
      change (originalRoosTermOne A).hom ≫ (0 : sequentialProduct A ⟶ (0 : C)) =
        (originalRoosComplex A).d 1 2 ≫ _
      simp only [originalRoosComplex_d_zero_source A 1 2 (by decide),
        comp_zero, zero_comp])

/-- **Native degree-zero homology is the actual original difference kernel.**
Here $C$ is abelian with countable products and $A:\mathbb N^{\mathrm{op}}\to C$.
The actual native cochain object $H^0(\mathcal R(A))$ is isomorphic to $\ker(D_A)$.
The Iso comes from the actual short-complex Iso and native kernel homology data.

Source: derived here.
-/
def originalRoosHomologyZeroKernel (A : ℕᵒᵖ ⥤ C) :
    (originalRoosComplex A).homology 0 ≅ kernel (sequentialDifference A) :=
  (originalRoosComplex A).homologyIsoSc' (-1) 0 1
      ((ComplexShape.up ℤ).prev_eq'
        (ComplexShape.up_mk (-1 : ℤ) 0 (by norm_num)))
      ((ComplexShape.up ℤ).next_eq'
        (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num))) ≪≫
    ShortComplex.homologyMapIso (originalRoosKernelDiagramIso A) ≪≫
    (ShortComplex.HomologyData.ofHasKernel
      (ShortComplex.mk (0 : (0 : C) ⟶ sequentialProduct A) (sequentialDifference A)
        (by simp)) rfl).left.homologyIso

/-- **Native degree-one homology is the actual original difference cokernel.**
Here $C$ is abelian with countable products and $A:\mathbb N^{\mathrm{op}}\to C$.
The actual native cochain object $H^1(\mathcal R(A))$ is isomorphic to
$L^1(A)=\operatorname{coker}(D_A)$. Both objects retain their original native choices.

Source: derived here.
-/
def originalRoosHomologyOneCokernel (A : ℕᵒᵖ ⥤ C) :
    (originalRoosComplex A).homology 1 ≅ sequentialLimOne A :=
  (originalRoosComplex A).homologyIsoSc' 0 1 2
      ((ComplexShape.up ℤ).prev_eq'
        (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num)))
      ((ComplexShape.up ℤ).next_eq'
        (ComplexShape.up_mk (1 : ℤ) 2 (by norm_num))) ≪≫
    ShortComplex.homologyMapIso (originalRoosCokernelDiagramIso A) ≪≫
    (ShortComplex.HomologyData.ofHasCokernel
      (ShortComplex.mk (sequentialDifference A) (0 : sequentialProduct A ⟶ (0 : C))
        (by simp)) rfl).left.homologyIso

/-- **Native degree-zero cochain homology is the actual original chosen limit.**
Here $C$ is abelian with countable products, $A:\mathbb N^{\mathrm{op}}\to C$ and its
actual limit exists. The native Iso is
$H^0(\mathcal R(A))\cong\ker(D_A)\cong\lim A$, using the published original kernel Iso.

Source: derived here.
-/
def originalRoosHomologyZeroLimit (A : ℕᵒᵖ ⥤ C) [HasLimit A] :
    (originalRoosComplex A).homology 0 ≅ limit A :=
  originalRoosHomologyZeroKernel A ≪≫ (sequentialLimitKernelIso A).symm

/-- **Actual original degree-one class projection in the native cochain model.**
Here $C$ is abelian with countable products and $A:\mathbb N^{\mathrm{op}}\to C$.
Put $q_A^{\mathrm{cochain}}=\pi_A;(H^1(\mathcal R(A))\cong L^1(A))^{-1}$.
This is an actual morphism $P(A)\to H^1(\mathcal R(A))$.

Source: derived here.
-/
def originalRoosCochainClass (A : ℕᵒᵖ ⥤ C) :
    sequentialProduct A ⟶ (originalRoosComplex A).homology 1 :=
  sequentialLimOneπ A ≫ (originalRoosHomologyOneCokernel A).inv

/-- **The native cochain class retains the original cokernel projection.**
$C$ is abelian with countable products; every named inverse sequence is a functor
$\mathbb N^{\mathrm{op}}\to C$. The charts use the original kernels and cokernels.
Here $C,A,q_A^{\mathrm{cochain}}$ have the preceding data. Then
$q_A^{\mathrm{cochain}};(H^1(\mathcal R(A))\cong L^1(A))=\pi_A$.

Source: derived here.
-/
@[reassoc]
theorem originalRoosCochainClass_projection (A : ℕᵒᵖ ⥤ C) :
    originalRoosCochainClass A ≫ (originalRoosHomologyOneCokernel A).hom =
      sequentialLimOneπ A := by
  simp only [originalRoosCochainClass, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The original difference gives zero class in actual native cochain homology.**
$C$ is abelian with countable products; every named inverse sequence is a functor
$\mathbb N^{\mathrm{op}}\to C$. The charts use the original kernels and cokernels.
Here $C,A$ have the preceding data. Then $D_A;q_A^{\mathrm{cochain}}=0$,
with the original actual product, differential and native degree-one homology object.

Source: derived here.
-/
@[reassoc]
theorem originalRoosCochainClass_boundary (A : ℕᵒᵖ ⥤ C) :
    sequentialDifference A ≫ originalRoosCochainClass A = 0 := by
  simp only [originalRoosCochainClass, sequentialDifference_comp_limOneπ_assoc, zero_comp]

/-- **The actual original product surjects onto the native degree-one class object.**
$C$ is abelian with countable products; every named inverse sequence is a functor
$\mathbb N^{\mathrm{op}}\to C$. The charts use the original kernels and cokernels.
Here $C,A$ have the preceding data. The morphism
$q_A^{\mathrm{cochain}}:P(A)\to H^1(\mathcal R(A))$ is epic: it is the original
cokernel projection followed by an actual native Iso inverse.

Source: derived here.
-/
instance originalRoosCochainClass_epi (A : ℕᵒᵖ ⥤ C) : Epi (originalRoosCochainClass A) := by
  dsimp only [originalRoosCochainClass]
  infer_instance

end CategoryTheory.Limits
