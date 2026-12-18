/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleCokernelHomologyChart
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleFunctorComparison

/-!
# Actual first-homology chart of the mapped original Roos complex

The existing native additive-functor/double Iso identifies the mapped
original complex with the native double of the image original difference.
Its actual first homology therefore has the native cokernel of that
mapped morphism as a chart. This is homology of the mapped complex; no
image-of-homology comparison or preservation assumption is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual first-homology cokernel chart of the mapped original Roos complex.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix preadditive $C$ with a zero object and countable products, abelian $D$ with independent
universes and additive $F:C\to D$. For inverse $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The actual native double/functor Iso and native double chart give
$H^1(F_*\mathcal R_A)\cong\operatorname{coker}(F(D_A))$.
No preservation of products, cokernels or homology is assumed.

Source: derived here.
-/
def mappedRoosHomologyOneCokernel (A : ℕᵒᵖ ⥤ C) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A)).homology 1 ≅
      cokernel (F.map (sequentialDifference A)) :=
  HomologicalComplex.homologyMapIso
      (HomologicalComplex.doubleAdditiveFunctorIso F (sequentialDifference A)) 1 ≪≫
    HomologicalComplex.doubleHomologyOneCokernel (F.map (sequentialDifference A))

/-- **Actual mapped original Roos native cokernel class projection.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A,P_A,D_A,\mathcal R_A$ as above and let
$\zeta_{F,A}:H^1(F_*\mathcal R_A)\cong\operatorname{coker}(F(D_A))$ be the actual chart.
The native quotient gives
$q_{F,A}:F(P_A)\to H^1(F_*\mathcal R_A)$ by $\pi_{F(D_A)};\zeta_{F,A}^{-1}$.

Source: derived here.
-/
def mappedRoosCochainClass (A : ℕᵒᵖ ⥤ C) :
    F.obj (sequentialProduct A) ⟶
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A)).homology 1 :=
  cokernel.π (F.map (sequentialDifference A)) ≫ (mappedRoosHomologyOneCokernel F A).inv

/-- **The actual mapped native class retains the mapped original quotient.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A$ and the native chart $\zeta_{F,A}$ as above.
Then $q_{F,A};\zeta_{F,A}=\pi_{F(D_A)}$ as actual native morphisms.

Source: derived here.
-/
@[reassoc]
theorem mappedRoosCochainClass_projection (A : ℕᵒᵖ ⥤ C) :
    mappedRoosCochainClass F A ≫ (mappedRoosHomologyOneCokernel F A).hom =
      cokernel.π (F.map (sequentialDifference A)) := by
  simp only [mappedRoosCochainClass, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The actual mapped original difference is a boundary in native first homology.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A,P_A,D_A$ and $q_{F,A}$ as above.
Then $F(D_A);q_{F,A}=0$, using the actual native cokernel projection and chart.

Source: derived here.
-/
@[reassoc]
theorem mappedRoosCochainClass_boundary (A : ℕᵒᵖ ⥤ C) :
    F.map (sequentialDifference A) ≫ mappedRoosCochainClass F A = 0 := by
  simp only [mappedRoosCochainClass, ← Category.assoc, cokernel.condition, zero_comp]

/-- **The actual mapped native first-homology class projection is epic.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A$ and the native class projection $q_{F,A}$ as above.
The actual morphism is epic because it is a native cokernel projection followed
by the actual chart inverse, without assuming $F$ preserves epimorphisms.

Source: derived here.
-/
instance mappedRoosCochainClass_epi (A : ℕᵒᵖ ⥤ C) : Epi (mappedRoosCochainClass F A) := by
  dsimp only [mappedRoosCochainClass]
  infer_instance

end CategoryTheory.Limits
