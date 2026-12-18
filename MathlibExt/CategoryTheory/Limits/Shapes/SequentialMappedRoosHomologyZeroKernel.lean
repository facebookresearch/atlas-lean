/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleKernelHomologyChart
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleFunctorComparison

/-!
# Actual native degree-zero kernel chart of the mapped original Roos complex

The actual additive-functor/double Iso gives a native degree-zero chart
for the mapped original Roos complex. Its object is the kernel of the
mapped original difference, without assuming preservation of kernels,
products or homology. The native kernel inclusion gives an actual map
from this homology object into the image original product.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual degree-zero kernel chart of the mapped original Roos complex.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix preadditive $C$ with zero object and countable products, abelian $D$ with independent universes,
additive $F:C\to D$ and inverse $A$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$,
and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$. The native double/functor Iso gives
$H^0(F_*\mathcal R_A)\cong\operatorname{ker}(F(D_A))$.
This is actual mapped-complex homology, not $F(H^0(\mathcal R_A))$.

Source: derived here.
-/
def mappedRoosHomologyZeroKernel (A : ℕᵒᵖ ⥤ C) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A)).homology 0 ≅
      kernel (F.map (sequentialDifference A)) :=
  homologyMapIso (doubleAdditiveFunctorIso F (sequentialDifference A)) 0 ≪≫
    doubleHomologyZeroKernel (F.map (sequentialDifference A))

/-- **Actual mapped native degree-zero cycle inclusion into the image original product.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix $C,D,F,A,P_A,D_A,\mathcal R_A$ as above and the actual chart
$\zeta^0_{F,A}:H^0(F_*\mathcal R_A)\cong\operatorname{ker}(F(D_A))$.
The native map $j_{F,A}:H^0(F_*\mathcal R_A)\to F(P_A)$ is
$\zeta^0_{F,A};\iota_{F(D_A)}$, retaining the actual original kernel inclusion.

Source: derived here.
-/
def mappedRoosHomologyZeroToProduct (A : ℕᵒᵖ ⥤ C) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A)).homology 0 ⟶
      F.obj (sequentialProduct A) :=
  (mappedRoosHomologyZeroKernel F A).hom ≫ kernel.ι (F.map (sequentialDifference A))

/-- **The actual mapped native degree-zero cycle inclusion is monic.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix $C,D,F,A,\zeta^0_{F,A},j_{F,A}$ as above. The actual map $j_{F,A}$ is monic,
because it is the actual chart Iso followed by the native kernel inclusion.
No preservation of arbitrary monomorphisms by $F$ is assumed.

Source: derived here.
-/
instance mappedRoosHomologyZeroToProduct_mono (A : ℕᵒᵖ ⥤ C) :
    Mono (mappedRoosHomologyZeroToProduct F A) := by
  dsimp only [mappedRoosHomologyZeroToProduct]
  infer_instance

/-- **The actual mapped original difference vanishes after the native degree-zero inclusion.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix $C,D,F,A,j_{F,A},D_A$ as above. Then $j_{F,A};F(D_A)=0$
by the actual native kernel relation.

Source: derived here.
-/
@[reassoc]
theorem mappedRoosHomologyZeroToProduct_difference (A : ℕᵒᵖ ⥤ C) :
    mappedRoosHomologyZeroToProduct F A ≫ F.map (sequentialDifference A) = 0 := by
  simp only [mappedRoosHomologyZeroToProduct, Category.assoc, kernel.condition, comp_zero]

end CategoryTheory.Limits
