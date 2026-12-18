/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosFunctorHomologyZeroReadout
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosFunctorHomologyOneCriterion
public import MathlibExt.Algebra.Homology.DoubleKernelCokernelQuasiIsoCriterion

/-!
# Actual kernel/cokernel criterion for the original Roos functor comparison

The actual native Roos functor comparison factors through a native
mapped-double Iso. The generic native two-term criterion identifies
quasi-isomorphism with invertibility of the actual raw mapped-difference
kernel and cokernel maps. No product or homology preservation is assumed,
and neither kernel nor cokernel comparison Iso is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual native Roos functor comparison has the raw kernel/cokernel quasi-isomorphism
criterion.**
Local data: $C$ is preadditive with zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive, with independent universes. For inverse $A$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
Write $c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ and $\kappa_{F,A},\chi_{F,A}$
for the actual native cochain and raw kernel/cokernel comparisons.
Target countable products are assumed only where the target original Roos complex is named.

Fix preadditive $C$ with zero object and countable products, abelian $D$ with countable products,
additive $F:C\to D$ and inverse $A$. The actual native map
$c_{F,A}:F_*\mathcal R_A\to\mathcal R_{AF}$ is a quasi-isomorphism iff both native raw maps
$\kappa_{F,A}:\operatorname{ker}(F(D_A))\to\operatorname{ker}(D_{AF})$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$ are Isos.
The actual two-term source chart and native zero support earn the full criterion,
without assuming preservation of products, kernels, cokernels or homology.

Source: derived here.
-/
theorem originalRoosFunctorComparison_quasiIso_iff_kernel_cokernel (A : ℕᵒᵖ ⥤ C) :
    QuasiIso (originalRoosFunctorComparison F A) ↔
      IsIso (mappedDifferenceKernelComparison F A) ∧
        IsIso (mappedDifferenceCokernelComparison F A) := by
  let e := doubleAdditiveFunctorIso F (sequentialDifference A)
  let ψ := originalRoosMappedDifferenceComparison F A
  change QuasiIso (e.hom ≫ ψ) ↔ _
  rw [quasiIso_iff_comp_left e.hom ψ, double_quasiIso_iff_kernel_cokernel,
    originalRoosMappedDifferenceComparison_read_kernel,
    originalRoosMappedDifferenceComparison_read_cokernel]

end CategoryTheory.Limits
