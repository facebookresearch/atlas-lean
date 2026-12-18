/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorDiagramCokernelElementCharts
public import MathlibExt.LinearAlgebra.Quotient.PiRelationCoefficientCokernel

/-!
# Native categorical cokernels retain the original dependent-Pi coefficient classes

The published original dependent-Pi cokernel chart is applied to the
actual native ModuleCat cokernel. Its original representative and component
range tests are retained, with independent index and ring universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vN

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits MathlibExt.PiRelationRange
open MathlibExt.FiniteRelationCoefficient MathlibExt.PiRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **The actual native Pi coefficient cokernel has the original component chart.**
Let \(R\) be a ring, \(I\) an index type, \(P_i,N_i\) actual \(R\)-modules, \(A_i:P_i\to_R N_i\),
and \(x_i\in\operatorname{relationEndPairs}(A_i)\).

For \(A_i:P_i\to N_i\), let \(x_i\) be actual relation endomorphism pairs.
The native cokernel of the coupled quotient operator identifies with
\(\prod_i\operatorname{coker}(\bar b_{x_i})\), using the published original
Pi chart. Its carrier level is \(\max(u_I,v_N)\), independent of the ring universe.

Source: derived here.
-/
def nativePiCoefficientCokernelChart (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) :
    cokernel (ModuleCat.ofHom.{max uI vN} (relationQuotientEnd (piRelationPair A x))) ≅
      ModuleCat.of R (∀ i, (N i ⧸ LinearMap.range (A i)) ⧸
        LinearMap.range (relationQuotientEnd (x i))) :=
  ModuleCat.cokernelIsoRangeQuotient _ ≪≫ (piRelationCoefficientCokernelChart A x).toModuleIso

/-- **The native Pi cokernel projection reads each original component class.**
Let \(R\) be a ring, \(I\) an index type, \(P_i,N_i\) actual \(R\)-modules, \(A_i:P_i\to_R N_i\),
and \(x_i\in\operatorname{relationEndPairs}(A_i)\).

For \(q\in(\prod_iN_i)/\operatorname{range}(\prod_iA_i)\), let \(\eta_A\)
be the original quotient chart. Then the native class chart satisfies
\(\chi(\pi(q))_i=[\eta_A(q)_i]\) in the actual component operator cokernel.

Source: derived here.
-/
theorem nativePiCoefficientCokernelChart_project (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i))
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) (i : I) :
    (nativePiCoefficientCokernelChart A x).hom
        (cokernel.π (ModuleCat.ofHom.{max uI vN}
          (relationQuotientEnd (piRelationPair A x))) q) i =
      Submodule.Quotient.mk (piRelationQuotientChart A q i) := by
  have hs := congrArg (fun f : ModuleCat.of R
      ((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⟶ ModuleCat.of R
      (((∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) ⧸
        LinearMap.range (relationQuotientEnd (piRelationPair A x))) => f q)
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom
      (ModuleCat.ofHom.{max uI vN} (relationQuotientEnd (piRelationPair A x))))
  change piRelationCoefficientCokernelChart A x
    ((ModuleCat.cokernelIsoRangeQuotient
      (ModuleCat.ofHom.{max uI vN} (relationQuotientEnd (piRelationPair A x)))).hom
        (cokernel.π (ModuleCat.ofHom.{max uI vN}
          (relationQuotientEnd (piRelationPair A x))) q)) i = _
  rw [hs]
  exact congrArg (fun f => f i) (piRelationCoefficientCokernelChart_mk A x q)

/-- **Zero of the actual native Pi class is exactly all original component range conditions.**
Let \(R\) be a ring, \(I\) an index type, \(P_i,N_i\) actual \(R\)-modules, \(A_i:P_i\to_R N_i\),
and \(x_i\in\operatorname{relationEndPairs}(A_i)\).

For \(A,x,q\) above, \(\pi(q)=0\) if and only if every
\(\eta_A(q)_i\) lies in \(\operatorname{range}(\bar b_{x_i})\).
The criterion uses actual component quotient classes; no tensor or flatness assumption occurs.

Source: derived here.
-/
theorem nativePiCoefficientCokernel_project_eq_zero_iff (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i))
    (q : (∀ i, N i) ⧸ LinearMap.range (LinearMap.piMap A)) :
    cokernel.π (ModuleCat.ofHom.{max uI vN}
      (relationQuotientEnd (piRelationPair A x))) q = 0 ↔
        ∀ i, piRelationQuotientChart A q i ∈ LinearMap.range (relationQuotientEnd (x i)) := by
  have hi : Function.Injective (nativePiCoefficientCokernelChart A x).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h i
    have hv := congrArg (fun z => (nativePiCoefficientCokernelChart A x).hom z i) h
    rw [nativePiCoefficientCokernelChart_project, map_zero] at hv
    exact Submodule.Quotient.mk_eq_zero.mp hv
  · intro h
    apply hi
    rw [map_zero]
    funext i
    rw [nativePiCoefficientCokernelChart_project]
    exact Submodule.Quotient.mk_eq_zero.mpr (h i)

end MathlibExt.OperatorDiagram
