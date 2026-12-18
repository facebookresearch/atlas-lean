/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Symmetric and alternating parts of a bilinear form

The symmetric forms are the fixed points of transposition. The alternating forms are the kernel
of restriction to the diagonal. When two is invertible, these submodules are complementary.
-/

@[expose] public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

/-- **Direct sum of symmetric and alternating forms.** Let $M$ be a module over a commutative
ring $R$ in which $2$ is invertible. In the module of $R$-valued bilinear forms on $M$, the
forms fixed by transposition and the forms vanishing on the diagonal are complementary.
Equivalently, each form is uniquely a sum $S+A$ with $S(x,y)=S(y,x)$ and $A(x,x)=0$ for
all $x,y\in M$.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, 9.17, p. 340
(https://linear.axler.net/LADR4e.pdf), for nonzero finite-dimensional real or complex spaces
(p. 332). The extension to arbitrary modules over commutative rings with $2$ invertible is
derived here. -/
theorem isCompl_symmetric_alternating (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [Invertible (2 : R)] :
    IsCompl ((flipHom : BilinForm R M ≃ₗ[R] BilinForm R M).toLinearMap.eqLocus LinearMap.id)
      (LinearMap.ker (BilinMap.toQuadraticMapLinearMap R R M (N := R))) := by
  constructor
  · refine Submodule.disjoint_def.mpr fun B hS hA ↦ ?_
    have hs : B.IsSymm := isSymm_iff_flip.mpr hS
    have hz : B.toQuadraticMap = 0 := hA
    rw [← QuadraticMap.associated_left_inverse R hs.eq, hz, map_zero]
  · rw [codisjoint_iff_le_sup]
    intro B _
    let S := QuadraticMap.associatedHom R B.toQuadraticMap
    have hs : LinearMap.BilinForm.IsSymm S := ⟨QuadraticMap.associated_isSymm R B.toQuadraticMap⟩
    refine Submodule.mem_sup.mpr ⟨S, isSymm_iff_flip.mp hs, B - S, ?_, by abel⟩
    change (B - S).toQuadraticMap = 0
    rw [BilinMap.toQuadraticMap_sub, QuadraticMap.toQuadraticMap_associated, sub_self]

end LinearMap.BilinForm
