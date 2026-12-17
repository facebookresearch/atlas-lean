/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.H10Space

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace Distributions
open MathlibExt.Analysis.PDE.SobolevH10
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn MemH10On)

namespace MathlibExtTest.Analysis.PDE.H10Space

variable {n : ℕ} {U : Set (E n)}

/-- `H¹₀(U)` is a complete space, by inference from the instance. -/
example (hU : IsOpen U) : CompleteSpace (H10 hU) := inferInstance

/-- The graph of a test function is a point of `H¹₀(U)`, whose two components are the function
and its classical gradient. -/
example (hU : IsOpen U) (φ : Tests hU) :
    ∃ u : H10 hU, ⇑(H10.value hU u) =ᵐ[volume.restrict U] φ ∧
      ∀ i, ⇑(H10.grad hU u i) =ᵐ[volume.restrict U] partialDeriv i φ := by
  refine ⟨⟨testGraph hU φ, H10.testGraph_mem hU φ⟩, testL2_ae hU φ, fun i => ?_⟩
  exact (testL2_ae hU (testPartial hU i φ)).trans
    (Filter.EventuallyEq.of_eq (testPartial_apply hU φ i))

/-- The gradient of a point of `H¹₀(U)` is a weak gradient of its function. -/
example (hU : IsOpen U) (u : H10 hU) (i : Fin n) :
    IsWeakPartialDerivOn U i (H10.value hU u) (H10.grad hU u i) :=
  H10.isWeakPartialDerivOn_grad hU u i

/-- The round trip: the function of a point satisfies `MemH10On`, and every such function comes
from a point, up to equality almost everywhere on `U`. -/
example (hU : IsOpen U) (u : H10 hU) :
    ∃ v : H10 hU, ⇑(H10.value hU v) =ᵐ[volume.restrict U] ⇑(H10.value hU u) := by
  obtain ⟨v, hv, -⟩ := H10.exists_of_memH10On hU (H10.memH10On_value hU u)
  exact ⟨v, hv⟩

/-- Weak derivatives are unique almost everywhere, so the gradient a point carries agrees with
any other `L²(U)` weak derivative of its function. -/
example (hU : IsOpen U) (u : H10 hU) (i : Fin n) (g : E n → ℝ)
    (hg : MemLp g 2 (volume.restrict U))
    (hw : IsWeakPartialDerivOn U i (H10.value hU u) g) :
    ⇑(H10.grad hU u i) =ᵐ[volume.restrict U] g :=
  weakPartialDeriv_ae_eq hU (Lp.memLp _) hg (H10.isWeakPartialDerivOn_grad hU u i) hw

/-- A weak derivative of a function is a weak derivative of anything equal to it almost
everywhere on `U`. -/
example {u u' g : E n → ℝ} {i : Fin n}
    (h : u =ᵐ[volume.restrict U] u') (hw : IsWeakPartialDerivOn U i u g) :
    IsWeakPartialDerivOn U i u' g :=
  isWeakPartialDerivOn_congr h hw

/-- The zero point of `H¹₀(U)` has the zero function and the zero gradient. -/
example (hU : IsOpen U) :
    ⇑(H10.value hU 0) =ᵐ[volume.restrict U] 0 ∧
      ∀ i, ⇑(H10.grad hU (0 : H10 hU) i) =ᵐ[volume.restrict U] 0 := by
  refine ⟨?_, fun i => ?_⟩
  · rw [map_zero]
    simpa using Lp.coeFn_zero ℝ 2 (volume.restrict U)
  · rw [map_zero]
    simpa using Lp.coeFn_zero ℝ 2 (volume.restrict U)

end MathlibExtTest.Analysis.PDE.H10Space
