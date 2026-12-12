/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.GNSCyclicVector.NonUnital

/-!
# Agreement with the unital GNS vector

For a unital complex C-star algebra and a norm-one positive functional, the Riesz state
vector equals the embedded unit in the same GNS completion. This is the explicit unit
image used by the unital cyclic-vector construction.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped ComplexOrder InnerProductSpace

namespace PositiveLinearMap

universe uA

variable {A : Type uA} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- In the unital case, the norm-one state vector is the embedded coefficient unit. -/
theorem gnsStateVector_eq_toPreGNS_one (f : A →ₚ[ℂ] ℂ)
    (hf : ‖((PositiveContinuousLinearMap.ofClass f : A →P[ℂ] ℂ) : A →L[ℂ] ℂ)‖ = 1) :
    f.gnsStateVector hf = (f.toPreGNS (1 : A) : f.GNS) := by
  refine (f.gnsStateVector_unique hf (f.toPreGNS (1 : A) : f.GNS) ?_).symm
  intro a
  rw [UniformSpace.Completion.inner_coe, f.preGNS_inner_def]
  simp only [f.ofPreGNS_toPreGNS, star_one, one_mul]

end PositiveLinearMap
