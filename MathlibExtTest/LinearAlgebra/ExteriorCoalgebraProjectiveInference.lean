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

import MathlibExt.LinearAlgebra.ExteriorAlgebra.Coalgebra
import MathlibExt.LinearAlgebra.ExteriorPower.Projective

/-! Class-level exterior coproduct/counit and arbitrary-degree projective inference consumers. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped TensorProduct
namespace ExteriorCoalgebraProjectiveInference
universe u v
variable (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M]

example : Coalgebra R (ExteriorAlgebra R M) := inferInstance

example (x : M) : Coalgebra.comul (R := R) (ExteriorAlgebra.ι R x) =
    (1 : ExteriorAlgebra R M) ⊗ₜ[R] ExteriorAlgebra.ι R x +
      ExteriorAlgebra.ι R x ⊗ₜ[R] (1 : ExteriorAlgebra R M) := by
  exact ExteriorAlgebra.coproduct_ι R M x

example (x : M) : Coalgebra.counit (R := R) (ExteriorAlgebra.ι R x) = 0 := by
  exact ExteriorAlgebra.algebraMapInv_ι R M x

example [Module.Projective R M] (n : ℕ) : Module.Projective R (⋀[R]^n M) :=
  inferInstance

end ExteriorCoalgebraProjectiveInference
