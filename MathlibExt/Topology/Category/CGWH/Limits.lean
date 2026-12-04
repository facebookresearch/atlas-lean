/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

public import MathlibExt.Topology.Category.CGWH.Reflection
public import Mathlib.CategoryTheory.Monad.Limits

/-!
# Limits in compactly generated weak Hausdorff spaces

Same-carrier-universe limits are available through an opt-in scope.  The
instance has low priority so the explicit native product providers remain the
canonical product route even when this scope is open.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CGWH.limits

/-- CGWH spaces have same-carrier-universe limits, opt-in through
`CGWH.limits`. -/
noncomputable scoped instance (priority := 100) instHasLimitsOfSize :
    HasLimitsOfSize.{v, v} CGWH.{u, v} := by
  let _ : HasLimitsOfSize.{v, v} CompactlyGenerated.{u, v} :=
    CategoryTheory.hasLimits_of_coreflective
      CompactlyGenerated.compactlyGeneratedToTop.{u, v}
  exact CategoryTheory.hasLimits_of_reflective
    CGWH.cgwhToCompactlyGenerated.{u, v}

end CGWH.limits
