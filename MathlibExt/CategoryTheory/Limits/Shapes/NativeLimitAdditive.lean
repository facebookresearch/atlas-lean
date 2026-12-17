/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Additivity of the original native limit functor

For a preadditive category $C$ with the given $J$-limits, the original native
limit functor sends $f+g$ to the sum of its original maps. The original limit
projections detect equality and the native pointwise addition equation provides
the result. This supplies a shared explicit instance without another model.

Source: derived here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

variable {C J : Type*} [Category* C] [Preadditive C] [Category* J] [HasLimitsOfShape J C]

/-- **Native limit maps preserve the original morphism sum.** For the given
preadditive $C$ and native $J$-limits, put $L=\lim:(J\to C)\to C$. For original
natural transformations $f,g:X\to Y$, one has $L(f+g)=L(f)+L(g)$.

Source: derived here. -/
theorem nativeLimitFunctor_additive : (lim (J := J) (C := C)).Additive where
  map_add {X Y} {f g} := by
    change limMap (f + g) = limMap f + limMap g
    apply limit.hom_ext
    intro j
    simp only [limMap_π, NatTrans.app_add, Preadditive.add_comp, Preadditive.comp_add]

end CategoryTheory.Limits
