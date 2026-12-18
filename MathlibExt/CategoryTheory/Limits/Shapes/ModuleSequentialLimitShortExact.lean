/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialRoosSixTerm
public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosEventuallyEpimorphic

/-!
# Actual module inverse limits with an eventually epimorphic kernel tower

The original kernel-tower transition hypothesis kills its ORIGINAL Roos
cokernel. The native connecting map therefore vanishes. Exactness of the
native six-term sequence makes the actual right inverse-limit map epi, so
the ORIGINAL inverse-limit short complex is short exact. No exactness of
inverse limits or linear transition section is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R]
    (S : ShortComplex (ℕᵒᵖ ⥤ ModuleCat.{v} R)) (hS : S.ShortExact) (N : ℕ)
    (hA : ∀ n : ℕ, N ≤ n → Epi (S.X₁.map (homOfLE (Nat.le_succ n)).op))

local instance : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{v} R) := by
  letI : PreservesFiniteColimits (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) := by
    constructor
    intro J _ _
    exact (inferInstance : PreservesColimitsOfShape J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))
  exact HasExactLimitsOfShape.domain_of_functor
    (C := ModuleCat.{v} R) (D := AddCommGrpCat.{v}) (Discrete ℕ)
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

include hS N hA

/-- The actual original kernel tower kills the ORIGINAL connecting map. -/
theorem moduleSequentialConnecting_zero : sequentialRoosConnecting S hS = 0 :=
  (moduleRoos_limOne_isZero_eventually S.X₁ N hA).eq_of_tgt _ _

/-- The ACTUAL original right inverse-limit map is epi, by native connecting exactness. -/
theorem moduleSequentialLimit_g_epi : Epi (limMap S.g) :=
  ((sequentialLimitConnectingShortComplex S hS).exact_iff_epi
    (moduleSequentialConnecting_zero S hS N hA)).1
      (sequentialLimitConnectingShortComplex_exact S hS)

/-- The ORIGINAL chosen-limit row is short exact under the earned kernel-tower condition. -/
theorem moduleSequentialLimit_shortExact : (sequentialLimitRow S).ShortExact where
  mono_f := sequentialLimitMap_f_mono S hS
  exact := sequentialLimitRow_exact S hS
  epi_g := moduleSequentialLimit_g_epi S hS N hA

end CategoryTheory.Limits
