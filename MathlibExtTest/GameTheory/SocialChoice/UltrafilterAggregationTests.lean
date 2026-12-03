/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.UltrafilterAggregation

/-! Regressions for principal and nonprincipal aggregation on three alternatives. -/

namespace MathlibExtTest.GameTheory.SocialChoice.UltrafilterAggregation

open MathlibExt.GameTheory.SocialChoice.ArrowWanted
open MathlibExt.GameTheory.SocialChoice.UltrafilterAggregation
open Filter

example (p : Profile (Fin 3) ℕ) : aggregate (pure 7) p = p 7 := aggregate_pure 7 p

example : IsDictator (aggregate (A := Fin 3) (pure (7 : ℕ))) 7 :=
  (isDictator_aggregate_iff _ 7).mpr rfl

example : ¬ IsDictatorial (aggregate (A := Fin 3) (hyperfilter ℕ)) := by
  rw [isDictatorial_aggregate_iff]
  rintro ⟨v, hv⟩
  exact (Set.finite_singleton v).notMem_hyperfilter (hv ▸ Ultrafilter.mem_pure.mpr rfl)

example : ∃ f : SocialWelfareFunction (Fin 3) ℕ,
    IsPareto f ∧ IsIIA f ∧ ¬ IsDictatorial f := exists_nondictatorial

end MathlibExtTest.GameTheory.SocialChoice.UltrafilterAggregation
