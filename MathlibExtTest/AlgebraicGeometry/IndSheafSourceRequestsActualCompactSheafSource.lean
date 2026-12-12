/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualCompactSheafSource
import Batteries.Tactic.Lint

/-!
# Tests for compact support and the abelian ind-sheaf source
-/

open CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open WantedExt.AlgebraicGeometry.IndSheafSourceRequests

-- The endpoint supplies the inherited structures without a source assumption on the space.
example (k : Type) [Field k] (X : TopCat.{0}) (A B : CompactSheaf k X) (f : A ⟶ B) :
    letI := actual_compact_sheaf_source k X
    IsIso (Abelian.coimageImageComparison f) := by
  let := actual_compact_sheaf_source k X
  exact CompactSheafSource.coimageImage f

-- A monic, epic map of native ind-objects is invertible, with no source hypothesis.
example (k : Type) [Field k] (X : TopCat.{0}) (A B : IndSheaf k X) (f : A ⟶ B)
    [Mono f] [Epi f] : IsIso f := by
  let := actual_compact_sheaf_source k X
  exact isIso_of_mono_of_epi f

#print axioms WantedExt.AlgebraicGeometry.IndSheafSourceRequests.actual_compact_sheaf_source

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.IndSheafSourceRequestsActualCompactSheafSource
