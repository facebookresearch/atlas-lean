/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.PrefixMembership

/-! # Tests for the prefix membership problem -/

open Cslib.Decidability.GroupSubsetMembership Cslib.Decidability.PrefixMembership

-- The identity lies in the prefix monoid (the empty prefix).
example {n k : ℕ} (relators : Fin k → Word n) :
    (1 : PresentedGroup (relatorElements relators)) ∈ prefixMonoid relators :=
  (prefixMonoid relators).one_mem

-- The image of a relator's first letter lies in the prefix monoid.
example {n k : ℕ} (relators : Fin k → Word n) (i : Fin k) (x : Fin n × Bool) (rest : Word n)
    (h : relators i = x :: rest) :
    PresentedGroup.mk (relatorElements relators) (FreeGroup.mk [x]) ∈ prefixMonoid relators :=
  Submonoid.subset_closure ⟨i, [x], by rw [h]; exact List.prefix_append [x] rest, rfl⟩

-- The problem is fixed-subset membership in the prefix monoid.
example {n k : ℕ} (relators : Fin k → Word n) (w : Word n) :
    prefixMembershipProblem n k relators w ↔
      subsetMembership (PresentedGroup.mk (relatorElements relators))
        (prefixMonoid relators : Set (PresentedGroup (relatorElements relators))) w :=
  Iff.rfl
