/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.EdgeMembershipSearchMatchingSavings
public meta import CSLibExt.Complexity.BooleanFunctions.EdgeMembershipSearchMatchingSavings

import Mathlib.Data.Fintype.Fin
open Finset PairSearch
-- Two overlapping edges separate the three names although no singleton is available.
private def E : Finset (Finset (Fin 3)) := {{0,1},{1,2}}
example : solves E univ 2 := by
  apply (depth E (by decide) _ (by decide) 2).2
  exact Or.inr ⟨by decide,0,.nil,by decide⟩
private def path : Finset (Finset (Fin 4)) := {{0,1},{1,2},{2,3}}
-- Four names need just two pair questions on the path; the second edge need not be disjoint.
example : solves path univ 2 ∧ ¬solves path univ 1 := by
  have cap := depth path (by decide) univ (by decide)
  constructor
  · apply (cap 2).2; right; refine ⟨by decide,1,.take (e:={0,1}) (by decide) (by decide) .nil,?_⟩
    decide
  · intro h; rcases (cap 1).1 h with few|⟨bound,_⟩
    · exact (by decide : ¬(univ : Finset (Fin 4)).card≤1) few
    · exact (by decide : ¬(univ : Finset (Fin 4)).card≤2*1) bound
