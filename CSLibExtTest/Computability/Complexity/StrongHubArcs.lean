/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.StrongHubArcs
public meta import CSLibExt.Computability.Complexity.StrongHubArcs

open StrongHub Relation
private def edge (a b : Fin 4) := a.val+1 = b.val
example : ∀ u v, ReflTransGen (augment edge 0 2) u v :=
  (reduction _ _ _).2 ((ReflTransGen.single (show edge 0 1 from rfl)).tail (show edge 1 2 from rfl))
example : ¬ReflTransGen (augment edge 3 0) 3 0 :=
  (cut edge 3 0 (· = 3) rfl (by decide) (by intro u v hu h; subst u; change 4 = v.val at h; omega)).2
