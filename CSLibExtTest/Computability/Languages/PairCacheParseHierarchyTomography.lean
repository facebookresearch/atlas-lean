/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PairCacheParseHierarchyTomography
public meta import CSLibExt.Computability.Languages.PairCacheParseHierarchyTomography

import Mathlib.Tactic
open CacheClade
private def R (i j : Nat) : Prop := i=0 ∨ i=j
example : overlap R (fun i => if i=0 then 2 else 5) (fun _ => 1/3) 0 2=2/3 := by
  norm_num [overlap,R]
-- On the two-leaf star, resolving both off-diagonal losses recovers the root cost.
example (d p q : ℚ) (norm : p+q=1) :
    overlap R (fun _ => d) (fun i => if i=1 then p else q) 0 1+
      overlap R (fun _ => d) (fun i => if i=1 then p else q) 0 2=d := by
  simp [overlap,R,←mul_add,norm]
