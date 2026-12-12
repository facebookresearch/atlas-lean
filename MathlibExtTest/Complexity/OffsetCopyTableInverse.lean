/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OffsetCopyTableInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (v : ZMod 3) (x y z : ZMod 3 → ℝ) (px : ∀ i,0<x i) (py : ∀ i,0<y i)
    (pz : ∀ i,0<z i) (norm : ∑ i,y i=1)
    (tab : (fun i j => x i*y j+if j=i+v then z i else 0)=
      (fun i j => (1/18:ℝ)+if j=i+1 then 1/6 else 0)) :
    v=1 ∧ (∀ i,x i=1/6) ∧ (∀ i,y i=1/3) ∧ ∀ i,z i=1/6 := by
  let a := fun _ : ZMod 3 => (1/6:ℝ); let b := fun _ : ZMod 3 => (1/3:ℝ)
  have c := (offset_copy_table_inverse (1:ZMod 3) 2 1 (by decide) (by decide) (by decide)
    (by decide) a b a (by intro i; norm_num [a]) (by intro i; norm_num [b])
    (by intro i; norm_num [a]) (by norm_num [b,ZMod.card])).2.2.2 v x y z px py pz norm
  obtain ⟨rfl,rfl,rfl,rfl⟩ := c.mp (by norm_num [a,b] at *; exact tab)
  exact ⟨rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
