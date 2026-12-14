/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ResidualVarianceStaircase
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example : ∃ s t : ℕ → ℝ, s≠t ∧ s 1<1/2 ∧ 1/2<t 1 ∧
    (tailGridMoments 4 s 1).2=1 ∧ (tailGridMoments 4 t 1).2=1 ∧
    (tailGridMoments 4 s 2).2=2 ∧ (tailGridMoments 4 t 2).2=2 := by
  have h := (residual_variance_staircase 2 4 (by norm_num) (by norm_num)).1
  obtain ⟨s,⟨fs,bs⟩,_⟩ := h (fun _ => false)
  obtain ⟨t,⟨ft,bt⟩,_⟩ := h (fun i => decide (i=1))
  have l : s 1<1/2 := (bs 1 (by decide)).2
  have u : 1/2<t 1 := (bt 1 (by decide)).1
  have a := (fs.1 1 (by decide)).2; have b := (ft.1 1 (by decide)).2
  norm_num at a b
  exact ⟨s,t,fun e => (l.trans u).ne (congrFun e 1),l,u,by simpa using (fs.1 0 (by decide)).2,
    by simpa using (ft.1 0 (by decide)).2,a,b⟩
