/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshNoiseAnchorTomography
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (r : Fin (n + 1) → ℝ) (distinct : Function.Injective r)
    (A : Finset (BoolCube n)) (j : Fin (n+1)) (c : Finset (Fin n) → ℝ) (S : Finset (Fin n))
    (deg : S.card=j.val) (nz : c S≠0)
    (invisible : ∀ x∈A, (∑ T : Finset (Fin n) with T.card=j.val,c T*cubeChi n T x)=0) :
    ¬ ∀ f g : BoolCube n → ℝ, (∀ x∈A,∀ k,boolNoiseOp (r k) f x=boolNoiseOp (r k) g x) → f=g := by
  intro unique
  exact nz ((walsh_noise_anchor_tomography r distinct A).2.mp unique j c invisible S
    (mem_filter.mpr ⟨mem_univ S,deg⟩))
