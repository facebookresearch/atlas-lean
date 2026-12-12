/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TruncatedSwitchCountInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b : ℝ) (pa : a ∈ Set.Ioo (0 : ℝ) 1) (pb : b ∈ Set.Ioo (0 : ℝ) 1) :
    let r := fun (a b : ℝ) (s : Bool) => if s then b else a
    let k := fun a b i j => if i=j then 1-r a b i else r a b i
    let pi := fun (a b : ℝ) (i : Bool) => r a b (!i)/(a+b)
    let d := fun (i j : Bool) => if i=j then 0 else (1:ℕ)
    let T := fun a b n => ∑ i,∑ j,∑ l,if d i j+d j l=n then pi a b i*k a b i j*k a b j l else 0
    let U := fun a b n => ∑ i,∑ j,∑ l,∑ h,if d i j+d j l+d l h=n then
      pi a b i*k a b i j*k a b j l*k a b l h else 0
    (T a b 1/T a b 2,U a b 2/U a b 3)=(10/3,23/4) → (a=1/4 ∧ b=1/2) ∨ (a=1/2 ∧ b=1/4) := by
  intro r k pi d T U z
  apply (truncated_switch_count_inverse a b (1/4) (1/2) pa pb (by norm_num) (by norm_num)).mp
  change (T a b 1/T a b 2,U a b 2/U a b 3)=_
  rw [z]; norm_num [Fintype.sum_bool]
