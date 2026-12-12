/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NonuniformPrefixSampling
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p : Bool → ℝ) (pos : ∀ i,0<p i) (one : (∑ i,p i)=1) (third : p true=1/3) :
    ∃ f : (n : ℕ) → (Fin n → Bool) → Option Bool,
      (∀ n x i,f n (Fin.tail x)=some i → f (n+1) x=some i) ∧
      (univ.filter (fun x => f 3 x=some true)).card=2 ∧
      (univ.filter (fun x => f 3 x=some false)).card=5 := by
  obtain ⟨f,stay,hit,_,_,_⟩ := nonuniform_prefix_sampling p pos one
  have other : p false=2/3 := by rw [Fintype.sum_bool,third] at one; linarith only [one]
  have a := hit 3 true; have b := hit 3 false
  have u : ⌊(8/3:ℝ)⌋₊=2 := Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num,by norm_num⟩
  have v : ⌊(16/3:ℝ)⌋₊=5 := Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num,by norm_num⟩
  norm_num [third] at a; norm_num [other] at b; exact ⟨f,stay,a.trans u,b.trans v⟩
