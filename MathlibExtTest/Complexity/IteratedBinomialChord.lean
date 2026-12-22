/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IteratedBinomialChord
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Filter
open scoped unitInterval Topology

example (f : I → ℝ) (hf : ∀ x : I,|f x-((1-(x:ℝ))*f 0+(x:ℝ)*f 1)|≤(x:ℝ)*(1-x))
    (x : I) :
    let B := fun (g : I → ℝ) (z : I) => ∑ j : Fin 3,bernstein 2 j z*g (bernstein.z j)
    Tendsto (fun n => B^[n] f x) atTop (𝓝 ((1-(x:ℝ))*f 0+(x:ℝ)*f 1)) := by
  intro B; have e := (iterated_binomial_chord (fun _ => 2) (fun _ => by decide)).2.mp
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1-1/2)
      (by norm_num : (1:ℝ)-1/2<1))) f hf x
  convert e using 1; funext n
  have eq : B^[n] f=Nat.rec (motive := fun _ => I → ℝ) f (fun _ g => B g) n := by
    induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply',ih]
  exact congrFun eq x
