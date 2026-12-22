/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TruncatedCountUnbiasedObstruction
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Polynomial

example (n : ℕ) (g : (Unit → Fin (n+1)) → ℝ) :
    ¬∀ x∈Set.Ioo (0:ℝ) 1,
      (∑ y,g y*∏ i : Unit,(((n+1).choose ((y i).val+1):ℝ)*x^((y i).val+1)*
        (1-x)^(n-(y i).val)/(1-(1-x)^(n+1))))=x := by
  intro e
  have z := (truncated_count_unbiased_obstruction (fun _ : Unit => n) g X).1
    (fun x hx => by simpa only [eval_X] using e x hx)
  have c := congrArg (fun p : ℝ[X] => p.coeff 1) z
  simp at c
