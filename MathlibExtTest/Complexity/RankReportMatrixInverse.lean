/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RankReportMatrixInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b z w : ℝ) (pz : 0<z) (pw : 0<w)
    (lo : (2*a*z+z^2)/(1+z)^2=(2*b*w+w^2)/(1+w)^2)
    (hi : (2*(1-a)*z+z^2)/(1+z)^2=(2*(1-b)*w+w^2)/(1+w)^2) : z=w ∧ a=b := by
  let M := fun (t : ℝ) (i j : ℕ) => if i=j then t else 1-t
  have ok t : (∀ i<2,(∑ j∈range 2,M t i j)=1) ∧ ∀ j<2,(∑ i∈range 2,M t i j)=1 := by
    constructor <;> intro k hk <;> interval_cases k <;> norm_num [M,sum_range_succ]
  have h := (rank_report_matrix_inverse 2 (by decide) ({0}:Finset ℝ) (by simp)
    (fun _ => z) (fun _ => w) (fun _ _ => pz) (fun _ _ => pw) (by simp) (M a) (M b)
    (ok a) (ok b)).mp
  have v := h (fun _ _ i hi2 => by
    interval_cases i
    · norm_num [M,sum_range_succ]; convert lo using 1
    · norm_num [M,sum_range_succ]; convert hi using 1)
  exact ⟨v.1 0 (by simp),by simpa [M] using v.2 0 (by decide) 0 (by decide)⟩
