/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AnonymousTripleMergerEnvironment
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Four positive laws with a common uniform mean and identical named pair
-- probabilities. Standard triple coincidences cannot separate the fits.
-- Merge the two enriched labels: the resulting triple readings differ.
example :
    let a : Fin 4 → ℚ := ![3/10,3/10,1/5,1/5]; let b : Fin 4 → ℚ := ![1/5,1/5,3/10,3/10]
    let A : Fin 4 → ℚ := ![7/20,7/20,3/20,3/20]; let B : Fin 4 → ℚ := ![9/40,9/40,11/40,11/40]
    let mix := fun (w : ℚ) (f : (Fin 4 → ℚ) → ℚ) (p q : Fin 4 → ℚ) => w*f p+(1-w)*f q
    let plain := fun (p : Fin 4 → ℚ) => ∑ i,p i^3
    let merged := fun (p : Fin 4 → ℚ) => (p 0+p 1)^3+p 2^3+p 3^3
    (∀ i j,mix (1/2) (fun p => p i*p j) a b=mix (1/5) (fun p => p i*p j) A B) ∧
      mix (1/2) plain a b=mix (1/5) plain A B ∧ mix (1/2) merged a b≠mix (1/5) merged A B := by
  intro a b A B mix plain merged
  refine ⟨?_,by norm_num [mix,plain,a,b,A,B,Fin.sum_univ_succ],by norm_num [mix,merged,a,b,A,B]⟩
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [a,b,A,B,mix]
