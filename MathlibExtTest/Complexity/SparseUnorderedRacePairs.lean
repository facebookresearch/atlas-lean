/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseUnorderedRacePairs
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p q : Fin 3 → ℝ) (hp : ∀ i,p i∈Set.Ioo 0 1) (hq : ∀ i,q i∈Set.Ioo 0 1)
    (agree : ∀ i j,i≠j → p i*p j/(1-p i)+p j*p i/(1-p j)=
      q i*q j/(1-q i)+q j*q i/(1-q j)) : p=q := by
  let f : ℕ → Fin 3 := fun k => ⟨k%3,Nat.mod_lt _ (by decide)⟩
  have cyc : ∃ n : ℕ,Odd n ∧ ∃ g : ℕ → Fin 3,g 0=0 ∧ g n=0 ∧ ∀ k<n,g k≠g (k+1) := by
    refine ⟨3,by decide,f,rfl,rfl,?_⟩; intro k hk; interval_cases k <;> decide
  have conn (i : Fin 3) : ∃ n : ℕ,∃ g : ℕ → Fin 3,g 0=0 ∧ g n=i ∧ ∀ k<n,g k≠g (k+1) := by
    refine ⟨i.val,f,rfl,Fin.ext (Nat.mod_eq_of_lt i.isLt),?_⟩
    intro k hk; have k2 : k<2 := by omega
    interval_cases k <;> decide
  exact (sparse_unordered_race_pairs (·≠·) 0 cyc conn p q hp hq).mp agree

-- The unordered edge probabilities need not factor as endpoint products.
example :
    let w : Fin 4 → ℝ := ![1/10,2/10,3/10,4/10]
    let H := fun i j => w i*w j/(1-w i)+w j*w i/(1-w j)
    H 0 2*H 1 3 ≠ H 0 3*H 1 2 := by norm_num
