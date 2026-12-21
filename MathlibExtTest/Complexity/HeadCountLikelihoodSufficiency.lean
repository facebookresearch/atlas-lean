/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HeadCountLikelihoodSufficiency
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {n : ℕ} (a b : Fin n → ℝ) (ha : ∀ i,0<a i) (hb : ∀ i,0<b i)
    (i j : Fin n) (ne : b i*a j≠b j*a i) :
    let P := fun (w : Fin n → ℝ) (S : Finset (Fin n)) => (∏ k∈S,w k)/(∏ k,(1+w k))
    ∃ l k : Fin n,P b {l}/P a {l}≠P b {k}/P a {k} := by
  intro P; by_contra! all
  obtain ⟨r,_,h⟩ := (head_count_likelihood_sufficiency a b ha hb).2.2.1.mpr all
  exact ne (by rw [h i,h j]; ac_rfl)

-- With no coordinates the singleton comparison is vacuous, yet a positive common factor exists.
example (a b : Fin 0 → ℝ) : ∃ r : ℝ, 0 < r ∧ ∀ i, b i = r * a i :=
  (head_count_likelihood_sufficiency a b (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).2.2.1.mpr
    (fun i => Fin.elim0 i)
