/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.ErdosProblem1102Complete
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Range

open Filter
open scoped Topology
open MathlibExt.NumberTheory.ErdosProblem1102Wanted

namespace MathlibExtTest.NumberTheory.ErdosProblem1102Complete

/-- Positive test: `sharpDensityQ_holds` provides a strictly increasing sequence of
squarefree integers with property Q and natural density `6 / π ^ 2`. -/
example : ∃ A : ℕ → ℕ, StrictMono A ∧ (∀ j, Squarefree (A j)) ∧
    HasPropertyQ (Set.range A) ∧
    Tendsto (fun j : ℕ ↦ (j / A j : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) :=
  sharpDensityQ_holds

/-- Positive test: the witness sequence from `sharpDensityQ_holds` has strictly positive
terms from index `1` onward and every term is squarefree. -/
example : ∃ A : ℕ → ℕ, 0 < A 1 ∧ Squarefree (A 0) ∧ Squarefree (A 5) ∧
    HasPropertyQ (Set.range A) := by
  obtain ⟨A, hmono, hsq, hQ, _⟩ := sharpDensityQ_holds
  exact ⟨A, lt_of_le_of_lt (Nat.zero_le _) (hmono (by norm_num : 0 < 1)),
    hsq 0, hsq 5, hQ⟩

/-- Genuine negative boundary test: the full sequence `id : ℕ → ℕ` is strictly increasing
with density `1 > 6 / π ^ 2`, and fails `HasPropertyQ (Set.range id)` because every
`n ≥ 4` has some `a < 4 ≤ n` with `4 ∣ n + a`. -/
example : StrictMono (id : ℕ → ℕ) ∧ ¬ HasPropertyQ (Set.range (id : ℕ → ℕ)) := by
  refine ⟨strictMono_id, ?_⟩
  intro hQ
  have hsub : {n : ℕ | ∀ a ∈ Set.range (id : ℕ → ℕ), a < n → Squarefree (n + a)} ⊆
      Set.Iio 4 := by
    intro n hn
    by_contra hge
    have h4 : 4 ≤ n := Nat.le_of_not_lt hge
    let a : ℕ := (4 - n % 4) % 4
    have ha_lt : a < n := lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) h4
    have hsq : Squarefree (n + a) := hn a ⟨a, rfl⟩ ha_lt
    have hdvd : 2 * 2 ∣ n + a := by
      have hmod : (n + a) % 4 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hmod
    exact Nat.squarefree_iff_prime_squarefree.mp hsq 2 Nat.prime_two hdvd
  exact (Set.finite_Iio 4).not_infinite (hQ.mono hsub)

end MathlibExtTest.NumberTheory.ErdosProblem1102Complete
