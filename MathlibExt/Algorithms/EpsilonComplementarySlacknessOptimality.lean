/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algorithms.EpsilonComplementarySlackness
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Epsilon-complementary slackness implies near-optimality

Each slackness inequality bounds the adjusted cost of the assigned object by the adjusted cost of
any other object plus `ε`. Summing over the persons for an assignment `σ` and a competitor `τ`, the
prices of both sides cancel because both are bijections, so `σ` costs at most `n ε` more than `τ`.
With costs that are multiples of `n + 1` and `ε = 1`, the gap `n < n + 1` forces optimality.

Source: D. P. Bertsekas, *Network Optimization: Continuous and Discrete Models*, Athena
Scientific, 1998.
-/

@[expose] public section

namespace AssignmentDual

/-- **Epsilon-complementary slackness implies near-optimality.** For integer costs `c`, integer
object prices `p` and a permutation `σ` satisfying `ε`-complementary slackness, every permutation
`τ` has `∑ᵢ c(i, σ i) ≤ ∑ᵢ c(i, τ i) + n ε`. In particular, if all costs are multiples of `n + 1`
and `ε = 1`, then `σ` is optimal: `∑ᵢ c(i, σ i) ≤ ∑ᵢ c(i, τ i)` for every permutation `τ`.

Source: D. P. Bertsekas, *Network Optimization: Continuous and Discrete Models*, Athena
Scientific, 1998. -/
theorem sum_le_of_epsilonComplementarySlackness {n : ℕ} (c : Fin n → Fin n → ℤ)
    (p : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    (∀ ε : ℝ, epsilonComplementarySlackness c p σ ε → ∀ τ : Equiv.Perm (Fin n),
      ((∑ i, c i (σ i) : ℤ) : ℝ) ≤ ((∑ i, c i (τ i) : ℤ) : ℝ) + n * ε) ∧
    ((∀ i j, ((n : ℤ) + 1) ∣ c i j) → epsilonComplementarySlackness c p σ 1 →
      ∀ τ : Equiv.Perm (Fin n), ∑ i, c i (σ i) ≤ ∑ i, c i (τ i)) := by
  have key : ∀ ε : ℝ, epsilonComplementarySlackness c p σ ε → ∀ τ : Equiv.Perm (Fin n),
      ((∑ i, c i (σ i) : ℤ) : ℝ) ≤ ((∑ i, c i (τ i) : ℤ) : ℝ) + n * ε := by
    intro ε ⟨_, hcs⟩ τ
    have hi : ∀ i, ((c i (σ i) + p (σ i) : ℤ) : ℝ) ≤ ((c i (τ i) + p (τ i) : ℤ) : ℝ) + ε := by
      intro i
      refine (hcs i).trans ?_
      have : rowPotential c p i ≤ c i (τ i) + p (τ i) :=
        Finset.inf'_le _ (Finset.mem_univ (τ i))
      have : (rowPotential c p i : ℝ) ≤ ((c i (τ i) + p (τ i) : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
    have hpσ : ∑ i, p (σ i) = ∑ i, p i := Equiv.sum_comp σ p
    have hpτ : ∑ i, p (τ i) = ∑ i, p i := Equiv.sum_comp τ p
    simp only [Int.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    have e1 : (∑ i, (p (σ i) : ℝ)) = ∑ i, (p (τ i) : ℝ) := by exact_mod_cast hpσ.trans hpτ.symm
    push_cast
    linarith
  refine ⟨key, fun hdiv hcs τ => ?_⟩
  have h := key 1 hcs τ
  obtain ⟨m, hm⟩ : ((n : ℤ) + 1) ∣ ∑ i, c i (σ i) - ∑ i, c i (τ i) :=
    dvd_sub (Finset.dvd_sum fun i _ => hdiv i (σ i)) (Finset.dvd_sum fun i _ => hdiv i (τ i))
  have hlt : ∑ i, c i (σ i) - ∑ i, c i (τ i) ≤ n := by
    have : (((∑ i, c i (σ i) - ∑ i, c i (τ i) : ℤ)) : ℝ) ≤ n := by
      push_cast at h ⊢
      linarith
    exact_mod_cast this
  rw [hm] at hlt
  have hm0 : m ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith
  have : ((n : ℤ) + 1) * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hm0
  linarith

end AssignmentDual
