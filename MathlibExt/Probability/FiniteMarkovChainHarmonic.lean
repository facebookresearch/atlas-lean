/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.Data.Finset.Max

/-!
# Harmonic vectors of finite irreducible chains

A real-valued harmonic vector for a finite irreducible stochastic matrix is constant.
For an empty state space the conclusion is vacuous. No aperiodicity or convergence of the
individual matrix powers is needed.
-/

public section

open Matrix
open scoped BigOperators

namespace MathlibExt.Probability.FiniteMarkovChainHarmonic

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Harmonic vectors of a finite irreducible stochastic matrix are constant.** If `P` is
row-stochastic and irreducible and `P *ᵥ f = f`, there is a real number `c` such that
`f x = c` at every state `x`. No aperiodicity assumption is needed.

Choose a maximizer `x` of `f`. Every power of `P` is row-stochastic and still fixes `f`.
For any state `y`, irreducibility gives a positive power with strictly positive entry
from `x` to `y`. If `f y` were strictly less than `f x`, the average in row `x` of that
power would be strictly less than `f x`, a contradiction.

See Levin and Peres, *Markov Chains and Mixing Times*, second edition (2017),
[Lemma 1.16](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf). -/
theorem exists_const_of_mulVec_eq_self
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hirr : P.IsIrreducible) (f : S → ℝ) (hf : P *ᵥ f = f) :
    ∃ c : ℝ, ∀ x : S, f x = c := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨0, fun x => (hS.false x).elim⟩
  · obtain ⟨x, _, hmax⟩ := Finset.exists_max_image Finset.univ f
      (Finset.univ_nonempty_iff.mpr hS)
    have hfixed (k : ℕ) : (P ^ k) *ᵥ f = f := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hf, ih]
    refine ⟨f x, fun y => le_antisymm (hmax y (Finset.mem_univ y)) (le_of_not_gt ?_)⟩
    intro hy
    obtain ⟨k, _, hxy⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos (fun _ _ => nonneg_of_mem_rowStochastic hP)).mp
        hirr x y
    have hk : P ^ k ∈ Matrix.rowStochastic ℝ S := pow_mem hP k
    have hlt : f x < f x := calc
      f x = ∑ z, (P ^ k) x z * f z := by rw [← Matrix.mulVec_apply_eq_sum, hfixed k]
      _ < ∑ z, (P ^ k) x z * f x :=
        Finset.sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left (hmax z hz)
          (nonneg_of_mem_rowStochastic hk))
          ⟨y, Finset.mem_univ y, mul_lt_mul_of_pos_left hy hxy⟩
      _ = f x := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hk x, one_mul]
    exact (lt_irrefl _) hlt

end MathlibExt.Probability.FiniteMarkovChainHarmonic
