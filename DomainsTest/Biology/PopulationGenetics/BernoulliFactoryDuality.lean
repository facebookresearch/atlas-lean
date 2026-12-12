/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.BernoulliFactoryDuality

/-! Tests for the Bernoulli factory duality: the identity factory, the Bernstein vector at a
numeric point, the pairing against a constant vector, and the dimensions of the two jumps of
the dual process. -/

open Set

namespace DomainsTest.Biology.PopulationGenetics.BernoulliFactoryDuality

open Domains.Biology.PopulationGenetics.BernoulliFactoryDuality

/-- The factory that tosses one coin at every level and returns it: `η ≡ 1` and
`f_k(x) = x`, so the acceptance indicator at `j = 1` is `1` and at `j = 0` is `0`, and the
target is the identity. -/
noncomputable def idFactory : Factory where
  f := fun p => p
  η := fun _ => 1
  fk := fun _ x => x

/-- Its acceptance indicator rejects `0` heads and accepts `1`. -/
theorem accept_idFactory (k : ℕ) :
    idFactory.accept k 0 = 0 ∧ idFactory.accept k 1 = 1 := by
  constructor
  · norm_num [Factory.accept, idFactory]
  · norm_num [Factory.accept, idFactory]

/-- The identity factory is admissible: it maps `[0,1]` to itself, is `1`-Lipschitz, tosses
one coin per level, and represents its target, because the inner sum is `p` at every level
and the geometric weights sum to `1`. -/
theorem isAdmissible_idFactory : idFactory.IsAdmissible := by
  refine ⟨fun p hp => hp, ⟨1, ?_⟩, fun k _ => by norm_num [idFactory], ?_⟩
  · exact (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ))
  · intro p hp
    have hinner : ∀ k : ℕ, ∑ j ∈ Finset.range (idFactory.η (k + 1) + 1),
        (idFactory.η (k + 1)).choose j * p ^ j * (1 - p) ^ (idFactory.η (k + 1) - j) *
          idFactory.accept (k + 1) j = p := by
      intro k
      simp only [idFactory, Factory.accept]
      norm_num [Finset.sum_range_succ]
    simp only [idFactory]
    calc p = p * 1 := by ring
      _ = p * ∑' k : ℕ, (3 / 4 : ℝ) ^ k * (1 / 4) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      _ = ∑' k : ℕ, (3 / 4 : ℝ) ^ k * (1 / 4) *
            ∑ j ∈ Finset.range (idFactory.η (k + 1) + 1),
              (idFactory.η (k + 1)).choose j * p ^ j *
                (1 - p) ^ (idFactory.η (k + 1) - j) * idFactory.accept (k + 1) j := by
          rw [← tsum_mul_left]
          exact tsum_congr fun k => by rw [hinner k]; ring

/-- The Bernstein vector of degree `2` at `1/2` is `(1/4, 1/2, 1/4)`. -/
theorem bernsteinVec_two_half :
    bernsteinVec 2 (1 / 2) 0 = 1 / 4 ∧ bernsteinVec 2 (1 / 2) 1 = 1 / 2 ∧
      bernsteinVec 2 (1 / 2) 2 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [bernsteinVec, bernsteinPolynomial, Polynomial.eval_mul,
      Polynomial.eval_pow]

/-- It sums to `1`, as `sum_bernsteinVec` gives in general. -/
theorem sum_bernsteinVec_two_half :
    ∑ i ∈ Finset.range 3, bernsteinVec 2 (1 / 2 : ℝ) i = 1 :=
  sum_bernsteinVec 2 (1 / 2)

/-- Pairing the Bernstein vector with the constant vector `3` returns `3`. -/
theorem pairing_const_three (y : ℝ) :
    pairing 4 (bernsteinVec 4 y) (fun _ => (3 : ℝ)) = 3 :=
  pairing_bernsteinVec_const 4 y 3

/-- A coalescence lowers the degree by one, and a branching at a level tossing `η` coins
raises it by `η - 1`. -/
theorem jump_dims (v : Coeffs) (k : ℕ) :
    (coalesceJump v).dim = v.dim - 1 ∧
      (branchJump idFactory k v).dim = v.dim := by
  refine ⟨coalesceJump_dim v, ?_⟩
  rw [branchJump_dim]
  simp [idFactory]

/-- The pairing is linear in its second argument. -/
theorem pairing_add (n : ℕ) (u v w : ℕ → ℝ) :
    pairing n u (fun i => v i + w i) = pairing n u v + pairing n u w := by
  simp only [pairing, mul_add]
  exact Finset.sum_add_distrib

end DomainsTest.Biology.PopulationGenetics.BernoulliFactoryDuality
