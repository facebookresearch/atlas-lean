/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SystemsBiology
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

/-!
# The kernel of an irreducible rate matrix

A vector killed by an irreducible rate matrix is constant: at a state where it is largest, the
row sum being zero forces every state reachable in one positive jump to carry the same value,
and irreducibility carries that along the whole chain. This is the maximum principle for the
generator of a continuous-time Markov chain.

## Main result

* `eq_const_of_mulVec_eq_zero`: `Q *ᵥ d = 0` makes `d` constant.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.RateMatrixKernel

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- At a state where `d` is largest, every state reachable from it in one positive jump
carries the same value. -/
theorem eq_of_mem_argmax {Q : Matrix ι ι ℝ} (hQ : ProbabilityTheory.IsRateMatrix Q)
    {d : ι → ℝ} (hd : Q *ᵥ d = 0) {i : ι} (hi : ∀ j, d j ≤ d i) {j : ι}
    (hij : i ≠ j) (hpos : 0 < Q i j) : d j = d i := by
  classical
  have hrow : ∑ k : ι, Q i k = 0 := by
    have := congrFun hQ.mulVec_one i
    simpa [Matrix.mulVec, dotProduct] using this
  have hzero : ∑ k : ι, Q i k * (d k - d i) = 0 := by
    have h1 : ∑ k : ι, Q i k * d k = 0 := by
      have := congrFun hd i
      simpa [Matrix.mulVec, dotProduct] using this
    have h2 : ∑ k : ι, Q i k * d i = 0 := by
      rw [← Finset.sum_mul, hrow, zero_mul]
    calc ∑ k : ι, Q i k * (d k - d i)
        = (∑ k : ι, Q i k * d k) - ∑ k : ι, Q i k * d i := by
          simp [mul_sub, Finset.sum_sub_distrib]
      _ = 0 := by rw [h1, h2, sub_zero]
  have hnonpos : ∀ k ∈ Finset.univ, Q i k * (d k - d i) ≤ 0 := by
    intro k _
    rcases eq_or_ne k i with rfl | hk
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hQ.nonneg_of_ne (Ne.symm hk)) (by linarith [hi k])
  have := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).1 hzero j (Finset.mem_univ j)
  have hne : Q i j ≠ 0 := ne_of_gt hpos
  have : d j - d i = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · exact h
  linarith

/-- **The maximum principle for a rate matrix.** A vector killed by an irreducible rate matrix
is constant. -/
theorem eq_const_of_mulVec_eq_zero [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hQ : ProbabilityTheory.IsRateMatrix Q)
    (hirr : MathlibExt.Biology.Dynamics.SystemsBiology.IsIrreducible Q)
    {d : ι → ℝ} (hd : Q *ᵥ d = 0) : ∃ c : ℝ, ∀ i, d i = c := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ d ⟨Classical.arbitrary ι, by simp⟩
  have hmax : ∀ j, d j ≤ d i₀ := fun j => hi₀ j (Finset.mem_univ j)
  refine ⟨d i₀, fun j => ?_⟩
  have key : ∀ a b : ι, Relation.ReflTransGen (fun x y => x ≠ y ∧ 0 < Q x y) a b →
      d a = d i₀ → d b = d i₀ := by
    intro a b hab
    induction hab with
    | refl => exact fun h => h
    | tail _ hstep ih =>
        intro ha
        have hprev := ih ha
        rename_i c e _
        have hcmax : ∀ k, d k ≤ d c := by
          intro k; rw [hprev]; exact hmax k
        exact (eq_of_mem_argmax hQ hd hcmax hstep.1 hstep.2).trans hprev
  exact key i₀ j (hirr i₀ j) rfl

end Domains.Biology.Dynamics.RateMatrixKernel
