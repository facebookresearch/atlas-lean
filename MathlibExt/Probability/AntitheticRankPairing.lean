/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Data.Fin.Rev
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Antithetic pairing of ranked samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
analyzes empirical averages, not antithetic optimality. The proof here applies the rearrangement
inequality to the risk of a one-rank paired estimator.
-/

@[expose] public section
namespace MathlibExt.Probability.AntitheticRankPairing
open Finset
variable {n : ℕ}

/-- **One-rank average.** Pair the first value at a given rank with the value of the
second list at its permuted rank, and return their arithmetic mean. A uniform rank then
has the same marginal distribution in each list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
averages independent oracle values. This construction deliberately couples the two observations.
-/
noncomputable def avg (f g : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) := (f i+g (σ i))/2

/-- **Unnormalized quadratic risk.** Sum squared deviations of the paired estimator from
a fixed target over all ranks. Divide by the nonzero number of ranks for the uniform risk;
the same ordering minimizes the loss for every real target.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. The
source bounds errors of empirical means. The objective here retains the rank pairing in the
quadratic cross term. -/
noncomputable def risk (f g : Fin n → ℝ) (t : ℝ) (σ : Equiv.Perm (Fin n)) :=
  ∑ i, (avg f g σ i-t)^2

/-- **Reverse ranks minimize risk, with every tie characterized.** For two nondecreasing
real lists of equal finite length and any target, all permutations give the same estimator
mean. Their unnormalized risk differs from that of reversed pairing by half the excess of
the corresponding cross product. Reversal minimizes this risk, and equality holds exactly
when higher paired values in the second list never coincide with strictly higher values in
the first. Empty lists have zero sums; for a probabilistic reading the length is positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, Lemma 3.27, p. 68. Vadhan
considers independent draws. This optimal coupling within the permutation class uses the
rearrangement inequality. -/
theorem optimal (f g : Fin n → ℝ) (hf : Monotone f) (hg : Monotone g) (t : ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i, avg f g σ i) = ((∑ i,f i)+(∑ i,g i))/2 ∧
      2*(risk f g t σ-risk f g t Fin.revPerm) =
        (∑ i,f i*g (σ i))-(∑ i,f i*g i.rev) ∧
      risk f g t Fin.revPerm ≤ risk f g t σ ∧
      (risk f g t σ = risk f g t Fin.revPerm ↔ Antivary f (g ∘ σ)) := by
  have mean : (∑ i, avg f g σ i) = ((∑ i,f i)+(∑ i,g i))/2 := by
    unfold avg; rw [← sum_div,sum_add_distrib,Equiv.sum_comp σ]
  let v := fun i : Fin n ↦ g i.rev
  have hv : Antivary f v := hf.antivary (hg.comp_antitone Fin.rev_anti)
  let π := σ.trans Fin.revPerm
  have val i : v (π i) = g (σ i) := by simp [v,π]
  have le := hv.sum_mul_le_sum_mul_comp_perm (σ := π); simp_rw [val] at le
  have iff := hv.sum_mul_eq_sum_mul_comp_perm_iff (σ := π); simp_rw [val] at iff
  have expand (τ : Equiv.Perm (Fin n)) : 2*risk f g t τ =
      (∑ i, (f i^2/2-2*t*f i+2*t^2)) + (∑ i,(g i^2/2-2*t*g i)) + ∑ i,f i*g (τ i) := by
    have localEq i : 2*(avg f g τ i-t)^2 = (f i^2/2-2*t*f i+2*t^2) +
        (g (τ i)^2/2-2*t*g (τ i)) + f i*g (τ i) := by unfold avg; ring
    unfold risk; rw [mul_sum]; simp_rw [localEq,sum_add_distrib]
    rw [show (∑ i,(g (τ i)^2/2-2*t*g (τ i))) = ∑ i,(g i^2/2-2*t*g i) from
      Equiv.sum_comp τ (fun i ↦ g i^2/2-2*t*g i)]
  have e := expand σ; have z := expand Fin.revPerm
  have delta : 2*(risk f g t σ-risk f g t Fin.revPerm) = (∑ i,f i*g (σ i))-(∑ i,f i*g i.rev) := by
    change _ = _ + _ + ∑ i,f i*g i.rev at z; linarith
  refine ⟨mean,delta,by dsimp [v] at le; linarith,?_⟩
  have fn : v ∘ π=g ∘ σ := funext val; rw [fn] at iff
  rw [← iff]; dsimp [v]; constructor <;> intro h <;> linarith

end MathlibExt.Probability.AntitheticRankPairing
