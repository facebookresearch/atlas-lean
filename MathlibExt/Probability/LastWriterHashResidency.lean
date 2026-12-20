/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Residency under direct-mapped overwrites

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan requires
injectivity for an exact static dictionary. This lossy last-writer variant looks up a random
target after the writes, using a full independent-address law rather than just a pairwise
collision bound.
-/

@[expose] public section
namespace MathlibExt.Probability.LastWriterHashResidency
open Finset
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- **Survival after later writes.** For arbitrary real weights $p_b$ on a finite set $B$ and
$k\ge0$, this is $S_p(k)=\sum_{b\in B}p_b(1-p_b)^k$. When $p$ is a bucket law, it is the
chance that a target key survives $k$ later writes in a direct-mapped table that keeps only the
latest write per cell, with independent addresses drawn from $p$: given the target address
$b$, all later keys must avoid $b$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan's static
dictionary rules out collisions. This lossy overwrite model instead asks whether one previously
written key is still retrievable. -/
noncomputable def survive (p : B → ℝ) (k : ℕ) := ∑ b,p b*(1-p b)^k

/-- **Exact hit law, including repeated bucket choices.** For real weights $p$ on a finite set
$B$ with $\sum_b p_b=1$ and $k\ge0$, summing $p_b\prod_{i<k}p_{v_i}$ over all targets $b\in B$
and all length-$k$ tuples $v$ of buckets avoiding $b$ (repeats allowed) gives
$S_p(k)=\sum_{b}p_b(1-p_b)^k$. The identity needs only normalization; reading it as the
probability that the target survives, with fully independent addresses, also needs $p\ge0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source bounds
static key collisions. The target-weighted birthday avoidance calculation here gives residency
after overwrites. -/
theorem residency (p : B → ℝ) (norm : ∑ b, p b = 1) (k : ℕ) :
    (∑ b,∑ v : Fin k → B,p b*(if ∀ i,v i ≠ b then ∏ i,p (v i) else 0))=survive p k := by
  classical
  unfold survive; apply sum_congr rfl; intro b _; rw [← mul_sum]; congr 1
  let w := fun j ↦ if j=b then 0 else p j
  have row (v : Fin k → B) : (∏ i : Fin k,w (v i))=if ∀ i,v i ≠ b then ∏ i,p (v i) else 0 := by
    by_cases h : ∀ i,v i ≠ b
    · rw [ite_eq_left h]; exact prod_congr rfl (fun i _ ↦ ite_eq_right (h i))
    · rw [ite_eq_right h]; push Not at h; obtain ⟨i,hit⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [w,hit])
  simp_rw [← row]; rw [← Fintype.prod_sum]
  have e : (∑ i,w i)=1-p b := by
    have z (i : B) : w i=p i-(if i=b then p b else 0) := by by_cases h : i=b <;> simp [w,h]
    simp_rw [z,sum_sub_distrib,norm]; simp
  simp [e]

omit [DecidableEq B] in
/-- **Heavier keys last maximize expected hit weight.** With iid addresses from a
finite probability law, list the key weights in nonincreasing order of priority and index
the final write by zero, the penultimate by one and so on. For these positions the ordering
that puts the highest priorities latest maximizes the weighted survival sum. A rival order
ties iff priorities co-vary with survival probability, which allows equal priorities and
survival plateaus. No claim is made about retaining every key simultaneously.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. The source seeks a
perfect static address assignment. This optimization derives the best write order when the
assignment remains random and collisions overwrite. -/
theorem order {n : ℕ} (p : B → ℝ) (nn : ∀ b, 0 ≤ p b) (norm : ∑ b, p b = 1)
    (w : Fin n → ℝ) (sorted : Antitone w) (σ : Equiv.Perm (Fin n)) :
    let q := fun i : Fin n ↦ survive p i.val
    (∑ i,q i*w (σ i)) ≤ (∑ i,q i*w i) ∧
      ((∑ i,q i*w (σ i))=(∑ i,q i*w i) ↔ Monovary q (w ∘ σ)) := by
  intro q; have one b : p b ≤ 1 := norm ▸ single_le_sum (fun b _ ↦ nn b) (mem_univ b)
  have anti : Antitone q := by
    intro i j le; apply sum_le_sum; intro b _; apply mul_le_mul_of_nonneg_left _ (nn b)
    exact pow_le_pow_of_le_one (sub_nonneg.mpr (one b)) (by linarith [nn b]) le
  exact ⟨(anti.monovary sorted).sum_mul_comp_perm_le_sum_mul,
    (anti.monovary sorted).sum_mul_comp_perm_eq_sum_mul_iff⟩

end MathlibExt.Probability.LastWriterHashResidency
