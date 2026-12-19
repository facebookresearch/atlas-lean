/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Expected feedback posterior gain.** At a fixed feedback history, let $p$ be the posterior
law of a message on a finite set, $e$ a deterministic assignment of messages to channel inputs,
and $W$ a finite channel. Let $a$ be the induced input law and $b$ the induced output law. On
observing $y$, the new message law is $r_y(i)=p_i W(y\mid e(i))/b_y$ when $b_y>0$; its values
at impossible outputs do not affect expectations. The expected logarithm of the ratio of the
updated to the old mass of the true message equals the mutual information of the input and
output in nats, equivalently the prior message entropy minus its mean posterior entropy.
Zero joint masses contribute nothing.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §23.1, (23.1), p. 444, for the one-step expected log posterior gain, and §3.2,
Theorem 3.4(b), (3.3), p. 44, for the entropy difference. The finite normalization and zero-mass
cases are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem feedback_posterior_drift {M X Y : Type*} [Fintype M] [Fintype X] [Fintype Y]
    [DecidableEq X] (p : M → ℝ) (e : M → X) (W : X → Y → ℝ) (hp : ∀ i, 0 ≤ p i)
    (pn : ∑ i, p i = 1) (hW : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1) :
    let a := fun x => ∑ i, if e i = x then p i else 0
    let b := fun y => ∑ i, p i * W (e i) y
    let r := fun y i => p i * W (e i) y / b y
    let H := fun (s : M → ℝ) => ∑ i, -(s i * log (s i))
    let G := ∑ i, ∑ y, p i * W (e i) y * log (r y i / p i)
    (∑ y, b y = 1) ∧ (∀ y, b y ≠ 0 → ∑ i, r y i = 1) ∧
      G = ∑ x, ∑ y, a x * W x y * log (W x y / b y) ∧ G = H p - ∑ y, b y * H (r y) := by
  classical
  intro a b r H G
  have bz (y i) : b y = 0 → p i * W (e i) y = 0 := fun h =>
    (mul_nonneg (hp i) (hW _ _)).antisymm' ((single_le_sum
      (fun j (_ : j ∈ univ) => mul_nonneg (hp j) (hW (e j) y)) (mem_univ i)).trans_eq h)
  have mass (i y) : b y * r y i = p i * W (e i) y := by
    by_cases h : b y = 0
    · simp [h,bz y i h]
    · dsimp only [r]; field_simp
  have term (i y) : p i * W (e i) y * log (r y i / p i) =
      p i * (W (e i) y * log (W (e i) y / b y)) := by
    by_cases h : p i = 0
    · simp [h]
    · dsimp only [r]; rw [show p i * W (e i) y / b y / p i = W (e i) y / b y by field_simp]; ring
  refine ⟨?_,fun y h => by dsimp only [r]; rw [← sum_div,div_self h],?_,?_⟩
  · dsimp [b]; rw [sum_comm]; simp only [← mul_sum,wn,mul_one,pn]
  · dsimp only [G,a]; simp_rw [term, mul_assoc, ← mul_sum, sum_mul]
    rw [sum_comm]; apply sum_congr rfl; intro i _; simp [ite_mul]
  · have eq (i y) : p i * W (e i) y * log (r y i / p i) =
        -(p i * log (p i)) * W (e i) y + b y * (r y i * log (r y i)) := by
      by_cases h : p i * W (e i) y = 0
      · rw [← mul_assoc,mass,
          show -(p i * log (p i))*W (e i) y = -(p i*W (e i) y)*log (p i) by ring,h]; ring
      · have hp' := (mul_ne_zero_iff.mp h).1
        have hr : r y i ≠ 0 := fun h' => h (by rw [← mass,h',mul_zero])
        rw [log_div hr hp',← mul_assoc,mass]; ring
    dsimp only [G,H]; simp_rw [eq,sum_add_distrib,← mul_sum,wn,mul_one]
    rw [sum_comm (f := fun i y => b y * (r y i * log (r y i)))]; simp [sum_neg_distrib, mul_sum]

end InformationTheory
