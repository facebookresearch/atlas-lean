/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma signed_sum {I : Type*} [Fintype I] (a v : I → ℝ) (zero : ∑ i, a i = 0)
    (budget : ℝ) (test : ∀ B : Finset I, |∑ i ∈ B, a i| ≤ budget) (ρ : ℝ)
    (osc : ∀ i j, v i-v j ≤ ρ) [Nonempty I] : |∑ i, a i*v i| ≤ ρ*budget := by
  classical
  have upper (b : I → ℝ) (z : ∑ i, b i=0) (bound : ∀ B : Finset I, ∑ i ∈ B,b i ≤ budget) :
      ∑ i, b i*v i ≤ ρ*budget := by
    obtain ⟨l,_,least⟩ := exists_min_image univ v univ_nonempty
    have pos : 0 ≤ ρ := by simpa using osc l l
    have wt i : b i*(v i-v l) ≤ if 0 ≤ b i then b i*ρ else 0 := by
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (osc i l) h
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
          (sub_nonneg.mpr (least _ (mem_univ i)))
    have le := sum_le_sum (s := univ) fun i _ => wt i
    simp only [mul_sub,sum_sub_distrib, ← sum_mul,z,zero_mul,sub_zero, ← sum_filter] at le
    rw [mul_comm ρ]; exact le.trans (mul_le_mul_of_nonneg_right (bound _) pos)
  rw [abs_le]; constructor
  · have neg := upper (fun i => -a i) (by simp [zero]) (fun B => by
      simp only [sum_neg_distrib]; linarith [(abs_le.mp (test B)).1])
    simpa only [neg_mul,sum_neg_distrib,neg_le] using neg
  · exact upper a zero fun B => (abs_le.mp (test B)).2

/-- **Error propagation for a random pointer lookup.**
Let both address sets be finite, with a nonempty current address set. At a fixed history the
current address has law $p$, and a fresh table, independent of the address, has nonnegative
row probabilities $K_i$ summing to one. Suppose the probability of every address event under
$p$ differs from uniform by at most $e$. Suppose also that any two table rows differ by at
most $r$ on every next-address event, and row $i$ differs from uniform by at most $b_i$ on
every event. After lookup the probability of any event differs from uniform by at most
$re+\mathbb E_i b_i$, averaging over uniform addresses. No independence among different
entries of the fresh table is needed.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Theorem 6.16, pp. 88–89, the random-index replacement step.
This is the conditional random-index comparison, not the communication lower bound. -/
theorem pointer_law_drift {I Y : Type*} [Fintype I] [Fintype Y] [Nonempty I]
    (p : I → ℝ) (K : I → Y → ℝ) (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (hK : ∀ i y, 0 ≤ K i y) (rowMass : ∀ i, ∑ y, K i y = 1) (e r : ℝ) (b : I → ℝ)
    (close : ∀ A : Finset I, |(∑ i ∈ A,p i)-A.card/Fintype.card I| ≤ e)
    (diam : ∀ (B : Finset Y) i j, (∑ y ∈ B,K i y)-(∑ y ∈ B,K j y) ≤ r)
    (bias : ∀ (B : Finset Y) i, |(∑ y ∈ B,K i y)-B.card/Fintype.card Y| ≤ b i) :
    let q := fun y => ∑ i, p i*K i y
    (∀ y, 0 ≤ q y) ∧ (∑ y, q y)=1 ∧ ∀ B : Finset Y,
      |(∑ y ∈ B,q y)-B.card/Fintype.card Y| ≤ r*e+𝔼 i,b i := by
  classical
  intro q; refine ⟨fun y => sum_nonneg fun i _ => mul_nonneg (hp i) (hK i y),?_,?_⟩
  · dsimp [q]; rw [sum_comm]; simp_rw [← mul_sum,rowMass,mul_one]; exact mass
  intro B
  let v i := ∑ y ∈ B, K i y
  let u : ℝ := 1/Fintype.card I
  have ad A : ∑ i ∈ A, (p i-u) = (∑ i ∈ A,p i)-A.card/Fintype.card I := by
    simp [u,sum_sub_distrib,div_eq_mul_inv]
  have cp : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have mix := signed_sum (fun i => p i-u) v (by rw [ad,mass,card_univ,div_self cp,sub_self])
    e (fun A => by rw [ad]; exact close A) r (diam B)
  let t : ℝ := B.card/Fintype.card Y
  have ident : (𝔼 i, v i)-t = (𝔼 i, (v i-t)) := by rw [expect_sub_distrib,Fintype.expect_const]
  have avg : |(𝔼 i, v i)-t| ≤ 𝔼 i, b i := by
    rw [ident,abs_le]; constructor
    · rw [← expect_neg_distrib]; apply expect_le_expect; intro i _; exact (abs_le.mp (bias B i)).1
    · apply expect_le_expect; intro i _; exact (abs_le.mp (bias B i)).2
  have dec : (∑ y ∈ B,q y)-t = (∑ i,(p i-u)*v i)+((𝔼 i,v i)-t) := by
    dsimp only [q]; rw [sum_comm]; simp_rw [← mul_sum]; change (∑ i,p i*v i)-t = _
    simp only [sub_mul,sum_sub_distrib, ← mul_sum,
      Fintype.expect_eq_sum_div_card,u,div_eq_mul_inv]; ring
  change |(∑ y ∈ B,q y)-t| ≤ _; rw [dec]; exact (abs_add_le ..).trans (add_le_add mix avg)

end MathlibExt.Computability.CommunicationComplexity
