/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped symmDiff

private lemma charPair {n} (A B : Finset (Fin n)) (x : BoolCube n) :
    cubeChi n A x * cubeChi n B x = cubeChi n (A ∆ B) x := by
  have expand (U : Finset (Fin n)) : cubeChi n U x = ∏ i, if i ∈ U then cubeVal (x i) else 1 := by
    simp [cubeChi]
  simp_rw [expand]; rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [Finset.mem_symmDiff,a,b]

/-- **A deterministic estimator for Fourier bucket weight.** On the $n$-bit sign cube let $f$ be
real-valued. For coordinate sets $S\subseteq J$, the bucket consists of frequencies $U$ with
$U\cap J=S$; its weight is the sum of their squared Fourier coefficients. Here a coefficient
is the uniform mean of $f$ times a parity, the product of the indicated input signs.
Suppose a finite, nonempty list of seed outputs has the following property: on every
nonconstant parity its average has magnitude at most $\delta\ge0$. Enumerate all ordered triples of
seeds. Use the first two on $J$ and the same third seed off $J$ to form two queries. Weight
the product of both replies by the two parities on $S$. The mean of the scores differs from
the bucket weight by at most $\delta$ times the squared sum of absolute Fourier coefficients.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, §6.4, Proposition 6.41, p. 158.
This bound is for the query estimator with a supplied small-bias list, not the runtime of
constructing the list. The source states the algorithm for sign-valued targets, and
Proposition 6.41 does not state this bound. -/
theorem estimate_fourier_bucket {n : ℕ} {I : Type*} [Fintype I] [Nonempty I] (seed : I → BoolCube n)
    {δ : ℝ} (hδ : 0 ≤ δ) (bias : ∀ A : Finset (Fin n), A.Nonempty → |𝔼 i, cubeChi n A (seed i)| ≤ δ)
    (J S : Finset (Fin n)) (sub : S ⊆ J) (f : BoolCube n → ℝ) :
    let mix := fun (i z : I) (k : Fin n) => if k ∈ J then seed i k else seed z k
    let probe := fun i z => f (mix i z) * cubeChi n S (mix i z)
    let est := 𝔼 z, 𝔼 i, 𝔼 j, probe i z * probe j z
    let a := boolFourierCoeff n f
    |est - ∑ U : Finset (Fin n) with U ∩ J = S, a U ^ 2| ≤ δ * (∑ U, |a U|)^2 := by
  classical
  intro mix probe est a
  let μ (A : Finset (Fin n)) := 𝔼 i, cubeChi n A (seed i)
  have unit A : |μ A| ≤ 1 := by
    apply (abs_expect_le ..).trans
    apply (expect_le_expect (fun i _ => ?_)).trans_eq (Fintype.expect_const 1)
    rcases cubeChi_eq_one_or_neg_one A (seed i) with e|e <;> simp [e]
  have empty : μ ∅ = 1 := by simp [μ]
  let left (U : Finset (Fin n)) := (U ∩ J) ∆ S
  let right (U V : Finset (Fin n)) := (U \ J) ∆ (V \ J)
  let ch (U : Finset (Fin n)) i z := cubeChi n (left U) (seed i) * cubeChi n (U \ J) (seed z)
  have sep U i z : cubeChi n U (mix i z) = cubeChi n (U ∩ J) (seed i) *
      cubeChi n (U \ J) (seed z) := by
    rw [cubeChi,cubeChi,cubeChi, ← prod_sdiff (f := fun k => cubeVal (mix i z k))
      (inter_subset_left (s₂ := J))]
    rw [show U \ (U ∩ J) = U \ J by ext; simp,mul_comm]; congr 1
    · apply prod_congr rfl; intro k hk; simp [mix,(mem_inter.mp hk).2]
    · apply prod_congr rfl; intro k hk; simp [mix,(mem_sdiff.mp hk).2]
  have p i z : probe i z = ∑ U, a U * ch U i z := by
    change f (mix i z) * _ = _; rw [← sum_boolFourierCoeff_mul_cubeChi f (mix i z),sum_mul]
    apply sum_congr rfl; intro U _
    have eq : cubeChi n S (mix i z) = cubeChi n S (seed i) := by
      apply prod_congr rfl; intro k hk; simp [mix,sub hk]
    simp only [a,ch,left, ← charPair,eq,sep]; ring
  let g (U V : Finset (Fin n)) := μ (left U) * μ (left V) * μ (right U V)
  have gram U V : (𝔼 z, 𝔼 i, 𝔼 j, ch U i z * ch V j z) = g U V := by
    have eq i j z : ch U i z * ch V j z = cubeChi n (left U) (seed i) *
        (cubeChi n (right U V) (seed z) * cubeChi n (left V) (seed j)) := by
      simp only [ch,right, ← charPair]; ring
    simp_rw [eq, ← mul_expect, ← expect_mul]; dsimp only [g,μ]
    rw [← mul_expect, ← expect_mul]; ring
  have e : est = ∑ U, ∑ V, (a U*a V)*g U V := by
    have eq i j z : probe i z * probe j z = ∑ U, ∑ V, (a U*a V)*(ch U i z * ch V j z) := by
      rw [p,p,sum_mul]; apply sum_congr rfl; intro U _; rw [mul_sum]
      apply sum_congr rfl; intro V _; ring
    let E (p : I → I → I → ℝ) := 𝔼 z, 𝔼 i, 𝔼 j, p z i j
    have pull (c : ℝ) (q : I → I → I → ℝ) :
        (𝔼 z, 𝔼 i, 𝔼 j, c*q z i j) = c * E q := by simp only [E,mul_expect]
    simp only [est,eq,expect_sum_comm]; apply sum_congr rfl; intro U _
    apply sum_congr rfl; intro V _
    exact (pull _ (fun z i j => ch U i z * ch V j z)).trans (congrArg (a U*a V * ·) (gram U V))
  let target (U V : Finset (Fin n)) : ℝ := if U = V ∧ U ∩ J = S then 1 else 0
  have zero (A B : Finset (Fin n)) : A ∆ B = ∅ ↔ A = B := by
    constructor
    · intro h; ext i; have q := notMem_empty i; rw [← h] at q
      simp [Finset.mem_symmDiff] at q; tauto
    · rintro rfl; simp
  have err U V : |g U V - target U V| ≤ δ := by
    by_cases both : U = V ∧ U ∩ J = S
    · rcases both with ⟨rfl,eq⟩; simp [g,left,right,target,eq,empty,hδ]
    · simp only [target,both,ite_false,sub_zero,g,abs_mul]
      have bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
          (a1 : a ≤ 1) (b1 : b ≤ 1) (c1 : c ≤ 1) (sm : a ≤ δ ∨ b ≤ δ ∨ c ≤ δ) : a*b*c ≤ δ := by
        rcases sm with h|h|h
        · exact (mul_le_of_le_one_right (mul_nonneg ha hb) c1).trans
            ((mul_le_of_le_one_right ha b1).trans h)
        · exact (mul_le_of_le_one_right (mul_nonneg ha hb) c1).trans
            ((mul_le_of_le_one_left hb a1).trans h)
        · exact (mul_le_of_le_one_left hc ((mul_le_of_le_one_right ha b1).trans a1)).trans h
      apply bound (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (unit _) (unit _) (unit _)
      by_cases x : left U = ∅
      case neg => exact Or.inl (bias _ (nonempty_iff_ne_empty.mpr x))
      by_cases y : left V = ∅
      case neg => exact Or.inr (Or.inl (bias _ (nonempty_iff_ne_empty.mpr y)))
      right; right; apply bias; apply nonempty_iff_ne_empty.mpr; intro z; apply both
      have u := (zero ..).mp x; have v := (zero ..).mp y; have h := (zero ..).mp z
      refine ⟨?_,u⟩; change U \ J = V \ J at h; change U ∩ J = S at u; change V ∩ J = S at v
      ext k; by_cases mem : k ∈ J
      · simpa [mem] using Finset.ext_iff.mp (u.trans v.symm) k
      · simpa [mem] using Finset.ext_iff.mp h k
  have trueval : (∑ U, ∑ V, a U * a V * target U V) = ∑ U with U ∩ J = S, a U^2 := by
    simp [target,ite_and,mul_ite,sq,sum_filter]
  rw [e, ← trueval, ← sum_sub_distrib]; simp_rw [← sum_sub_distrib, ← mul_sub]
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ U, ∑ V, |a U| * |a V| * δ := sum_le_sum fun U _ => (abs_sum_le_sum_abs ..).trans
          (sum_le_sum fun V _ => by rw [abs_mul,abs_mul]
                                    exact mul_le_mul_of_nonneg_left (err U V) (by positivity))
       _ = _ := by simp_rw [← sum_mul, ← mul_sum, ← sum_mul]; ring

end BooleanCube
