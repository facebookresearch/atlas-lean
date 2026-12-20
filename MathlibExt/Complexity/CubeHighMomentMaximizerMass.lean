/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Filter
open scoped BigOperators Topology

/-- **High normalized moments recover the uniform mass of all maximizers.**
Let $f$ be a real function on the Boolean cube whose largest magnitude $|f(x)|$ is $M>0$, and
let $p$ be the fraction of inputs with $|f|=M$. Then $p>0$, and the uniform mean over the cube
of $(|f|/M)^k$ converges to $p$ as $k\to\infty$. Let $0\le r<1$ and suppose every input with
$|f|\ne M$ has $|f|\le rM$. For every $k=0,1,2,\ldots$, with $0^0=1$, the excess of that mean
over $p$ lies between zero and $(1-p)r^k$, and equals $(1-p)r^k$ when every input with
$|f|\ne M$ has $|f|=rM$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.13, p. 37, asks for monotonicity of finite absolute power
means, including the infinity endpoint. The normalized integer moments used here identify the
mass of the maximizing inputs and have a geometric remainder controlled by the second-largest
magnitude. The recovery formula and remainder are proved here. -/
theorem cube_high_moment_maximizer_mass {n : ℕ} (f : BoolCube n → ℝ) (M : ℝ) (hm : 0 < M)
    (top : IsGreatest (Set.range fun x => |f x|) M) :
    let A := univ.filter fun x => |f x|=M
    let p := (A.card:ℝ)/(2:ℝ)^n
    let m := fun k : ℕ => 𝔼 x,(|f x|/M)^k
    0<p ∧ Tendsto m atTop (𝓝 p) ∧ ∀ r : ℝ,0 ≤ r → r<1 →
      (∀ x,x∉A → |f x| ≤ r*M) → ∀ k : ℕ,0 ≤ m k-p ∧ m k-p ≤ (1-p)*r^k ∧
        ((∀ x,x∉A → |f x|=r*M) → m k-p=(1-p)*r^k) := by
  classical
  intro A p m
  have mem x : x∈A ↔ |f x|=M := by simp [A]
  let I := fun x => if x∈A then (1:ℝ) else 0
  have mi : (𝔼 x,I x)=p := by dsimp [I,p]; rw [expect_eq_sum_div_two_pow]; simp
  have rest : (𝔼 x,(1-I x))=1-p := by rw [expect_sub_distrib,Fintype.expect_const,mi]
  have low k x : I x ≤ (|f x|/M)^k := by
    by_cases h : x∈A
    · simp [I,h,(mem x).mp h,hm.ne']
    · simp only [I,ite_eq_right h]; positivity
  obtain ⟨x,hx⟩ := top.1
  refine ⟨div_pos (by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨x,(mem x).mpr hx⟩))
    (by positivity),?_,?_⟩
  · have t x : Tendsto (fun k : ℕ => (|f x|/M)^k) atTop (𝓝 (I x)) := by
      by_cases h : x∈A
      · simp [I,h,(mem x).mp h,hm.ne']
      · have l := lt_of_le_of_ne (top.2 ⟨x,rfl⟩) (fun eq => h ((mem x).mpr eq))
        simpa [I,h] using tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (abs_nonneg _) hm.le)
          ((div_lt_one hm).mpr l)
    have s := tendsto_finsetSum univ (fun x _ => t x)
    rw [←mi,expect_eq_sum_div_two_pow]; dsimp only [m]
    simp_rw [expect_eq_sum_div_two_pow]
    exact s.div_const _
  · intro r hr _ upper k; have bound x : (|f x|/M)^k-I x ≤ (1-I x)*r^k := by
      by_cases h : x∈A
      · simp [I,h,(mem x).mp h,hm.ne']
      · simp only [I,ite_eq_right h,sub_zero,one_mul]
        exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hm.le)
          ((div_le_iff₀ hm).mpr (upper x h)) _
    have iden : m k-p=𝔼 x,((|f x|/M)^k-I x) := by rw [expect_sub_distrib,mi]
    refine ⟨sub_nonneg.mpr (mi ▸ expect_le_expect (fun x _ => low k x)),?_ ,?_⟩
    · rw [iden,←rest,expect_mul]; exact expect_le_expect fun x _ => bound x
    · intro eq; rw [iden,←rest,expect_mul]; apply expect_congr rfl; intro x _; by_cases h : x∈A
      · simp [I,h,(mem x).mp h,hm.ne']
      · simp [I,h,eq x h,hm.ne']

end BooleanCube
