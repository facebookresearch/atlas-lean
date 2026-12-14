/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.FDivergence
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset MathlibExt.InformationTheory.FDivergence

/-- **Processing f-information along a Markov chain.** On finite alphabets, draw $U$ from $p$,
then $X$ from the row $V(\cdot\mid U)$ and $Y$ from $W(\cdot\mid X)$. For a convex function
$f$ on the nonnegative reals with $f(1)=0$, define the information between $U$ and an observation
as the $f$-divergence of their joint law from the product of their marginals. Equivalently,
weight $f$ of each conditional-to-marginal likelihood ratio by the product law. Terms with
zero product mass are zero. The information from $Y$ is at most that from $X$; no positivity
of the channel rows or marginals is required.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
August 16, 2024, §7.8, (7.46) and Theorem 7.16, p. 134, for data processing of f-information.
Definition 7.1, p. 115, takes f(0) to be its right limit. The finite-sum inequality here is
proved for any real endpoint value consistent with convexity on the closed half-line.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem f_information_markov_processing {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (p : U → ℝ) (V : U → X → ℝ) (W : X → Y → ℝ) (hp : ∀ u, 0 ≤ p u)
    (pn : ∑ u, p u = 1) (hv : ∀ u x, 0 ≤ V u x) (vn : ∀ u, ∑ x, V u x = 1)
    (hw : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    let a := fun x => ∑ u, p u * V u x
    let T := fun u y => ∑ x, V u x * W x y
    let b := fun y => ∑ x, a x * W x y
    (∑ x, a x = 1) ∧ (∀ u, ∑ y, T u y = 1) ∧ (∑ y, b y = 1) ∧
      (∑ u, p u * fDiv f (fun x => a x) a = 0) ∧
      (∑ u, p u * fDiv f (T u) b) ≤ ∑ u, p u * fDiv f (V u) a := by
  classical
  intro a T b
  have a0 x : 0 ≤ a x := sum_nonneg fun u _ => mul_nonneg (hp _) (hv _ _)
  have an : ∑ x, a x = 1 := by dsimp [a]; rw [sum_comm]; simp only [← mul_sum,vn,mul_one,pn]
  have tn u : ∑ y, T u y = 1 := by dsimp [T]; rw [sum_comm]; simp only [← mul_sum,wn,mul_one,vn]
  refine ⟨an,tn,?_,?_,?_⟩
  · dsimp [b]; rw [sum_comm]; simp only [← mul_sum,wn,mul_one,an]
  · have h x : a x*f (a x/a x) = 0 := by by_cases z : a x = 0 <;> simp [z,hf1]
    simp [fDiv,h]
  · apply sum_le_sum; intro u _
    by_cases hp' : p u = 0
    · simp [hp']
    apply mul_le_mul_of_nonneg_left _ (hp u)
    have vanish (x) (h : a x = 0) : V u x = 0 := by
      have t := single_le_sum (f := fun j => p j*V j x)
        (fun j (_ : j ∈ univ) => mul_nonneg (hp _) (hv _ _)) (mem_univ u)
      change p u*V u x ≤ a x at t; rw [h] at t
      exact (mul_eq_zero.mp (t.antisymm (mul_nonneg (hp _) (hv _ _)))).resolve_left hp'
    have one (y) : b y * f (T u y/b y) ≤ ∑ x, W x y * (a x*f (V u x/a x)) := by
      by_cases bz : b y = 0
      · have zero (x) : a x * W x y = 0 := (mul_nonneg (a0 x) (hw _ _)).antisymm'
          ((single_le_sum (fun j (_ : j ∈ univ) => mul_nonneg (a0 j) (hw j y))
            (mem_univ x)).trans_eq bz)
        simp only [bz,zero_mul]; apply le_of_eq; symm; apply sum_eq_zero; intro x _
        calc _ = (a x*W x y)*f (V u x/a x) := by ring
             _ = 0 := by rw [zero,zero_mul]
      have pos : 0 < b y := lt_of_le_of_ne
        (sum_nonneg fun x _ => mul_nonneg (a0 x) (hw _ _)) (Ne.symm bz)
      let w := fun x => a x*W x y/b y
      have j := hf.map_sum_le (t := univ) (w := w) (p := fun x => V u x/a x)
        (fun x _ => div_nonneg (mul_nonneg (a0 x) (hw _ _)) pos.le)
        (by dsimp only [w]; rw [← sum_div,div_self bz]) (fun x _ => div_nonneg (hv _ _) (a0 x))
      have prod (x) : w x*(V u x/a x) = (V u x*W x y)/b y := by
        by_cases az : a x = 0
        · simp [w,az,vanish x az]
        · dsimp only [w]; field_simp
      simp only [smul_eq_mul,prod,← sum_div] at j
      change f (T u y/b y) ≤ _ at j
      apply (mul_le_mul_of_nonneg_left j pos.le).trans_eq
      rw [mul_sum]; apply sum_congr rfl; intro x _; dsimp [w]; field_simp
    dsimp only [fDiv]; exact (sum_le_sum fun y _ => one y).trans_eq (by
      rw [sum_comm]; simp only [← sum_mul,wn,one_mul])

end InformationTheory
