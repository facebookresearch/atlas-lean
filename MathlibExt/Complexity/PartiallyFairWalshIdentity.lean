/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real

/-- **A biased Walsh coefficient is a parity correlation with its tested coordinates made fair.**
Let $f$ be a real function on the cube $\{\pm1\}^n$, let $p_i\in(0,1)$ be the probability of a
positive sign at coordinate $i$, $m_i=2p_i-1$, and $\sigma_i=2\sqrt{p_i(1-p_i)}$. Fix a set $S$ of
coordinates. The coefficient of $f$ at $S$ in the centered, variance-one product basis,
$C_S=\mathbb{E}_p\bigl[f(x)\prod_{i\in S}(x_i-m_i)/\sigma_i\bigr]$ with $x$ drawn from the product
law of the $p_i$, equals $\prod_{i\in S}\sigma_i$ times the correlation of $f$ with the parity
$\chi_S$ under the law with independent fair signs on $S$ and the original biases elsewhere. Hence,
for this fixed $S$, if $|f(x)|\le B$ for all $x$, then $|C_S|\le B\prod_{i\in S}\sigma_i$. If $f$
takes only the values $\pm1$, the correlation factor equals one minus twice the probability, under
the same partially fair law, that $f$ differs from $\chi_S$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.25(c), p. 238, for the coefficient bound, read pointwise: the
theorem bounds the coefficient at one fixed $S$ by the product over that $S$. The book's p is the
probability of the negative sign; here p is the probability of the positive sign. The identity
with the partially fair law and the disagreement formula for signs are proved here and are not
credited to that exercise. -/
theorem partially_fair_walsh_identity {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (S : Finset (Fin n)) (f : BoolCube n → ℝ) :
    let w := fun i (b : Bool) => if b then p i else 1 - p i
    let σ := fun i => 2 * sqrt (p i * (1 - p i))
    let C := ∑ x : BoolCube n, (∏ i, w i (x i)) * f x *
      ∏ i ∈ S, (cubeVal (x i) - (2*p i-1)) / σ i
    let ν := fun x : BoolCube n => ∏ i, if i ∈ S then (1/2 : ℝ) else w i (x i)
    let s := ∏ i ∈ S, σ i
    C = s * ∑ x, ν x * (f x * cubeChi n S x) ∧
      (∀ B : ℝ, (∀ x, |f x| ≤ B) → |C| ≤ s*B) ∧
      ((∀ x, f x ^ 2 = 1) → C = s * (1 - 2 * ∑ x, if f x = cubeChi n S x then 0 else ν x)) := by
  classical
  intro w σ C ν s
  have wp i b : 0 ≤ w i b := by cases b <;> simp [w,(hp i).1.le,(hp i).2.le]
  have sp i : 0 < σ i :=
    mul_pos (by norm_num) (sqrt_pos_of_pos (mul_pos (hp i).1 (sub_pos.mpr (hp i).2)))
  have nn x : 0 ≤ ν x := prod_nonneg fun i _ => by
    split
    · norm_num
    · exact wp ..
  have one : ∑ x, ν x = 1 := by
    let v := fun i (b : Bool) => if i ∈ S then (1/2 : ℝ) else w i b
    change (∑ x : BoolCube n, ∏ i, v i (x i)) = 1
    rw [← Fintype.prod_sum v]; apply prod_eq_one; intro i _; by_cases hi : i ∈ S <;> simp [v,hi,w]
  have single i b : w i b * ((cubeVal b - (2*p i-1)) / σ i) = (1/2)*σ i*cubeVal b := by
    have se : σ i ^ 2 = 4 * (p i * (1-p i)) := by
      dsimp [σ]; rw [mul_pow, sq_sqrt (mul_nonneg (hp i).1.le (sub_nonneg.mpr (hp i).2.le))]; ring
    cases b <;> simp [w] <;> field_simp [(sp i).ne'] <;> nlinarith only [se]
  have term x : (∏ i, w i (x i)) * f x * (∏ i ∈ S, (cubeVal (x i) - (2*p i-1)) / σ i) =
      s * (ν x * (f x * cubeChi n S x)) := by
    let d := fun i => (cubeVal (x i) - (2*p i-1)) / σ i
    have cut (z : Fin n → ℝ) : (∏ i ∈ S, z i) = ∏ i, if i ∈ S then z i else 1 := by
      simp
    dsimp only [s,ν,cubeChi]; rw [cut σ,cut (fun i => cubeVal (x i))]
    change (∏ i, w i (x i)) * f x * (∏ i ∈ S, d i) = _
    rw [cut d]; calc _ = f x * ∏ i, w i (x i) * (if i ∈ S then d i else 1) := by
                           rw [prod_mul_distrib]; ring
                      _ = f x * ∏ i, (if i ∈ S then σ i else 1) *
                          (if i ∈ S then (1/2 : ℝ) else w i (x i)) *
                          (if i ∈ S then cubeVal (x i) else 1) := by
                            congr 1; apply prod_congr rfl; intro i _; by_cases hi : i ∈ S
                            · simp only [ite_eq_left hi,d,single]; ring
                            · simp [hi]
                      _ = _ := by simp only [prod_mul_distrib]; ring
  have form : C = s * ∑ x, ν x*(f x*cubeChi n S x) := by dsimp only [C]; simp_rw [term, ← mul_sum]
  have sn : 0 ≤ s := prod_nonneg fun i _ => (sp i).le
  refine ⟨form, ?_, ?_⟩
  · intro B bound; rw [form,abs_mul,abs_of_nonneg sn]; apply mul_le_mul_of_nonneg_left _ sn
    calc |∑ x, ν x * (f x * cubeChi n S x)| ≤ ∑ x, |ν x * (f x * cubeChi n S x)| :=
           abs_sum_le_sum_abs ..
         _ ≤ ∑ x, ν x * B := by
           apply sum_le_sum; intro x _; rcases cubeChi_eq_one_or_neg_one S x with h|h <;>
             simpa [h,abs_mul,abs_of_nonneg (nn x)] using mul_le_mul_of_nonneg_left (bound x) (nn x)
         _ = B := by rw [← sum_mul,one,one_mul]
  · intro sf; rw [form]; congr 1
    have pt x : ν x * (f x * cubeChi n S x) = ν x - 2 * (if f x = cubeChi n S x then 0 else ν x) :=
        by
      have fs : f x = 1 ∨ f x = -1 := sq_eq_one_iff.mp (sf x)
      rcases fs with h|h <;> rcases cubeChi_eq_one_or_neg_one S x with k|k <;>
        norm_num [h,k] <;> ring
    simp_rw [pt,sum_sub_distrib,← mul_sum,one]

end BooleanCube
