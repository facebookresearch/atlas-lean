/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Undoing cube noise amplifies uniform error by exactly the reciprocal full-parity multiplier.**
Let $n$ be any natural number (dimension zero included) and let $r$ be real with
$0<|r|\le1$. The noise operator formula at $1/r$ is a two-sided inverse to noise at $r$ on
real functions on the cube of dimension $n$. Over all functions $g$ with $|g(y)|\le1$ for
every $y$ and all points $x$, the largest value of $|T_{1/r}\,g(x)|$ is $|1/r|^n$; the full
parity attains it at the all-true point.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercises 2.32–2.33, p. 63, ask for composition and forward norm
contraction in the noise range. The two-sided inverse and its sharp uniform amplification |r|⁻ⁿ
for 0<|r|≤1 are proved here using the polynomial extension at 1/r; for $n>0$ and $0<|r|<1$
this extension is a signed kernel, not a probability kernel. -/
theorem inverse_noise_uniform_amplification (n : ℕ) (r : ℝ) (hr : r ≠ 0) (small : |r| ≤ 1) :
    (∀ f : BoolCube n → ℝ, boolNoiseOp (1/r) (boolNoiseOp r f)=f ∧
      boolNoiseOp r (boolNoiseOp (1/r) f)=f) ∧
      IsGreatest {v : ℝ | ∃ (g : BoolCube n → ℝ) (x : BoolCube n),
        (∀ y, |g y| ≤ 1) ∧ v = |boolNoiseOp (1/r) g x|} (|(1/r)|^n) := by
  classical
  let s := 1/r
  have large : 1 ≤ |s| := by
    dsimp [s]; rw [abs_div,abs_one,le_div_iff₀ (abs_pos.mpr hr)]; simpa using small
  have mass (b : Bool) : (∑ d : Bool, |(1+s*cubeVal b*cubeVal d)/2|) = |s| := by
    cases b <;> simp only [Fintype.sum_bool,cubeVal_true,cubeVal_false,mul_one,mul_neg_one,neg_neg,
      abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    all_goals simp only [abs,max_def] at large ⊢; split_ifs at * <;> linarith
  have row (x : BoolCube n) :
      (∑ y : BoolCube n, ∏ i, |(1+s*cubeVal (x i)*cubeVal (y i))/2|)=|s|^n := by
    rw [← Fintype.prod_sum (fun (i : Fin n) d => |(1+s*cubeVal (x i)*cubeVal d)/2|)]
    simp_rw [mass]; simp
  have unit x : |cubeChi n (univ : Finset (Fin n)) x|=1 := by simp [cubeChi,abs_prod]
  refine ⟨?_,?_,?_⟩
  · intro f; simp [boolNoiseOp_boolNoiseOp,hr]
  · refine ⟨cubeChi n univ, fun _ => true, fun y => (unit y).le, ?_⟩
    rw [boolNoiseOp_cubeChi,abs_mul,unit,abs_pow]; simp
  · rintro _ ⟨g,x,bound,rfl⟩; change |boolNoiseOp s g x| ≤ _
    unfold boolNoiseOp
    calc _ ≤ ∑ y : BoolCube n, |(∏ i, (1+s*cubeVal (x i)*cubeVal (y i))/2)*g y| :=
           abs_sum_le_sum_abs ..
         _ ≤ ∑ y : BoolCube n, ∏ i, |(1+s*cubeVal (x i)*cubeVal (y i))/2| := by
           apply sum_le_sum; intro y _; rw [abs_mul,abs_prod]
           exact (mul_le_mul_of_nonneg_left (bound y)
             (prod_nonneg fun _ _ => abs_nonneg _)).trans_eq
             (mul_one _)
         _ = _ := row x

end BooleanCube
