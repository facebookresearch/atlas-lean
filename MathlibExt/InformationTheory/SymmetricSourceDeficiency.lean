/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

private lemma row_metric (x y : ℝ) : max |x-y| |x+y|=|x|+|y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    simp only [abs_eq_max_neg,max_def] <;> split_ifs <;> linarith

/-- **Sharp approximation of a binary experiment by a symmetric noisy bit.**
A binary symmetric channel has retention $0<k<1$, meaning its correct-output probability
is $(1+k)/2$. A binary target experiment has two success probabilities $c-d,c+d$.
After arbitrary randomized postprocessing, its smallest worst-row total variation error
is $(|d|-k\min(c,1-c))_+$. Every optimizer preserves the target center $c$ and clips
the desired signed half-difference to the interval $[-k\min(c,1-c),k\min(c,1-c)]$.
In particular the optimal postprocessing rule is unique, even outside the exactly
simulable region.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.7, pp. 646–647 (channel degradation and comparison).
Proved here: the approximate simulation error and the unique minimizing rule.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem symmetric_source_deficiency (k c d : ℝ) (hk : k ∈ Set.Ioo 0 1)
    (h₀ : c - d ∈ Set.Icc (0 : ℝ) 1) (h₁ : c + d ∈ Set.Icc (0 : ℝ) 1) :
    let R := fun u v : ℝ => max |((1+k)*u+(1-k)*v)/2-(c-d)| |((1-k)*u+(1+k)*v)/2-(c+d)|
    let L := k*min c (1-c)
    let b := max (-L) (min d L)
    let x := c-b/k; let y := c+b/k
    let D := max 0 (|d|-L)
    x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1 ∧ R x y=D ∧ ∀ u ∈ Set.Icc (0:ℝ) 1,
      ∀ v ∈ Set.Icc (0:ℝ) 1, D+(1-k)*|(u+v)/2-c| ≤ R u v ∧ (R u v=D ↔ u=x ∧ v=y) := by
  intro R L b x y D
  have cc : 0≤c ∧ c≤1 := by constructor <;> linarith [h₀.1,h₀.2,h₁.1,h₁.2]
  have lp : 0≤L := mul_nonneg hk.1.le (le_min cc.1 (sub_nonneg.mpr cc.2))
  have clip : -L≤b ∧ b≤L := ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have lo : -(min c (1-c))≤b/k :=
    (le_div_iff₀ hk.1).mpr (by dsimp only [L] at clip; linarith only [clip.1])
  have hi : b/k≤min c (1-c) :=
    (div_le_iff₀ hk.1).mpr (by dsimp only [L] at clip; linarith only [clip.2])
  have hx : x ∈ Set.Icc (0:ℝ) 1 := by
    dsimp only [x]; constructor <;>
      linarith only [lo,hi,min_le_left c (1-c),min_le_right c (1-c)]
  have hy : y ∈ Set.Icc (0:ℝ) 1 := by
    dsimp only [y]; constructor <;>
      linarith only [lo,hi,min_le_left c (1-c),min_le_right c (1-c)]
  have form u v : R u v=|(u+v)/2-c|+|k*(v-u)/2-d| := by
    rw [←row_metric]; dsimp only [R]; congr 2 <;> ring
  have clipVal : |b-d|=D := by
    dsimp only [b,D]; simp only [abs_eq_max_neg,min_def,max_def]
    split_ifs <;> linarith
  have value : R x y=D := by
    rw [form]; dsimp only [x,y]
    rw [show (c-b/k+(c+b/k))/2-c=0 by ring,abs_zero,zero_add,
                                show k*((c+b/k)-(c-b/k))/2=b by field_simp [hk.1.ne']; ring,clipVal]
  refine ⟨hx,hy,value,?_⟩; intro u hu v hv
  let a := (u+v)/2; let z := k*(v-u)/2
  have bound : |z| ≤ k*min a (1-a) := by
    dsimp only [z,a]; rw [abs_le]; rw [min_def]; split <;> constructor <;>
      nlinarith only [mul_nonneg hk.1.le hu.1,mul_nonneg hk.1.le hv.1,
        mul_nonneg hk.1.le (sub_nonneg.mpr hu.2),mul_nonneg hk.1.le (sub_nonneg.mpr hv.2)]
  have lip : min a (1-a) ≤ min c (1-c)+|a-c| := by
    simp only [min_def,abs_eq_max_neg,max_def]; split_ifs <;> linarith
  have tri : |d|≤|z-d|+|z| := by
    simpa only [abs_sub_comm z d,sub_add_cancel] using abs_add_le (d-z) z
  have gap : D+(1-k)*|a-c|≤R u v := by
    rw [form]; change _≤|a-c|+|z-d|; dsimp only [D,L]; rw [max_def]; split <;>
      nlinarith only [tri,bound,mul_le_mul_of_nonneg_left lip hk.1.le,abs_nonneg (z-d),
        mul_nonneg hk.1.le (abs_nonneg (a-c))]
  refine ⟨gap,⟨?_,?_⟩⟩
  · intro eq; rw [eq] at gap
    have z0 : (1-k)*|a-c|=0 := le_antisymm (by linarith only [gap])
      (mul_nonneg (sub_pos.mpr hk.2).le (abs_nonneg _))
    have ac := sub_eq_zero.mp
      (abs_eq_zero.mp ((mul_eq_zero.mp z0).resolve_left (sub_pos.mpr hk.2).ne'))
    rw [form] at eq; change |a-c|+|z-d|=D at eq; rw [ac,sub_self,abs_zero,zero_add] at eq
    rw [ac] at bound; change |z|≤L at bound
    have zb : z=b := by
      rw [abs_le] at bound; dsimp only [D,b] at eq ⊢
      simp only [abs_eq_max_neg,min_def,max_def] at eq ⊢; split_ifs at * <;> linarith
    dsimp only [a] at ac; dsimp only [z] at zb
    constructor <;> dsimp [x,y] <;> field_simp [hk.1.ne'] <;>
      nlinarith only [zb,congrArg (fun v : ℝ => k*v) ac]
  · rintro ⟨rfl,rfl⟩; exact value

end InformationTheory
