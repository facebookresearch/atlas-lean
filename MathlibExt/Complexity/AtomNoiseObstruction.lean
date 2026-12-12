/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real
open scoped BigOperators

/-- **A single atom limits how much correlation a norm-contracting test can retain.**
On a finite probability alphabet, choose a symbol of mass $0<\lambda\le1/2$ and let $f$
indicate that symbol. For finite $q\ge2$, its $q$-norm divided by its quadratic norm is
$\lambda^{1/q-1/2}$. If keeping the input with probability $r$ and redrawing otherwise
contracts every score from $L^2$ to $L^q$, then $r\le\lambda^{1/2-1/q}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.30, p. 321, which asks for the indicator norm ratio and the
obstruction for Corollary 10.20. The finite real-exponent and nonnegative retention formulation
with its pointwise one-atom estimate is proved here. -/
theorem atom_noise_obstruction {A : Type*} [Fintype A] [DecidableEq A]
    (w : {d : A → ℝ // (∑ a, d a) = 1}) (pos : ∀ a, 0 ≤ w.val a) (o : A)
    (mass : w.val o ∈ Set.Ioc (0 : ℝ) (1 / 2)) (q : ℝ) (hq : 2 ≤ q) (r : Set.Icc (0 : ℝ) 1) :
    let l := w.val o
    let N := fun (p : ℝ) (f : A → ℝ) => (∑ a, w.val a*|f a|^p)^(1/p)
    let f := fun a => if a=o then (1 : ℝ) else 0
    let T := fun (g : A → ℝ) a => (r:ℝ)*g a+(1-r)*∑ b,w.val b*g b
    N q f / N 2 f = l^(1/q-1/2) ∧
      ((∀ g, N q (T g) ≤ N 2 g) → (r : ℝ) ≤ l^(1/2-1/q)) := by
  classical
  intro l N f T; have lp : 0<l := mass.1; have qp : 0<q := by linarith
  have nrm (p : ℝ) (pp : 0<p) : N p f=l^(1/p) := by
    dsimp only [N]; congr 1; rw [sum_eq_single o]
    · simp [f,l]
    · intro a _ h; simp [f,h,zero_rpow pp.ne']
    · simp
  rw [nrm q qp,nrm 2 two_pos, ← rpow_sub lp]; refine ⟨rfl,?_⟩
  intro hb; have H := hb f; rw [nrm 2 two_pos] at H
  have mean : (∑ b,w.val b*f b)=l := by simp [f,l,mul_ite]
  have keep : (r:ℝ)≤T f o := by
    dsimp only [T]; rw [mean]; simpa only [f,ite_true,mul_one,le_add_iff_nonneg_right] using
      mul_nonneg (sub_nonneg.mpr r.property.2) lp.le
  have small : l*(r:ℝ)^q ≤ ∑ a,w.val a*|T f a|^q := by
    apply le_trans _ (single_le_sum (f := fun a => w.val a*|T f a|^q)
      (fun a _ => mul_nonneg (pos a) (rpow_nonneg (abs_nonneg _) _)) (mem_univ o))
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow r.property.1 (keep.trans (le_abs_self _)) qp.le) lp.le
  have E := (rpow_le_rpow (mul_nonneg lp.le (rpow_nonneg r.property.1 _)) small
    (one_div_pos.mpr qp).le).trans H
  rw [mul_rpow lp.le (rpow_nonneg r.property.1 _),one_div,rpow_rpow_inv r.property.1 qp.ne'] at E
  rw [rpow_sub lp]; apply (le_div_iff₀ (rpow_pos_of_pos lp _)).mpr
  simpa only [one_div,mul_comm (r:ℝ)] using E

end MathlibExt.Complexity
