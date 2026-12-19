/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Analysis
open Finset

/-- **The offsets minimizing weighted absolute loss for a symmetric score.**
Let $I$ be a finite index type with positive weights $w_i$ and real scores $z_i$, and let $e$ be
a permutation of $I$ with $w_{e(i)}=w_i$ and $z_{e(i)}=-z_i$ for every $i$. For an offset $c$
write $L(c)=\sum_i w_i|c+z_i|$ and $Q(c)=\sum_i w_i(c+z_i)^2$; these are weighted sums, and
weighted means when the weights sum to one. Then for every real $b$:
$L(b)=(L(b)+L(-b))/2$ and $Q(b)=(Q(b)+Q(-b))/2$, so both are unchanged when the offset
receives an independent fair sign; $L(b)-L(0)=\sum_i w_i\max(0,|b|-|z_i|)$, which is
nonnegative; and $L(b)=L(0)$ holds exactly when $|b|\le|z_i|$ for every $i$. Hence, when $I$ is
nonempty, the minimizing offsets are those with $|b|\le\min_i|z_i|$; when $I$ is empty, every
offset minimizes $L$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.5(a), p. 134, which asks for preservation of the first
absolute and second moments when the affine offset of a uniform cube linear form is replaced by
an extra signed summand. The full offset-loss identity and the complete interval of minimizers
for a finite symmetric weighted score are proved here. -/
theorem symmetric_absolute_offset_loss {I : Type*} [Fintype I] (w z : I → ℝ)
    (hw : ∀ i, 0 < w i) (e : Equiv.Perm I) (we : ∀ i, w (e i) = w i)
    (ze : ∀ i, z (e i) = -z i) (b : ℝ) :
    let L := fun c : ℝ => ∑ i, w i * |c + z i|
    let Q := fun c : ℝ => ∑ i, w i * (c + z i)^2
    L b = (L b + L (-b)) / 2 ∧
      L b - L 0 = (∑ i, w i * max 0 (|b| - |z i|)) ∧
      0 ≤ L b - L 0 ∧ (L b = L 0 ↔ ∀ i, |b| ≤ |z i|) ∧ Q b = (Q b + Q (-b)) / 2 := by
  classical
  intro L Q
  have swap : L b = ∑ i, w i * |b - z i| := by
    dsimp only [L]; apply Fintype.sum_equiv e; intro i
    rw [we,ze,sub_neg_eq_add]
  have neg : L (-b) = L b := by
    rw [swap]; dsimp only [L]; apply sum_congr rfl; intro i _
    rw [show -b + z i = -(b-z i) by ring, abs_neg]
  have pair (x : ℝ) : |b+x| + |b-x| = 2 * max |b| |x| := by
    rcases le_total 0 b with b0|b0 <;> rcases le_total 0 x with x0|x0 <;>
      simp [b0, x0, abs, max_def] <;> split_ifs <;> linarith
  have twice : 2 * L b = ∑ i, w i * (2 * max |b| |z i|) := by
    calc 2 * L b = L b + (∑ i, w i * |b-z i|) := by rw [← swap]; ring
         _ = _ := by dsimp only [L]; rw [← sum_add_distrib]; simp_rw [← mul_add,pair]
  have split : L b - L 0 = ∑ i, w i * max 0 (|b|-|z i|) := by
    have t : (∑ i, w i * (2 * max |b| |z i|)) =
        2 * (L 0 + ∑ i, w i * max 0 (|b| - |z i|)) := by
      dsimp only [L]; simp only [zero_add, ← sum_add_distrib, mul_sum]; apply sum_congr rfl
      intro i _; rcases le_total |b| |z i| with h|h
      · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]; ring
    linarith only [twice,t]
  have nn i : 0 ≤ w i * max 0 (|b|-|z i|) := mul_nonneg (hw i).le (le_max_left ..)
  have qneg : Q b = Q (-b) := by
    dsimp only [Q]; apply Fintype.sum_equiv e; intro i; rw [we,ze]
    ring
  refine ⟨by rw [neg]; ring, split, split ▸ sum_nonneg (fun i _ => nn i), ?_, by rw [← qneg]; ring⟩
  rw [← sub_eq_zero,split,sum_eq_zero_iff_of_nonneg fun i _ => nn i]
  simp only [mem_univ,true_implies,mul_eq_zero,(hw _).ne',false_or]
  apply forall_congr'; intro i
  exact ⟨fun h => sub_nonpos.mp (h ▸ le_max_right 0 _), fun h => max_eq_left (sub_nonpos.mpr h)⟩

end MathlibExt.Analysis
