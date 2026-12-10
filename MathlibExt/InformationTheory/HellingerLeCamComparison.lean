/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

namespace InformationTheory

open Real Finset

private lemma term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let h := (√a - √b)^2; let l := (a-b)^2 / (2*(a+b))
    h/2 ≤ l ∧ l ≤ h ∧ (l = h/2 ↔ a=b ∨ a=0 ∨ b=0) ∧ (l=h ↔ a=b) := by
  intro h l
  by_cases eq : a+b = 0
  · have a0 : a = 0 := by linarith
    have b0 : b = 0 := by linarith
    simp [h,l,a0,b0]
  have pos := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm eq)
  have h0 : 0 ≤ h := sq_nonneg _
  have identity : 2*(a+b)*l = h*(√a+√b)^2 := by
    dsimp [l,h]; rw [mul_div_cancel₀ _ (mul_pos (by norm_num) pos).ne',← mul_pow]
    congr 1; nlinarith [sq_sqrt ha,sq_sqrt hb]
  have hz : h = 0 ↔ a = b := by simp [h,sub_eq_zero,sqrt_inj ha hb]
  have low : 2*(a+b)*(l-h/2) = h*(2*√a*√b) := by
    linear_combination identity + h*(sq_sqrt ha) + h*(sq_sqrt hb)
  have high : 2*(a+b)*(h-l) = h*h := by
    have br : 2*(a+b) - (√a+√b)^2 = h := by dsimp [h]; nlinarith [sq_sqrt ha,sq_sqrt hb]
    linear_combination h*br - identity
  have lo : 0 ≤ h*(2*√a*√b) := mul_nonneg h0 (by positivity)
  have den : 0 < 2*(a+b) := by positivity
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (low.symm ▸ lo) den),
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (high.symm ▸ mul_self_nonneg h) den),?_,?_⟩
  · have zz : l-h/2 = 0 ↔ (2*(a+b))*(l-h/2) = 0 := by simp [den.ne']
    rw [← sub_eq_zero,zz,low]; simp [hz,sqrt_eq_zero ha,sqrt_eq_zero hb]
  · have zz : h-l = 0 ↔ (2*(a+b))*(h-l) = 0 := by simp [den.ne']
    rw [eq_comm,← sub_eq_zero,zz,high,mul_self_eq_zero,hz]

/-- **Comparing Hellinger and Le Cam divergences.** For two laws on a finite alphabet write
$H^2=\sum_i(\sqrt{p_i}-\sqrt{q_i})^2$ and $L=\frac12\sum_i (p_i-q_i)^2/(p_i+q_i)$, with
a common zero contributing zero. Then $H^2/2\le L\le H^2$. At the lower bound the two
masses agree wherever both are positive; at the upper bound the laws coincide. Both equality
conditions are equivalences. No normalization is needed for these sums of nonnegative masses.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.6, (7.35), p. 133. The book gives the two inequalities for probability
laws. Their finite-coordinate form and the endpoint equality conditions are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hellinger_lecam_comparison {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    let h := fun i => (√(p i)-√(q i))^2
    let l := fun i => (p i-q i)^2/(2*(p i+q i))
    (∑ i, h i)/2 ≤ ∑ i, l i ∧ (∑ i, l i) ≤ ∑ i, h i ∧
      ((∑ i, l i) = (∑ i, h i)/2 ↔ ∀ i, p i=q i ∨ p i=0 ∨ q i=0) ∧
      ((∑ i, l i) = (∑ i, h i) ↔ p=q) := by
  intro h l; have t i := term (hp i) (hq i)
  rw [Finset.sum_div]; refine ⟨sum_le_sum fun i _ => (t i).1,sum_le_sum fun i _ => (t i).2.1,?_,?_⟩
  · rw [eq_comm,sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => (t i).1)]; simp [eq_comm,(t _).2.2.1]
  · rw [sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => (t i).2.1),funext_iff]; simp [(t _).2.2.2]

end InformationTheory
