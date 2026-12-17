/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Threshold weights for least worst-case squared error under bounded local bias.**
Consider nonnegative weights on finitely many observations summing to one. Observation $i$ may have
mean offset at most $d_i$ in absolute value, and independent centered errors have common variance
$v>0$.
This includes pointwise averaging of a Lipschitz signal when $d_i$ is the Lipschitz constant
times distance to the target. The worst squared bias is attained by taking all offsets at
their upper bounds. If $t$ solves $\sum_i d_i(t-d_i)_+=v$, the unique optimal weights are
proportional to $(t-d_i)_+$. The worst-case mean squared error is then $vt/\sum_i(t-d_i)_+$.
The result is conditional on the scalar threshold equation, not an assertion of its solvability.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.11(a), p. 665, asks for the minimax risk of a common mean
under a variance bound. The bounded-offset linear problem and its optimal weights are derived
here; the restriction to normalized nonnegative linear estimates is essential to this statement.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem lipschitz_threshold_weights {X : Type*} [Fintype X] (d : X → ℝ)
    (hd : ∀ i, 0 ≤ d i) (v t : ℝ) (hv : 0 < v) (ht : ∑ i, d i * max (t - d i) 0 = v)
    (hz : 0 < ∑ i, max (t - d i) 0) :
    let Z := ∑ i, max (t - d i) 0
    let u := fun i => max (t - d i) 0 / Z
    let R := fun w : X → ℝ => (∑ i, w i * d i)^2 + v * ∑ i, (w i)^2
    (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧ R u = v*t/Z ∧
      ∀ w : X → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        IsGreatest {z | ∃ e : X → ℝ, (∀ i, |e i| ≤ d i) ∧
          (∑ i, w i * e i)^2 + v * (∑ i, (w i)^2) = z} (R w) ∧
          R u ≤ R w ∧ (R w = R u ↔ w = u) := by
  intro Z u R
  have zne : Z ≠ 0 := hz.ne'
  have pos i : 0 ≤ u i := div_nonneg (le_max_right _ _) hz.le
  have norm : ∑ i, u i = 1 := by dsimp only [u]; rw [←sum_div]; exact div_self zne
  let A := fun w : X → ℝ => ∑ i, w i*d i
  have bias : A u = v/Z := by
    dsimp only [A,u]; rw [←ht]; simp only [sum_div]
    exact sum_congr rfl fun i _ => by ring
  have grad i : v*t/Z ≤ A u*d i+v*u i := by
    rw [bias]; dsimp only [u]; have e := le_max_left (t-d i) 0
    calc
      v*t/Z ≤ v*(d i+max (t-d i) 0)/Z := by gcongr; linarith only [e]
      _ = _ := by ring
  have gradU i : u i*(A u*d i+v*u i) = u i*(v*t/Z) := by
    by_cases h : d i ≤ t
    · dsimp only [u]; rw [bias,max_eq_left (sub_nonneg.mpr h)]; ring
    · have zero : u i = 0 := by simp [u,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
      rw [zero,zero_mul,zero_mul]
  have weighted (w : X → ℝ) : (∑ i, w i*(A u*d i+v*u i)) =
      A u*A w + v*∑ i, w i*u i := by
    dsimp only [A]; simp_rw [mul_add, mul_left_comm (w _), sum_add_distrib, ←mul_sum]
  have baseR : R u = v*t/Z := by
    have s := weighted u; simp_rw [gradU] at s; rw [←sum_mul,norm,one_mul] at s
    dsimp only [R]; change (A u)^2 + _ = _; simpa only [sq] using s.symm
  refine ⟨pos,norm,baseR,?_⟩; intro w hw hsum
  constructor
  · refine ⟨⟨d,fun i => (abs_of_nonneg (hd i)).le,rfl⟩,?_⟩
    rintro _ ⟨e,he,rfl⟩
    have b : |∑ i, w i*e i| ≤ A w := calc
      _ ≤ ∑ i, |w i*e i| := abs_sum_le_sum_abs _ _
      _ ≤ _ := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (hw i)]; exact mul_le_mul_of_nonneg_left (he i) (hw i)
    have bs := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at bs; exact add_le_add_left bs _
  · have g : v*t/Z ≤ A u*A w + v*∑ i, w i*u i := by
      rw [←weighted]
      have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (grad i) (hw i))
      simpa only [←sum_mul,hsum,one_mul] using h
    have rem : (∑ i, (w i-u i)^2) = ∑ i, (w i)^2 - 2*(∑ i, w i*u i) + ∑ i, (u i)^2 := by
      simp_rw [sub_sq, sum_add_distrib,sum_sub_distrib,mul_assoc,←mul_sum]
    have extra : R u + v*(∑ i, (w i-u i)^2) ≤ R w := by
      change A u ^ 2 + _ + _ ≤ A w ^ 2 + _
      change A u ^ 2 + v*(∑ i, (u i)^2) = _ at baseR
      rw [rem]; nlinarith only [g,baseR,sq_nonneg (A u-A w)]
    have sn : 0 ≤ ∑ i, (w i-u i)^2 := sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by linarith only [extra,mul_nonneg hv.le sn], ⟨?_,fun h => by rw [h]⟩⟩
    intro eq
    have hzero : ∑ i, (w i-u i)^2 = 0 := by nlinarith only [extra,eq,sn,hv]
    funext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i-u i))).mp hzero i (mem_univ _)))

end InformationTheory
