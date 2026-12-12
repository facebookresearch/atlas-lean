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

/-- **Three orders of length weighting separate a common background from the active profile.**
An unweighted histogram has active masses $w_i>0$ at known positive lengths $l_i$, plus an
unknown background $b_i$ that is unchanged in two further histograms. The active contributions
there are $w_i s l_i$ and $w_i t l_i^2$, with unknown positive normalizers. Assume $t<s^2$,
as for reciprocal first and second length moments of a nonconstant law. If at least three
lengths differ pairwise, agreement of all three histograms forces identical normalizers,
active masses and backgrounds. This includes a bin at the mean length, where first-order
weighting alone produces no change.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, equation (2.3), p. 21, gives the change-of-measure identity.
Proved here: joint separation of the weighting constants and two hidden profiles.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_order_length_biased_background {ι : Type*} (l w b W B : ι → ℝ)
    (s t S T : ℝ) (lp : ∀ i, 0 < l i) (wp : ∀ i, 0 < w i) (sep : t < s ^ 2)
    (i j k : ι) (ij : l i ≠ l j) (ik : l i ≠ l k) (jk : l j ≠ l k) :
    (∀ z,w z+b z=W z+B z ∧ w z*s*l z+b z=W z*S*l z+B z ∧
      w z*t*(l z)^2+b z=W z*T*(l z)^2+B z) ↔ s=S ∧ t=T ∧ w=W ∧ b=B := by
  constructor
  · intro h; have linear z : w z*(s*l z-1)=W z*(S*l z-1) := by
      linarith only [(h z).1,(h z).2.1]
    have quad z : w z*(t*(l z)^2-1)=W z*(T*(l z)^2-1) := by
      linarith only [(h z).1,(h z).2.2]
    let A := s*T-t*S; let D := t-T; let E := S-s
    have root z : A*(l z)^2+D*l z+E=0 := by
      apply (mul_left_cancel₀ (mul_pos (wp z) (lp z)).ne'); dsimp only [A,D,E]
      linear_combination (T*(l z)^2-1)*linear z-(S*l z-1)*quad z
    have sec x y (ne : l x≠l y) : A*(l x+l y)+D=0 := by
      apply (mul_right_cancel₀ (sub_ne_zero.mpr ne)); linear_combination root x-root y
    have az : A=0 := by
      apply (mul_right_cancel₀ (sub_ne_zero.mpr jk)); linear_combination sec i j ij-sec i k ik
    have d := sec i j ij; rw [az,zero_mul,zero_add] at d
    have e := root i; rw [az,d] at e; simp only [zero_mul,zero_add] at e
    have ts := sub_eq_zero.mp d; have ss := (sub_eq_zero.mp e).symm
    subst S; subst T
    have same z : w z=W z := by
      by_cases a : s*l z-1=0
      · have n : t*(l z)^2-1≠0 := by
          intro f; have g := congrArg (fun v : ℝ => v^2) (sub_eq_zero.mp a)
          have pos := mul_pos (sub_pos.mpr sep) (sq_pos_of_pos (lp z)); nlinarith only [pos,f,g]
        exact mul_right_cancel₀ n (quad z)
      · exact mul_right_cancel₀ a (linear z)
    refine ⟨rfl,rfl,funext same,funext ?_⟩; intro z
    have v := (h z).1; rw [same] at v; linarith only [v]
  · rintro ⟨rfl,rfl,rfl,rfl⟩ z; exact ⟨rfl,rfl,rfl⟩

end InformationTheory
