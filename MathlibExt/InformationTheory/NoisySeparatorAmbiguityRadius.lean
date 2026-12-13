/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace InformationTheory

/-- **A calibration ceiling can close the ambiguity threshold of a noisy Gaussian triple.**
Keep the positive off-diagonal covariances fixed, written $l_i l_j$ for positive loadings.
Every positive off-diagonal triple on three sites has this representation. Subtract the same
unknown nonnegative measurement variance from each diagonal. A proposed middle must satisfy
the Gaussian separator equation and have positive conditional variances at both ends. Order
the nominal residuals $s_i=v_i-l_i^2$ so that $0\le s_0<s_1\le s_2$. Allow each measured
diagonal to move by at most $e$, and bound the common noise by $T\ge s_0$. A rival needs
$2e>s_1-s_0$ and $e\ge s_1-T$, and these conditions suffice. The first bound is open and
the second closed: lowering the calibration ceiling can change whether the first ambiguous
error radius is attained.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.28, p. 180, asks for a Gaussian Markov triple criterion.
Proved here: the sharp diagonal-error radius when common noise and the middle are both unknown.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem noisy_separator_ambiguity_radius (l v : Fin 3 → ℝ) (pos : ∀ i, 0 < l i)
    (e T : ℝ) (ep : 0 ≤ e) :
    let s := fun i => v i-(l i)^2
    let fit := fun (w : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) => 0≤t ∧
      (w i-t)*(l (i+1)*l (i+2))=(l i*l (i+1))*(l i*l (i+2)) ∧
      ∀ j,j≠i → (l j*l i)^2<(w j-t)*(w i-t)
    0≤s 0 → s 0≤T → s 0<s 1 → s 1≤s 2 →
      ((∃ w : Fin 3 → ℝ,(∀ j,|w j-v j|≤e) ∧ ∃ i : Fin 3,i≠0 ∧ ∃ t≤T,fit w i t) ↔
        s 1-s 0<2*e ∧ s 1-T≤e) := by
  intro s fit non cap gap ord
  have pin w i t : fit w i t ↔ 0≤t ∧ w i-(l i)^2=t ∧ ∀ j,j≠i → t<w j-(l j)^2 := by
    constructor
    · rintro ⟨tp,eq,all⟩; have base : w i-t=(l i)^2 := by
        apply mul_right_cancel₀ (mul_pos (pos (i+1)) (pos (i+2))).ne'; linear_combination eq
      refine ⟨tp,by linarith only [base],?_⟩; intro j ne; have h := all j ne; rw [base] at h
      by_contra! no; nlinarith only [h,mul_le_mul_of_nonneg_right no (sq_nonneg (l i))]
    · rintro ⟨tp,eq,all⟩; have v : w i-t=(l i)^2 := by linarith only [eq]
      refine ⟨tp,by rw [v]; ring,?_⟩; intro j ne; rw [v]
      nlinarith only [mul_lt_mul_of_pos_right (all j ne) (sq_pos_of_pos (pos i))]
  constructor
  · rintro ⟨w,ok,i,ne,t,cal,hit⟩; obtain ⟨_,eq,other⟩ := (pin w i t).mp hit
    have low : s 1≤s i := by fin_cases i <;> first | exact (ne rfl).elim | exact le_rfl | exact ord
    have z := other 0 (Ne.symm ne); dsimp only [s] at low ⊢
    constructor <;> linarith only [low,z,eq,(abs_le.mp (ok i)).1,(abs_le.mp (ok 0)).2,cal]
  · rintro ⟨enough,cal⟩; let d := (s 1+s 0)/2; let t := min T d
    have td : t≤d := min_le_right ..; have tc : t≤T := min_le_left ..
    have tp : 0≤t := le_min (non.trans cap) (by dsimp only [d]; linarith only [non,gap])
    have err : s 1-e≤t := le_min (by linarith only [cal])
      (by dsimp only [d]; linarith only [enough])
    let w := (![v 0+e,(l 1)^2+t,v 2] : Fin 3 → ℝ)
    refine ⟨w,?_,1,by decide,t,tc,(pin w 1 t).mpr ⟨tp,?_,?_⟩⟩
    · intro j; fin_cases j <;> dsimp [w] <;> apply abs_le.mpr <;> constructor
      all_goals dsimp only [d,s] at err td gap ⊢; linarith only [ep,err,td,gap]
    · change (l 1)^2+t-(l 1)^2=t; ring
    · intro j ne; fin_cases j
      · change t<v 0+e-(l 0)^2; dsimp only [d,s] at td enough ⊢; linarith only [td,enough]
      · exact (ne rfl).elim
      · change t<s 2; dsimp only [d] at td; linarith only [ord,td,gap]

end InformationTheory
