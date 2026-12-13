/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Positive mode readouts across a shared random skip

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan diagonalizes symmetric walk matrices. The inverse for a shared
skip gate from quenched mean and dispersion is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.QuenchedSkipModeCalibration

/-- **Mean and variance of a mode multiplier across independent skip-gate draws.**
A mode of multiplier $x$ receives $x^2$ with probability $p$ and $x$ otherwise.
The variance is across draws of the gate, not the variance of a trajectory after
averaging the two kernels. Both coordinates are observed without a scale factor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan resolves a symmetric walk matrix into eigenmodes. The shared
random choice of one or two ticks and its two readouts are defined here. -/
def readout (p x : ℝ) := (x-p*(x*(1-x)),p*(1-p)*(x*(1-x))^2)

/-- **Two distinct positive modes determine a common unlabelled skip probability.**
All latent multipliers and the second gate probability lie strictly between zero
and one; no prior bound on the reference gate parameter is needed.
Matching mean and variance for every mode identifies both the gate
and all multipliers if two reference multipliers differ. The explicit single-mode
fits at the end have different positive multipliers and interior probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.3, Theorem 2.54, p. 39. Vadhan presents the spectral description of symmetric matrices. The
shared-gate calibration and one-mode ambiguity statement are derived here. -/
theorem identify {I : Type*} (p q : ℝ) (x y : I → ℝ) (i j : I) (diff : x i ≠ x j)
    (pq : q ∈ Set.Ioo (0 : ℝ) 1)
    (pos : ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1 ∧ y k ∈ Set.Ioo (0 : ℝ) 1) :
    ((∀ k,readout p (x k)=readout q (y k)) ↔ p=q ∧ x=y) ∧
      readout (4/39) (1/2)=readout (45/52) (2/3) := by
  refine ⟨⟨?_,?_⟩,by norm_num [readout]⟩
  · intro obs; let f := fun t : ℝ ↦ t*(1-t)
    have fx k : 0<f (x k) := mul_pos (pos k).1.1 (sub_pos.mpr (pos k).1.2)
    have fy k : 0<f (y k) := mul_pos (pos k).2.1 (sub_pos.mpr (pos k).2.2)
    let h := f (y i)/f (x i)
    have rel k : f (y k)=h*f (x k) := by
      have v k : p*(1-p)*f (x k)^2=q*(1-q)*f (y k)^2 := congrArg Prod.snd (obs k)
      have cancel : q*(1-q)≠0 := (mul_pos pq.1 (sub_pos.mpr pq.2)).ne'
      have sq : (f (y k)*f (x i))^2=(f (y i)*f (x k))^2 := by
        apply mul_left_cancel₀ cancel; linear_combination f (x k)^2*v i-f (x i)^2*v k
      have z := (pow_left_inj₀ (mul_pos (fy k) (fx i)).le (mul_pos (fy i) (fx k)).le
        (by decide : 2≠0)).mp sq
      dsimp only [h]; rw [div_mul_eq_mul_div]; exact (eq_div_iff (fx i).ne').mpr z
    let a := q*h-p; let b := a+1-h
    have move k : y k=x k+a*f (x k) := by
      have m : x k-p*f (x k)=y k-q*f (y k) := congrArg Prod.fst (obs k)
      rw [rel] at m; dsimp only [a]; linarith only [m]
    have chord k : a*(y k+x k)=b := by
      apply mul_right_cancel₀ (fx k).ne'
      have z := rel k; change y k*(1-y k)=h*f (x k) at z
      have s : x k*(1-x k)=f (x k) := rfl
      dsimp only [b]; linear_combination -(y k+x k)*(move k)-z+s+(move k)
    have zero : a=0 := by
      by_contra ne
      have eq := mul_left_cancel₀ ne ((chord i).trans (chord j).symm)
      rw [move i,move j] at eq; dsimp only [f] at eq
      have prod : (2+a*(1-x i-x j))*(x i-x j)=0 := by linear_combination eq
      have bad := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr diff)
      have m := move i; dsimp only [f] at m; let d := 1-x i-x j
      have l : y i*d= -x i*(1-x i+x j) := by
        dsimp only [d]; linear_combination (1-x i-x j)*m+x i*(1-x i)*bad
      have r : (1-y i)*d=(1-x i)*(1+x i-x j) := by dsimp only [d] at *; linear_combination -l
      have plus : 0<1-x i+x j := by linarith only [(pos i).1.2,(pos j).1.1]
      have plus' : 0<1+x i-x j := by linarith only [(pos i).1.1,(pos j).1.2]
      have neg : d<0 := neg_of_mul_neg_right (l.trans_lt (mul_neg_of_neg_of_pos
        (neg_lt_zero.mpr (pos i).1.1) plus)) (pos i).2.1.le
      exact (mul_neg_of_pos_of_neg (sub_pos.mpr (pos i).2.2) neg).not_gt
        (r.trans_gt (mul_pos (sub_pos.mpr (pos i).1.2) plus'))
    have xy : x=y := funext (fun k ↦ by simpa only [zero,zero_mul,add_zero] using (move k).symm)
    subst y; have h1 : h=1 := div_self (fx i).ne'; dsimp only [a] at zero
    rw [h1,mul_one] at zero; exact ⟨(sub_eq_zero.mp zero).symm,rfl⟩
  · rintro ⟨rfl,rfl⟩ _; rfl

end MathlibExt.Probability.QuenchedSkipModeCalibration
