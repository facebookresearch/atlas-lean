/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-!
# Edge current from two lazy squares

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses a transition matrix for a directed walk.
Recovery of one-step current from noisy two-step lazy observations is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.LazySquareCurrentError
open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Weighted current across one ordered pair.** Subtract the reverse edge flow from
the forward flow, weighting each direction by its own starting mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes directed transitions by a matrix. This
signed edge observation is defined here. -/
def current (w : I → ℝ) (P : Matrix I I ℝ) (i j : I) := w i*P i j-w j*P j i

/-- **Two-step current with independent laziness.** At each step follow the transition
matrix with probability $t$ and otherwise keep the current site. Report the signed
current across the named pair after both steps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan composes directed walk transitions. The
lazy-square current reading is defined here. -/
def readout (w : I → ℝ) (P : Matrix I I ℝ) (i j : I) (t : ℝ) :=
  current w (((1-t) • (1 : Matrix I I ℝ)+t • P)^2) i j

/-- **Two lazy-square currents give one-step current with a sharp error bound.**
Let $0<a<b\le 1$ be two step probabilities on a finite state set. Multiply the first reading by
$b^2$, subtract $a^2$ times the second reading, then divide by $2ab(b-a)$. This recovers the
one-step current. Under separate absolute error budgets $u,v$ at the two settings, the largest
possible absolute error of that reconstruction is exactly $(b^2u+a^2v)/(2ab(b-a))$. No
invertibility or detailed balance is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan treats directed walk powers. The laziness
inversion and sharp two-reading error are derived here. -/
theorem recover (w : I → ℝ) (P : Matrix I I ℝ) (i j : I) (a b u v : ℝ)
    (ha : 0 < a) (ab : a < b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    let den := 2*a*b*(b-a)
    let recov := fun x y : ℝ ↦ (b^2*x-a^2*y)/den
    let x := readout w P i j a; let y := readout w P i j b
    recov x y=current w P i j ∧ IsGreatest {z : ℝ | ∃ e f : ℝ, |e|≤u ∧ |f|≤v ∧
      z=|recov (x+e) (y+f)-current w P i j|} ((b^2*u+a^2*v)/den) := by
  intro den recov x y
  have pos : 0<den := by dsimp [den]; positivity [sub_pos.mpr ab,ha.trans ab]
  have expansion (t : ℝ) : ((1-t) • (1 : Matrix I I ℝ)+t • P)^2=
      ((1-t)*(1-t)) • 1+(2*t*(1-t)) • P+(t*t) • (P*P) := by
    simp only [pow_two,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
      smul_smul]; rw [show 2*t*(1-t)=(1-t)*t+t*(1-t) by ring,add_smul]; abel
  have formula t : readout w P i j t=2*t*(1-t)*current w P i j+t^2*current w (P*P) i j := by
    simp only [readout,expansion,current,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    by_cases e : i=j
    · subst j; ring
    · simp [e,Ne.symm e]; ring
  have exact' : recov x y=current w P i j := by
    dsimp only [recov,x,y]; apply (div_eq_iff pos.ne').mpr; rw [formula,formula]; dsimp [den]; ring
  have err (e f : ℝ) : recov (x+e) (y+f)-current w P i j=(b^2*e-a^2*f)/den := by
    rw [← exact']; dsimp only [recov]; ring
  refine ⟨exact',⟨⟨u,-v,by simp [abs_of_nonneg hu],by simp [abs_of_nonneg hv],?_⟩,?_⟩⟩
  · rw [err,mul_neg,sub_neg_eq_add]; rw [abs_of_nonneg (div_nonneg (by positivity) pos.le)]
  · rintro z ⟨e,f,he,hf,rfl⟩; rw [err,abs_div,abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    calc |b^2*e-a^2*f| ≤ |b^2*e|+|a^2*f| := abs_sub _ _
         _ ≤ _ := by rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg b),abs_of_nonneg (sq_nonneg a)]
                     gcongr

end MathlibExt.Probability.LazySquareCurrentError
