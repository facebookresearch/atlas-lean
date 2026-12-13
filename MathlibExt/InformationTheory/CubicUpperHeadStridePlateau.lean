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
# Stride ambiguity of upper-envelope cubic evaluations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, polynomial evaluation codes, p. 139. Vadhan introduces codes built by evaluating
polynomials. This real-valued upper-envelope read and its exact stride plateau are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CubicUpperHeadStridePlateau

/-- **Upper of the leading and lagged cubic evaluations.** The two heads address
$x$ and $x-h$. The instrument transmits one real value, without a head label or
the lower evaluation. The message polynomial is monic and $h$ is positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, polynomial evaluation codes, p. 139. Vadhan discusses encoding via polynomial evaluations.
The two-head upper-symbol rule is defined here. -/
def upper (b c d h x : ℝ) :=
  let f := fun z : ℝ ↦ z^3+b*z^2+c*z+d
  max (f x) (f (x-h))

private def f (b c d x : ℝ) := x^3+b*x^2+c*x+d

private theorem gap (b c d h x : ℝ) : f b c d x-f b c d (x-h)=
    h*(3*(x-(h/2-b/3))^2+(h^2/4+c-b^2/3)) := by dsimp [f]; ring

private theorem tail (b c d h : ℝ) (ph : 0 < h) : ∃ L : ℝ,∀ x,L≤x → upper b c d h x=f b c d x := by
  let k := h^2/4+c-b^2/3; let m := h/2-b/3
  refine ⟨m+1+|k|,?_⟩; intro x hx
  have z : 0≤3*(x-m)^2+k := by
    change m+1+|k|≤x at hx
    nlinarith only [hx,sq_nonneg (x-m-1),neg_abs_le k,abs_nonneg k]
  change max (f b c d x) (f b c d (x-h))=f b c d x; apply max_eq_left; have e := gap b c d h x
  change _=h*(3*(x-m)^2+k) at e; linarith only [e,mul_nonneg ph.le z]

private theorem visible (b c d h H : ℝ) (ph : 0 < h) (low : h ^ 2 / 4 + c - b ^ 2 / 3 < 0)
    (obs : ∀ x, upper b c d h x = upper b c d H x) : h = H := by
  let k := h^2/4+c-b^2/3; let m := h/2-b/3; let t := min 1 (-k/6)
  have pt : 0<t := lt_min zero_lt_one (div_pos (neg_pos.mpr low) (by norm_num))
  have t1 : t≤1 := min_le_left ..; have tk : t≤ -k/6 := min_le_right ..
  have matchAt x (e : 3*(x-m)^2+k<0) : f b c d (x-h)=f b c d (x-H) := by
    have g := gap b c d h x; change _=h*(3*(x-m)^2+k) at g
    have lt : f b c d x<f b c d (x-h) := by linarith only [mul_neg_of_pos_of_neg ph e,g]
    have o := obs x; change max (f b c d x) (f b c d (x-h))=max (f b c d x) (f b c d (x-H)) at o
    rw [max_eq_right lt.le] at o; rcases le_total (f b c d x) (f b c d (x-H)) with l|l
    · simpa only [max_eq_right l] using o
    · rw [max_eq_left l] at o; exact False.elim (lt.ne o.symm)
  have small := mul_nonneg pt.le (sub_nonneg.mpr t1)
  have l := matchAt (m-t) (by nlinarith only [small,tk,pt])
  have o := matchAt m (by
    simpa only [sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_add] using low)
  have r := matchAt (m+t) (by nlinarith only [small,tk,pt])
  dsimp only [f] at l o r; apply mul_right_cancel₀ (pow_ne_zero 2 pt.ne')
  linear_combination -(l+r-2*o)/6

/-- **Every hidden stride above a computable threshold has exactly the same deck.**
Both strides are positive. The upper envelope on real addresses identifies all three message
coefficients. With those fixed, the stride is identifiable when the quadratic gap between the
two heads becomes negative somewhere. Otherwise all and only the strides for which it never
becomes negative yield this same readout, including tangency.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, polynomial evaluation codes, p. 139. Vadhan uses polynomial symbols in evaluation codes.
This classification concerns real cubics with an unlabelled maximum read rather than a code
distance bound. -/
theorem classify (b c d h B C D H : ℝ) (ph : 0 < h) (pH : 0 < H) :
    (∀ x,upper b c d h x=upper B C D H x) ↔ b=B ∧ c=C ∧ d=D ∧
      (h=H ∨ (0≤h^2/4+c-b^2/3 ∧ 0≤H^2/4+c-b^2/3)) := by
  have flat t (pos : 0<t) (above : 0≤t^2/4+c-b^2/3) x : upper b c d t x=f b c d x := by
    apply max_eq_left; have g := gap b c d t x
    have e := mul_nonneg pos.le (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤3)
      (sq_nonneg (x-(t/2-b/3)))) above)
    linarith only [g,e]
  constructor
  · intro obs; obtain ⟨L,l⟩ := tail b c d h ph; obtain ⟨K,k⟩ := tail B C D H pH
    let z := max L K; have e x (p : z≤x) : f b c d x=f B C D x := by
      rw [←l x ((le_max_left ..).trans p),←k x ((le_max_right ..).trans p)]; exact obs x
    have o := e z le_rfl; have n := e (z+1) (by linarith); have v := e (z-1+3) (by linarith)
    dsimp only [f] at o n v
    have eb : b=B := by linear_combination (v-2*n+o)/2
    subst B; have ec : c=C := by linear_combination n-o
    subst C; have ed : d=D := by linear_combination o
    subst D; refine ⟨rfl,rfl,rfl,?_⟩
    by_cases l : h^2/4+c-b^2/3<0
    · exact .inl (visible b c d h H ph l obs)
    · by_cases r : H^2/4+c-b^2/3<0
      · exact .inl (visible b c d H h pH r (fun x ↦ (obs x).symm)).symm
      · exact .inr ⟨le_of_not_gt l,le_of_not_gt r⟩
  · rintro ⟨rfl,rfl,rfl,rfl|⟨l,r⟩⟩
    · intro; rfl
    · intro x; rw [flat h ph l,flat H pH r]

end MathlibExt.InformationTheory.CubicUpperHeadStridePlateau
