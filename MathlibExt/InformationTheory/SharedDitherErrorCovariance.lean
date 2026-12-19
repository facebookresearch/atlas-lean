/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open MeasureTheory intervalIntegral

private lemma dither_arc (a b k : ℝ) : (∫ u in a..b, (1/2-u)*(1/2-u+k)) =
    (b^3/3-(1+k)*b^2/2+(1/4+k/2)*b) - (a^3/3-(1+k)*a^2/2+(1/4+k/2)*a) := by
  let F := fun u : ℝ => u^3/3-(1+k)*u^2/2+(1/4+k/2)*u
  have der u : HasDerivAt F ((1/2-u)*(1/2-u+k)) u := by
    dsimp only [F]; convert (((((hasDerivAt_id u).pow 3).div_const 3).sub
      ((((hasDerivAt_id u).pow 2).const_mul (1+k)).div_const 2)).add
      ((hasDerivAt_id u).const_mul (1/4+k/2))) using 1
    · funext y; rfl
    · dsimp; ring
  exact integral_eq_sub_of_hasDerivAt (fun x _ => der x)
    ((by fun_prop : Continuous fun u : ℝ => (1/2-u)*(1/2-u+k)).intervalIntegrable ..)

/-- **Shared subtractive dither: exact covariance and two-reading average distortion.**
Let $u$ be uniform on $[0,1]$. The centered unit-step rounding error is $e(u)=1/2-u$.
A second input differing by fractional step $r\in[0,1]$ has error $e(u+r)$ with wraparound.
The individual error means vanish and both second moments are $1/12$. Their covariance is
$1/12-r(1-r)/2$ and the mean squared error of their average is $1/12-r(1-r)/4$.
Thus the errors need not be independent, and the unique minimizing offset is half a step.
The integrals over the two arcs below implement the wrap at $u=1-r$; endpoints have zero mass.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §24.1.1, pp. 477–478 (scalar uniform quantization).
Proved here: the shared-phase covariance and average distortion.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_dither_error_covariance (r : ℝ) :
    let e := fun u : ℝ => 1/2-u
    let E := fun F : ℝ → ℝ → ℝ => (∫ u in (0:ℝ)..(1-r), F (e u) (e u-r)) +
      ∫ u in (1-r)..1, F (e u) (e u+1-r)
    E (fun x _ => x) = 0 ∧ E (fun _ y => y) = 0 ∧ E (fun x _ => x^2) = 1/12 ∧
      E (fun _ y => y^2) = 1/12 ∧ E (fun x y => x*y) = 1/12-r*(1-r)/2 ∧
      E (fun x y => ((x+y)/2)^2) = 1/12-r*(1-r)/4 ∧
      (1/48 ≤ E (fun x y => ((x+y)/2)^2)) ∧
      (E (fun x y => ((x+y)/2)^2) = 1/48 ↔ r=1/2) := by
  intro e E
  have arc (a b z : ℝ) : (∫ u in a..b, e u+z) = (b-a)*(1/2+z)-(b^2-a^2)/2 := by
    have pt u : e u+z = (1/2+z)-u := by dsimp only [e]; ring
    simp_rw [pt]; rw [intervalIntegral.integral_sub (f:=fun _ : ℝ => 1/2+z) (g:=fun u : ℝ => u)
      intervalIntegrable_const (continuous_id.intervalIntegrable ..),
      intervalIntegral.integral_const, integral_id]; simp [smul_eq_mul]
  have quad (a b z : ℝ) : (∫ u in a..b, (e u+z)^2) =
      (b^3/3-(1+2*z)*b^2/2+(1/4+z)*b) - (a^3/3-(1+2*z)*a^2/2+(1/4+z)*a)+(b-a)*z^2 := by
    have pt u : (e u+z)^2 = (1/2-u)*(1/2-u+2*z)+z^2 := by dsimp [e]; ring
    simp_rw [pt]; rw [intervalIntegral.integral_add ((by fun_prop : Continuous
      (fun u : ℝ => (1/2-u)*(1/2-u+2*z))).intervalIntegrable ..) intervalIntegrable_const]
    rw [dither_arc,intervalIntegral.integral_const]; simp [smul_eq_mul]
  have first : E (fun x _ => x)=0 := by
    dsimp only [E]; have h := arc 0 (1-r) 0; have k := arc (1-r) 1 0
    simp only [add_zero] at h k; rw [h,k]; ring
  have avg : E (fun x y => ((x+y)/2)^2) = 1/12-r*(1-r)/4 := by
    dsimp only [E]; simp_rw [show ∀ x : ℝ, (x+(x-r))/2 = x+(-r/2) by intro; ring,
      show ∀ x : ℝ, (x+(x+1-r))/2 = x+((1-r)/2) by intro; ring]; rw [quad,quad]; ring
  refine ⟨first,?_,?_,?_,?_,avg,?_,?_⟩
  · dsimp only [E]; simp_rw [sub_eq_add_neg,add_assoc]; rw [arc,arc]; ring
  · dsimp only [E]; have h := quad 0 (1-r) 0; have k := quad (1-r) 1 0
    simp only [add_zero] at h k; rw [h,k]; ring
  · dsimp only [E]; simp_rw [sub_eq_add_neg,add_assoc]; rw [quad,quad]; ring
  · dsimp only [E,e]; simp_rw [sub_eq_add_neg (1/2-_) r,add_sub_assoc (1/2-_) 1 r]
    rw [dither_arc,dither_arc]; ring
  · rw [avg]; nlinarith only [sq_nonneg (r-1/2)]
  · rw [avg]; constructor <;> intro h
    · nlinarith only [h,sq_nonneg (r-1/2)]
    · rw [h]; norm_num

end InformationTheory
