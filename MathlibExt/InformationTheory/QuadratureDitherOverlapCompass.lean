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

/-- **Four quadrature readings recover dither gain and floor without a phase reference.**
At fractional step displacement $t$, shared uniform rounding dither has difference-error
variance $t(1-t)$. Read this variance with unknown positive gain $g$ and additive floor $b$.
Take four readings a quarter step apart, starting in any unknown quadrant and at an unknown
offset within it. Write $X,Y$ for four times the differences of opposite readings in the two
pairs. Then $G=|X|+|Y|$ recovers the gain, and subtracting $5G/32+|XY|/(16G)$ from the
four-reading mean recovers the floor. Both calibrations still work on quadrant boundaries;
changing the starting quadrant requires no sign convention for either difference.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334, poses a question on uniform observations.
Proved here: the quadrature calibration of gain and offset for the shifted-dither profile.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem quadrature_dither_overlap_compass (b g x : ℝ) (gp : 0 < g) (xi : x ∈ Set.Icc 0 1)
    (q : Fin 4) :
    let t := fun i : ℕ => (x+(((q.val+i)%4 : ℕ):ℝ))/4
    let V := fun i => b+g*t i*(1-t i)
    let X := 4*(V 0-V 2); let Y := 4*(V 1-V 3); let G := |X|+|Y|
    G=g ∧ (V 0+V 1+V 2+V 3)/4-5*G/32-|X*Y|/(16*G)=b := by
  intro t V X Y G
  have neg₁ : g*(x-1)≤0 := mul_nonpos_of_nonneg_of_nonpos gp.le (sub_nonpos.mpr xi.2)
  have pos₁ : 0≤g*x := mul_nonneg gp.le xi.1
  have data : (X=g*(x-1) ∧ Y=g*x) ∨ (X=g*x ∧ Y= -(g*(x-1))) ∨
      (X= -(g*(x-1)) ∧ Y= -(g*x)) ∨ (X= -(g*x) ∧ Y=g*(x-1)) := by
    fin_cases q
    · left; dsimp only [X,Y,V,t]; norm_num; constructor <;> ring
    · right; left; dsimp only [X,Y,V,t]; norm_num; constructor <;> ring
    · right; right; left; dsimp only [X,Y,V,t]; norm_num; constructor <;> ring
    · right; right; right; dsimp only [X,Y,V,t]; norm_num; constructor <;> ring
  have mean : (V 0+V 1+V 2+V 3)/4=b+g*(5+2*x*(1-x))/32 := by
    fin_cases q <;> dsimp only [V,t] <;> norm_num <;> ring
  have s : G=g ∧ |X*Y|=g^2*x*(1-x) := by
    change (|X|+|Y|=g) ∧ _; rw [abs_mul X Y]
    rcases data with ⟨a,c⟩|⟨a,c⟩|⟨a,c⟩|⟨a,c⟩ <;> rw [a,c] <;>
      simp only [abs_neg,abs_of_nonneg pos₁,abs_of_nonpos neg₁] <;> constructor <;> ring
  refine ⟨s.1,?_⟩; rw [s.1,s.2,mean]; field_simp; ring

end InformationTheory
