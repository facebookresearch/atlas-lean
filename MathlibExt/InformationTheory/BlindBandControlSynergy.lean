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
open Set

/-- **A blind calibration band can make two controls useful together but not separately.**
Two standardized, uncorrelated zero-mean controls have covariances $t-a,t^2-b$ with a
baseline error. The calibration $t$ can be any point of $[0,a-d]\cup[a+d,1]$, where
$0<d<a$, $a+d<1$, and $(a-d)^2\le b\le a$. Subtract a linear combination with coefficients
$x,y$. Neither control alone guarantees positive variance reduction. Put
$h=\max(0,a^2+d^2-b)/(1+4a^2)$. The largest guaranteed reduction is $(1+4a^2)h^2$, and
only the pair $(-2ah,h)$ attains this ceiling throughout the two allowed calibration bands.
In particular cooperation pays strictly exactly when $b<a^2+d^2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660, poses a fixed-design regression risk problem.
Proved here: the gain and unique joint correction with a gap in the calibration range.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem blind_band_control_synergy (a b d : ℝ) (dp : 0 < d) (da : d < a)
    (edge : a + d < 1) (blo : (a - d) ^ 2 ≤ b) (bhi : b ≤ a) :
    let l := a-d; let u := a+d; let U := Icc (0:ℝ) l ∪ Icc u 1
    let V := fun x y t : ℝ => 2*x*(t-a)+2*y*(t^2-b)-x^2-y^2
    let D := 1+4*a^2; let z := a^2+d^2-b; let h := max 0 z/D; let M := D*h^2
    (∀ x : ℝ,∃ t∈U,V x 0 t≤0) ∧ (∀ y : ℝ,∃ t∈U,V 0 y t≤0) ∧
      (∀ x y : ℝ,(∀ t∈U,M≤V x y t) ↔ x= -2*a*h ∧ y=h) ∧
      (V (-2*a*h) h l=M) := by
  intro l u U V D z h M; have ap := dp.trans da; have au : a<1 := by linarith only [edge,dp]
  have lP : 0≤l := (sub_pos.mpr da).le; have du : 0<D := by dsimp only [D]; positivity
  have mem₀ : 0∈U := Or.inl ⟨le_rfl,lP⟩; have mem₁ : 1∈U := Or.inr ⟨edge.le,le_rfl⟩
  have memL : l∈U := Or.inl ⟨lP,le_rfl⟩; have memU : u∈U := Or.inr ⟨le_rfl,edge.le⟩
  have bn := (sq_nonneg (a-d)).trans blo; have bu := bhi.trans au.le
  refine ⟨?_,?_,?_,?_⟩
  · intro x; rcases le_total 0 x with n|n
    · exact ⟨0,mem₀,by dsimp only [V]; nlinarith only [mul_nonneg n ap.le,sq_nonneg x]⟩
    · refine ⟨1,mem₁,?_⟩; dsimp only [V]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg n (sub_nonneg.mpr au.le),
        sq_nonneg x]
  · intro y; rcases le_total 0 y with n|n
    · exact ⟨0,mem₀,by dsimp only [V]; nlinarith only [mul_nonneg n bn,sq_nonneg y]⟩
    · refine ⟨1,mem₁,?_⟩; dsimp only [V]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg n (sub_nonneg.mpr bu),
        sq_nonneg y]
  · intro x y; rcases le_or_gt z 0 with dead|live
    · have hz : h=0 := by simp [h,max_eq_left dead]
      have m0 : M=0 := by simp [M,hz]
      rw [hz,m0,mul_zero]; constructor
      · intro all; have p := all l memL; have q := all u memU
        have e := all 0 mem₀; have f := all 1 mem₁
        dsimp only [V,l,u] at p q e f
        have zero : x^2+y^2≤0 := by
          rcases le_total 0 y with yn|yn
          · dsimp only [z] at dead; nlinarith only [p,q,mul_nonpos_of_nonneg_of_nonpos yn dead]
          · nlinarith only [mul_nonneg (sub_nonneg.mpr au.le) e,mul_nonneg ap.le f,
              mul_nonpos_of_nonpos_of_nonneg yn (sub_nonneg.mpr bhi)]
        have x₀ := sq_eq_zero_iff.mp (show x^2=0 by nlinarith only [zero,sq_nonneg x,sq_nonneg y])
        have y₀ := sq_eq_zero_iff.mp (show y^2=0 by nlinarith only [zero,sq_nonneg x,sq_nonneg y])
        exact ⟨x₀,y₀⟩
      · rintro ⟨rfl,rfl⟩ t _; simp [V]
    · have hD : h*D=z := by dsimp only [h]; rw [max_eq_right live.le,div_mul_cancel₀ _ du.ne']
      have hp : 0<h := by dsimp only [h]; rw [max_eq_right live.le]; exact div_pos live du
      have hd : 2*a*h<d := by
        apply (mul_lt_mul_iff_of_pos_right du).mp; dsimp only [D,z] at hD ⊢
        nlinarith only [congrArg (fun e : ℝ => 2*a*e) hD,
          mul_nonneg ap.le (sub_nonneg.mpr blo),dp]
      let w := (d+2*a*h)/(2*d); have dd : 0<2*d := by positivity
      have wp : 0<w := div_pos (by positivity) dd
      have wu : w≤1 := (div_le_one dd).mpr (by linarith only [hd])
      have we : w*(2*d)=d+2*a*h := div_mul_cancel₀ _ dd.ne'
      have mix : w*V x y l+(1-w)*V x y u=M-((x+2*a*h)^2+(y-h)^2) := by
        dsimp only [V,M,D,l,u]; dsimp only [D,z] at hD
        linear_combination (-2*x-4*a*y)*we-2*y*hD
      constructor
      · intro all; have v := mul_le_mul_of_nonneg_left (all l memL) wp.le
        have v' := mul_le_mul_of_nonneg_left (all u memU) (sub_nonneg.mpr wu)
        have zero : (x+2*a*h)^2+(y-h)^2≤0 := by linarith only [mix,v,v']
        constructor <;> nlinarith only [zero,sq_nonneg (x+2*a*h),sq_nonneg (y-h)]
      · rintro ⟨rfl,rfl⟩ t tmem
        have k : 0≤(t-l)*(t-u) := by
          rcases tmem with m|m
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr m.2)
              (sub_nonpos.mpr (by dsimp only [u,l] at *; linarith only [m.2,dp]))
          · have v : l≤t := by dsimp only [u,l] at *; linarith only [m.1,dp]
            exact mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr m.1)
        dsimp only [M,V,D]; dsimp only [l,u] at k; dsimp only [D,z] at hD
        nlinarith only [mul_nonneg hp.le k,congrArg (fun e : ℝ => h*e) hD]
  · dsimp only [V,M,l]; rcases le_or_gt z 0 with dead|live
    · simp [h,max_eq_left dead]
    · have hD : h*D=z := by dsimp only [h]; rw [max_eq_right live.le,div_mul_cancel₀ _ du.ne']
      dsimp only [D,z] at hD ⊢; linear_combination -2*h*hD

end InformationTheory
