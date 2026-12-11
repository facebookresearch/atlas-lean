/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **The optimal single threshold for measuring an exponential rate with one bit.**
A rate-$r$ exponential waiting time is reported only as exceeding an inspection time $t$ or
not. In the scaled coordinate $z=rt>0$, the retained Fisher information, relative to the
full observation, is $F(z)=z^2/(e^z-1)$. There is exactly one positive maximizer; it lies
between one and two and obeys $(2-z)e^z=2$. At that point the information fraction equals
$z(2-z)$. Thus changing the rate rescales the optimal inspection time but not the peak fraction.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercises III.6, p. 330, and I.46, pp. 184–185, concern exponential-rate
testing and Fisher information after processing. The optimally timed one-bit inspection is
derived here; the full-observation testing curve is not the asserted result.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem exponential_bit_inspection :
    let F := fun z : ℝ => z^2/(exp z-1)
    (∀ z > (0:ℝ), (z*exp (-z))^2/(exp (-z)*(1-exp (-z))) = F z) ∧
      ∃ c ∈ Ioo (1:ℝ) 2, (2-c)*exp c=2 ∧ F c = c*(2-c) ∧
        ∀ z > (0:ℝ), F z ≤ F c ∧ (F z=F c ↔ z=c) := by
  intro F
  let G := fun x : ℝ => (2-x)*exp x
  have gd x : HasDerivAt G ((1-x)*exp x) x := by
    convert (((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x)).mul (hasDerivAt_exp x)) using 1
    · funext y; rfl
    · dsimp; ring
  have gdneg : StrictAntiOn G (Ici 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) (by dsimp [G]; fun_prop)
    intro x hx; rw [interior_Ici,mem_Ioi] at hx; rw [(gd x).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (exp_pos _)
  have above x (hx : 0 < x) (h : x ≤ 1) : 2 < G x := by
    dsimp only [G]; have e := add_one_lt_exp hx.ne'
    nlinarith only [mul_lt_mul_of_pos_left e (by linarith : 0 < 2-x),
      mul_nonneg hx.le (sub_nonneg.mpr h)]
  have lo := above 1 zero_lt_one le_rfl
  have hi : G 2 = 0 := by simp [G]
  obtain ⟨c,hc,ce⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ) ≤ 2)
    (show ContinuousOn G (Icc 1 2) by dsimp [G]; fun_prop)
    (show 2 ∈ Icc (G 2) (G 1) by rw [hi]; exact ⟨by norm_num,lo.le⟩)
  have c1 : 1 < c := lt_of_le_of_ne hc.1 (fun e => by rw [←e] at ce; linarith)
  have c2 : c < 2 := lt_of_le_of_ne hc.2 (fun e => by rw [e,hi] at ce; norm_num at ce)
  have fd z (hz : 0 < z) : HasDerivAt F (z*(G z-2)/(exp z-1)^2) z := by
    have ne := (sub_pos.mpr (one_lt_exp_iff.mpr hz)).ne'
    convert (((hasDerivAt_id z).pow 2).div ((hasDerivAt_exp z).sub_const 1) ne) using 1
    · rfl
    · dsimp [G]; ring
  have up : StrictMonoOn F (Ioc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc ..)
      (fun z hz => (fd z hz.1).continuousAt.continuousWithinAt)
    intro z hz; rw [interior_Ioc] at hz; rw [(fd z hz.1).deriv]
    have big : 2 < G z := by
      by_cases l : z ≤ 1
      · exact above z hz.1 l
      · rw [←ce]; exact gdneg (le_of_not_ge l) c1.le hz.2
    exact div_pos (mul_pos hz.1 (sub_pos.mpr big))
      (sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr hz.1)))
  have down : StrictAntiOn F (Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun z hz => (fd z (by linarith [show c ≤ z from hz])).continuousAt.continuousWithinAt)
    intro z hz; rw [interior_Ici,mem_Ioi] at hz; have zp : 0 < z := by linarith
    rw [(fd z zp).deriv]; apply div_neg_of_neg_of_pos
    · apply mul_neg_of_pos_of_neg zp; apply sub_neg.mpr; rw [←ce]
      exact gdneg c1.le (by linarith : 1 ≤ z) hz
    · exact sq_pos_of_pos (sub_pos.mpr (one_lt_exp_iff.mpr zp))
  constructor
  · intro z hz; dsimp only [F]; rw [exp_neg]
    field_simp [(exp_pos z).ne',(sub_pos.mpr (one_lt_exp_iff.mpr hz)).ne']
  · refine ⟨c,⟨c1,c2⟩,ce,?_,?_⟩
    · dsimp only [F]
      apply (div_eq_iff (sub_pos.mpr (one_lt_exp_iff.mpr (by linarith : 0<c))).ne').mpr
      dsimp only [G] at ce; linear_combination -c * ce
    · intro z hz; rcases lt_trichotomy z c with a|a|a
      · have h := up ⟨hz,a.le⟩ ⟨by linarith,le_rfl⟩ a; exact ⟨h.le,iff_of_false h.ne a.ne⟩
      · subst z; simp
      · have h := down le_rfl a.le a; exact ⟨h.le,iff_of_false h.ne a.ne'⟩

end InformationTheory
