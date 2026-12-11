/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JInvariantSurjective
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Integral changes to the weight four and six normalizations

Taking the two known cusp limits gives one integer equation. Its rational parameter has
cube-power denominator dividing 140, so the parameter is integral.
-/

namespace MetaMathlibExt
open Filter UpperHalfPlane
open scoped Topology UpperHalfPlane

private lemma scales {A B : ℕ} (ha : 0 < A) (hb : 0 < B) :
    49 * A ^ 3 = 540 * B ^ 2 ↔ ∃ m : ℕ, 0 < m ∧ A = 60*m^2 ∧ B = 140*m^3 := by
  constructor
  · intro h
    let q : ℚ := (3*B)/(7*A)
    have aq : (A:ℚ) = 60*q^2 := by
      have H : (49:ℚ)*A^3=540*B^2 := by exact_mod_cast h
      dsimp [q]; field_simp; linear_combination H
    have bq : (B:ℚ) = 140*q^3 := by
      have H : (49:ℚ)*A^3=540*B^2 := by exact_mod_cast h
      dsimp [q]; field_simp; linear_combination (norm := ring_nf) 7*H
    have pos : 0<q := by dsimp [q]; positivity
    have ratio : (q.num.natAbs:ℚ)=q*q.den := by
      have hnum : 0≤q.num := Rat.num_nonneg.mpr pos.le
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hnum,Rat.mul_den_eq_num]
    have eq : B*q.den^3=140*q.num.natAbs^3 := by
      exact_mod_cast (show (B:ℚ)*(q.den:ℚ)^3 = 140*(q.num.natAbs:ℚ)^3 by rw [ratio,bq]; ring)
    have dvd : q.den^3 ∣ 140 := (q.reduced.symm.pow_left 3 |>.pow_right 3).dvd_of_dvd_mul_right
      ⟨B,by rw [←eq,mul_comm]⟩
    have db := Nat.le_of_dvd (by decide : 0<140) dvd
    have small : q.den ≤ 5 := by
      by_contra! bad; have H := Nat.pow_le_pow_left (show 6≤q.den by omega) 3; omega
    have one : q.den=1 := by
      have hpos := q.den_pos
      by_contra ne
      have e : q.den=2 ∨ q.den=3 ∨ q.den=4 ∨ q.den=5 := by omega
      rcases e with h|h|h|h <;> norm_num [h] at dvd
    refine ⟨q.num.natAbs,?_,?_,?_⟩
    · exact_mod_cast (show 0<(q.num.natAbs:ℚ) by rw [ratio]; positivity)
    · exact_mod_cast (show (A:ℚ)=60*(q.num.natAbs:ℚ)^2 by simpa [ratio,one] using aq)
    · exact_mod_cast (show (B:ℚ)=140*(q.num.natAbs:ℚ)^3 by simpa [ratio,one] using bq)
  · rintro ⟨m,_,rfl,rfl⟩; ring

/-- **Positive integral cusp cancellation determines the Eisenstein scalings.**
For positive integers $A,B$, $(AG_4)^3-27(BG_6)^2\to0$ as $\operatorname{Im}\tau\to\infty$, with
$G_k$ the unnormalized Eisenstein sums on $\mathbb Z\tau+\mathbb Z$, exactly when $A=60m^2$ and
$B=140m^3$ for a positive integer $m$. The smallest pair, $(60,140)$, is $m=1$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 16,
proof of Theorem 16.11, pp. 7–8, <https://math.mit.edu/classes/18.783/2019/LectureNotes16.pdf#page=7>.
The classification of all pairs is derived from the cusp limits, which are taken as known. -/
public theorem positive_integral_eisenstein_scalings_with_zero_discriminant_limit
    (A B : ℕ) (ha : 0 < A) (hb : 0 < B) :
    Tendsto (fun τ : ℍ ↦ ((A : ℂ) * (PeriodPair.ofTau τ τ.im_pos.ne').G 4) ^ 3 -
      27 * ((B : ℂ) * (PeriodPair.ofTau τ τ.im_pos.ne').G 6) ^ 2) atImInfty (𝓝 0) ↔
      ∃ m : ℕ, 0 < m ∧ A = 60 * m ^ 2 ∧ B = 140 * m ^ 3 := by
  let πc : ℂ := Real.pi
  have g4 : Tendsto (fun τ : ℍ ↦ (PeriodPair.ofTau τ τ.im_pos.ne').G 4) atImInfty
      (𝓝 (πc^4/45)) := by
    convert PeriodPair.tendsto_g₂_ofTau_atImInfty.div_const 60 using 1
    · funext τ; simp [PeriodPair.g₂]
    · dsimp [πc]; ring
  have g6 : Tendsto (fun τ : ℍ ↦ (PeriodPair.ofTau τ τ.im_pos.ne').G 6) atImInfty
      (𝓝 (2*πc^6/945)) := by
    convert PeriodPair.tendsto_g₃_ofTau_atImInfty.div_const 140 using 1
    · funext τ; simp [PeriodPair.g₃]
    · dsimp [πc]; ring
  have lim := ((g4.const_mul (A:ℂ)).pow 3).sub (((g6.const_mul (B:ℂ)).pow 2).const_mul 27)
  rw [←scales ha hb]
  have pi0 : πc≠0 := by dsimp [πc]; exact_mod_cast Real.pi_ne_zero
  have eq : ((A:ℂ)*(πc^4/45))^3-27*((B:ℂ)*(2*πc^6/945))^2 =
      πc^12 * (49*(A:ℂ)^3-540*(B:ℂ)^2) / 4465125 := by ring
  constructor
  · intro zero; have H := tendsto_nhds_unique lim zero; rw [eq] at H
    have nz := (div_eq_zero_iff.mp H).resolve_right (by norm_num)
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp nz).resolve_left (pow_ne_zero _ pi0))
  · intro H; have eq0 : 49*(A:ℂ)^3-540*(B:ℂ)^2=0 := sub_eq_zero.mpr (by exact_mod_cast H)
    simpa only [eq,eq0,mul_zero,zero_div] using lim

end MetaMathlibExt
