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
open MeasureTheory Set

/-- **Two reflected threshold distortions calibrate response-dependent erasure.**
A uniform target on $[0,1]$ is reported as lying below or above a cut. Erase each answer
with probability $a$ below the cut and $b$ above it, with both positive. Even silence is
used for prediction: every output, including the erasure, is decoded by its conditional
mean. Measure the total squared-error risk at complementary cuts $t$ and $1-t$, $0<t<1$.
Two pairs of erasure rates give identical risks exactly when they agree, except at the
midpoint, where only $1/a+1/b$ is determined. No per-answer erasure counts are needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.13, p. 177, asks about information lost through erasure.
Proved here: the two-cut risk calibration for answer-dependent loss and conditional-mean reports.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem reflected_cut_erasure_distortion (t a b A B : ℝ) (ti : t ∈ Ioo (0 : ℝ) 1)
    (ap : 0 < a) (bp : 0 < b) (Ap : 0 < A) (Bp : 0 < B) :
    let M := fun p q s : ℝ => (p*s*(s/2)+q*(1-s)*((1+s)/2))/(p*s+q*(1-s))
    let R := fun p q s : ℝ =>
      (∫ x in (0:ℝ)..s,(1-p)*(x-s/2)^2+p*(x-M p q s)^2)+
      ∫ x in s..1,(1-q)*(x-(1+s)/2)^2+q*(x-M p q s)^2
    (R a b t=R A B t ∧ R a b (1-t)=R A B (1-t)) ↔
      (a=A ∧ b=B) ∨ (t=1/2 ∧ 1/a+1/b=1/A+1/B) := by
  intro M R
  let V := fun s : ℝ => (s^3+(1-s)^3)/12
  let H := fun p q s : ℝ => s/q+(1-s)/p
  have sq l r k : (∫ x in l..r,(x-k)^2)=(r-l)*((r+l)/2-k)^2+(r-l)^3/12 := by
    have der x : HasDerivAt (fun y : ℝ => (y-k)^3/3) ((x-k)^2) x := by
      convert ((((hasDerivAt_id x).sub_const k).pow 3).div_const 3) using 1 <;> simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x)
      ((by fun_prop : Continuous (fun x : ℝ => (x-k)^2)).intervalIntegrable _ _)]; ring
  have cell l r p x y : (∫ z in l..r,(1-p)*(z-x)^2+p*(z-y)^2)=
      (1-p)*((r-l)*((r+l)/2-x)^2+(r-l)^3/12)+p*((r-l)*((r+l)/2-y)^2+(r-l)^3/12) := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun z : ℝ => (1-p)*(z-x)^2)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun z : ℝ => p*(z-y)^2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,sq,sq]
  have obs p q s (pp : 0<p) (qp : 0<q) (si : s∈Ioo (0:ℝ) 1) :
      (R p q s-V s)*(4*H p q s)=s*(1-s) := by
    have sp := si.1; have su := sub_pos.mpr si.2
    have pos := add_pos (mul_pos pp sp) (mul_pos qp su)
    dsimp only [R]; rw [cell,cell]; dsimp only [M,V,H]; field_simp [pos.ne']; ring
  have equiv s (si : s∈Ioo (0:ℝ) 1) : R a b s=R A B s ↔ H a b s=H A B s := by
    have sp := si.1; have su := sub_pos.mpr si.2; have v := obs a b s ap bp si
    have w := obs A B s Ap Bp si; have k : 0<H a b s := add_pos (div_pos sp bp) (div_pos su ap)
    have p : 0<R a b s-V s := pos_of_mul_pos_left (v ▸ mul_pos sp su) (by positivity)
    constructor
    · intro eq; rw [←eq] at w; apply mul_left_cancel₀ p.ne'; linarith only [v,w]
    · intro eq; rw [←eq] at w; apply (mul_right_cancel₀ k.ne'); linarith only [v,w]
  rw [equiv t ti,equiv (1-t) ⟨sub_pos.mpr ti.2,by linarith only [ti.1]⟩]; dsimp only [H]
  simp only [div_eq_mul_inv,sub_sub_cancel,one_mul]; constructor
  · rintro ⟨v,w⟩; have sum : a⁻¹+b⁻¹=A⁻¹+B⁻¹ := by linarith only [v,w]
    by_cases e : t=1/2
    · exact Or.inr ⟨by simpa only [one_div] using e,sum⟩
    have eq : a⁻¹=A⁻¹ := by
      apply (mul_right_cancel₀ (by intro h; apply e; linarith only [h] : 1-2*t≠0))
      linear_combination v-t*sum
    exact Or.inl ⟨inv_injective eq,inv_injective (by linarith only [sum,eq])⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,h⟩)
    · exact ⟨rfl,rfl⟩
    · constructor <;> linarith only [h]

end InformationTheory
