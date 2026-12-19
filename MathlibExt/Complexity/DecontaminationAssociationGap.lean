/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

/-- **A prescribed label-error band can destroy and restore within-stratum positive association.**
With balanced group sizes and symmetric misclassification, correcting the two
observed group tables extrapolates along opposite rays, by $t=1/(1-2e)$. The lesser
of the two binary-table determinants is a single quadratic on that ray. On any
compact correction range starting at one, any prescribed interior open interval
can be exactly the range of negative association in one group, while the opposite
group stays positively associated and every corrected cell remains strictly positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite probability laws. The
disconnected association-feasibility band for noisy group labels is proved here. -/
theorem decontamination_association_gap :
    let tab := fun (m n c : ℝ) (s u : Bool) =>
      (1+(if s then 1 else -1)*m+(if u then 1 else -1)*n+
        (if s then 1 else -1)*(if u then 1 else -1)*c)/4
    let det := fun (p : Bool → Bool → ℝ) => p true true*p false false-p true false*p false true
    (∀ a b c d f g : ℝ,let v := fun t => tab (a+b*t) (c+d*t) (f+g*t)
      ∀ t≥0,4*min (det (v t)) (det (v (-t)))=f-a*c-|g-a*d-b*c| *t-b*d*t^2) ∧
      ∀ A B T : ℝ,1<A → A<B → B<T → ∃ V : ℝ → Bool → Bool → ℝ,
        (∀ t∈Icc (-T) T,(∀ s u,0<V t s u) ∧ (∑ s : Bool,∑ u : Bool,V t s u)=1) ∧
        (∀ t∈Icc (1:ℝ) T,let e := (1-1/t)/2
          (∀ s u,(1-e)*V t s u+e*V (-t) s u=V 1 s u ∧
            e*V t s u+(1-e)*V (-t) s u=V (-1) s u) ∧
          (∀ P Q : Bool → Bool → ℝ,
            (∀ s u,(1-e)*P s u+e*Q s u=V 1 s u ∧ e*P s u+(1-e)*Q s u=V (-1) s u) →
              P=V t ∧ Q=V (-t)) ∧
          0<det (V (-t)) ∧ (det (V t)<0 ↔ t∈Ioo A B) ∧ (det (V t)=0 ↔ t=A ∨ t=B)) := by
  intro tab det
  have D m n c : det (tab m n c)=(c-m*n)/4 := by dsimp [tab,det]; ring
  constructor
  · intro a b c d f g v t pt; dsimp only [v]; rw [D,D]; by_cases h : 0≤g-a*d-b*c
    · rw [abs_of_nonneg h,min_eq_right] <;> nlinarith only [mul_nonneg h pt]
    · rw [abs_of_neg (lt_of_not_ge h),min_eq_left] <;>
        nlinarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) pt]
  · intro A B T pa ab bt; have pt := (zero_lt_one.trans pa).trans (ab.trans bt)
    let η := 1/(8*T); have pe : 0<η := by dsimp [η]; positivity
    let V := fun x => tab (η*x) (-η*x) (η^2*(A*B-(A+B)*x))
    have val x : det (V x)=η^2*(x-A)*(x-B)/4 := by dsimp only [V]; rw [D]; ring
    have bounds t (ht : t∈Icc (-T) T) : |η*t|≤1/8 ∧ |η^2*(A*B-(A+B)*t)|≤3/64 := by
      have at0 := zero_lt_one.trans pa; have b0 := at0.trans ab
      have ae : |t|≤T := abs_le.mpr ht
      have h : η*T=1/8 := by dsimp only [η]; field_simp
      constructor
      · rw [abs_mul,abs_of_pos pe]; linarith only [mul_le_mul_of_nonneg_left ae pe.le,h]
      · rw [abs_mul,abs_of_nonneg (sq_nonneg η)]
        have h1 := abs_sub (A*B) ((A+B)*t)
        rw [abs_of_pos (mul_pos at0 b0),abs_mul,abs_of_pos (add_pos at0 b0)] at h1
        have h2 : A*B≤T*T := mul_le_mul (ab.trans bt).le bt.le b0.le pt.le
        have h3 : (A+B)*|t|≤(T+T)*T :=
          mul_le_mul (by linarith only [ab,bt]) ae (abs_nonneg _) (by positivity)
        have h4 : |A*B-(A+B)*t|≤3*T^2 := by linarith only [h1,h2,h3]
        nlinarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg η),congrArg (fun y : ℝ => y^2) h]
    refine ⟨V,?_,?_⟩
    · intro t ht; obtain ⟨l,r⟩ := bounds t ht; constructor
      · intro s u; have a := abs_le.mp l; have b := abs_le.mp r
        cases s <;> cases u <;> dsimp [V,tab] <;> linarith only [a.1,a.2,b.1,b.2]
      · simp [V,tab]; ring
    · intro t ht e; have t0 := zero_lt_one.trans_le ht.1
      have forward s u : (1-e)*V t s u+e*V (-t) s u=V 1 s u ∧
          e*V t s u+(1-e)*V (-t) s u=V (-1) s u := by
        cases s <;> cases u <;> dsimp [e,V,tab] <;> constructor <;> field_simp <;> ring
      refine ⟨forward,?_,?_,?_,?_⟩
      · intro P Q obs; have nz : 1-2*e≠0 := by
          dsimp only [e]; ring_nf; positivity
        have fit s u : P s u=V t s u ∧ Q s u=V (-t) s u := by
          have a := (obs s u).1.trans (forward s u).1.symm
          have b := (obs s u).2.trans (forward s u).2.symm
          refine ⟨mul_left_cancel₀ nz ?_,mul_left_cancel₀ nz ?_⟩
          · linear_combination (1-e)*a-e*b
          · linear_combination (1-e)*b-e*a
        exact ⟨funext fun s => funext fun u => (fit s u).1,
          funext fun s => funext fun u => (fit s u).2⟩
      · rw [val]; have a : -t-A<0 := by linarith only [t0,pa]
        have b : -t-B<0 := by linarith only [t0,pa,ab]
        have h := mul_pos (sq_pos_of_pos pe) (mul_pos_of_neg_of_neg a b); linarith only [h]
      · rw [val]; have p := sq_pos_of_pos pe
        have eq : η^2*(t-A)*(t-B)/4<0 ↔ (t-A)*(t-B)<0 := by
          rw [div_lt_iff₀ (by norm_num : (0:ℝ)<4),zero_mul,mul_assoc]
          constructor
          · intro h; by_contra! no; exact (not_lt.mpr (mul_nonneg p.le no)) h
          · exact mul_neg_of_pos_of_neg p
        rw [eq,mul_neg_iff]; constructor <;> rintro h <;> grind
      · rw [val]; simp [pe.ne',sub_eq_zero]

end MathlibExt.Probability
