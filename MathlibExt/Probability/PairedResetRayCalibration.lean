/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Calibrating a shared reset destination in two walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices of walks, pp. 35–37. Vadhan represents finite walks by transition
matrices. The two-experiment reset model and identifiability tests are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PairedResetRayCalibration
open Finset
variable {I : Type*} [Fintype I]

/-- **One ordinary step from an observed population.** Multiply its masses by the
rows of the given transition matrix before introducing any independent restart.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices of walks, pp. 35–37. Vadhan describes a walk by its transition
matrix. This one-step readout is defined here. -/
noncomputable def advance (p : I → ℝ) (P : I → I → ℝ) (j : I) := ∑ i,p i*P i j

/-- **Calibrating two restart experiments.** Given two finite population vectors and
transition tables, with unit mass and normalized rows in the first experiment, use
the number of ordinary steps per restart as the
unknown nonnegative odds in each setting. If the stationary residual directions have a
nonzero minor on two observed coordinates, the odds and common restart destination have
at most one solution. The two-coordinate solution works exactly when both odds and the
candidate destination are nonnegative and the remaining coordinates are consistent. The
corresponding restart probabilities are the reciprocals of one plus the respective odds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices of walks, pp. 35–37. Vadhan gives finite walk transitions. This
common-destination model, inverse and feasibility criterion are proved here. -/
theorem identify (m n : I → ℝ) (P Q : I → I → ℝ) (unit : (∑ i, m i) = 1)
    (row : ∀ i, (∑ j, P i j) = 1) (i j : I) :
    let u := advance m P; let v := advance n Q; let x := fun k ↦ m k-u k
    let y := fun k ↦ n k-v k; let d := fun k ↦ n k-m k; let det := x i*y j-x j*y i
    let t := (d i*y j-d j*y i)/det; let s := (d i*x j-d j*x i)/det
    let z := fun k ↦ m k+t*x k
    let fits := fun a b (r : I → ℝ) ↦ 0≤a ∧ 0≤b ∧ (∀ k,0≤r k) ∧ (∑ k,r k)=1 ∧
      ∀ k,m k=(a*u k+r k)/(1+a) ∧ n k=(b*v k+r k)/(1+b)
    det≠0 → ((∃ a b r,fits a b r) ↔ 0≤t ∧ 0≤s ∧ (∀ k,0≤z k) ∧ ∀ k,z k=n k+s*y k) ∧
      ∀ a b r,fits a b r → a=t ∧ b=s ∧ r=z := by
  intro u v x y d det t s z fits dn
  have sumU : (∑ k,u k)=1 := by
    dsimp [u,advance]; rw [sum_comm]; simp_rw [← mul_sum,row,mul_one]; exact unit
  have sumZ : (∑ k,z k)=1 := by
    dsimp only [z,x]; simp_rw [sum_add_distrib,← mul_sum,sum_sub_distrib,unit,sumU]; ring
  have solve a b r (ok : fits a b r) : a=t ∧ b=s ∧ r=z ∧ ∀ k,z k=n k+s*y k := by
    obtain ⟨an,bn,_,_,eq⟩ := ok
    have e k : r k=m k+a*x k ∧ r k=n k+b*y k := by
      obtain ⟨one,two⟩ := eq k
      have h := (eq_div_iff (by linarith : 1+a≠0)).mp one
      have g := (eq_div_iff (by linarith : 1+b≠0)).mp two
      dsimp [x,y]; constructor <;> linarith only [h,g]
    have diff k : a*x k-b*y k=d k := by dsimp [d]; linarith only [(e k).1,(e k).2]
    have ea : a=t := by
      apply (eq_div_iff dn).mpr; dsimp [det]; linear_combination y j*diff i-y i*diff j
    have bs : b=s := by
      apply (eq_div_iff dn).mpr; dsimp [det]; linear_combination x j*diff i-x i*diff j
    have rz : r=z := by funext k; change r k=m k+t*x k; rw [← ea]; exact (e k).1
    exact ⟨ea,bs,rz,fun k ↦ by rw [← rz,← bs]; exact (e k).2⟩
  refine ⟨⟨?_,?_⟩,fun a b r ok ↦ ⟨(solve _ _ _ ok).1,(solve _ _ _ ok).2.1,(solve _ _ _ ok).2.2.1⟩⟩
  · rintro ⟨a,b,r,ok⟩; obtain ⟨ea,eb,er,agree⟩ := solve _ _ _ ok
    exact ⟨ea ▸ ok.1,eb ▸ ok.2.1,er ▸ ok.2.2.1,agree⟩
  · rintro ⟨lo,low,nn,eq⟩; refine ⟨t,s,z,lo,low,nn,sumZ,fun k ↦ ⟨?_,?_⟩⟩
    · apply (eq_div_iff (by linarith : 1+t≠0)).mpr; dsimp [z,x]; ring
    · apply (eq_div_iff (by linarith : 1+s≠0)).mpr; rw [eq k]; dsimp [y]; ring

end MathlibExt.Probability.PairedResetRayCalibration
