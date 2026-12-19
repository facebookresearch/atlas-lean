/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A parity tag on a randomly stopped trajectory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan represents finite walks by transition matrices.
The parity-tagged observation, compatibility test and simultaneous clock and kernel inverse are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ParityTaggedStopKernelRecovery
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Parity-resolved endpoint equations.** The continuation matrix $K$ includes
the chance of not stopping. An immediate stop contributes to the even table at the current
site; every continuation exchanges the even and odd tables for the remaining steps.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan represents finite walks by transition
matrices. This privately stopped observation with a parity tag is defined here. -/
def fits (s : I → ℝ) (K E O : Matrix I I ℝ) := E=diagonal s+K*O ∧ O=K*E

/-- **A parity tag recovers every private stopping and transition probability.**
Suppose stopping chances are strictly between zero and one. An observed pair of endpoint
tables fits a substochastic continuation kernel exactly when the even table is invertible
and the explicit candidate passes the sign, row-deficit and first-step checks below. The
odd table times the inverse even table gives the continuation kernel; its row deficits give
the stopping probabilities. Dividing by each positive continuation probability recovers
the conditional move row, without excluding self-loops.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan describes finite walk transitions. The parity
equations, invertibility and complete data test for a private clock are proved here. -/
theorem inverse (E O : Matrix I I ℝ) :
    let legal := fun (s : I → ℝ) (K : Matrix I I ℝ) ↦ (∀ i,s i∈Set.Ioo (0:ℝ) 1) ∧
      (∀ i j,0 ≤ K i j) ∧ ∀ i,(∑ j,K i j)=1-s i
    let T := O*E⁻¹; let b := fun i ↦ 1-∑ j,T i j
    (∀ s K,legal s K → fits s K E O → IsUnit E.det ∧ K=T ∧ s=b) ∧
      ((∃ s K,legal s K ∧ fits s K E O) ↔ IsUnit E.det ∧ legal b T ∧ E=diagonal b+T*O) ∧
      (∀ s (P : Matrix I I ℝ),let K : Matrix I I ℝ := fun i j ↦ (1-s i)*P i j
        legal s K → fits s K E O → ∀ i j,P i j=T i j/(1-b i)) := by
  classical
  intro legal T b
  have unique (s : I → ℝ) (K : Matrix I I ℝ) (ok : legal s K) (hit : fits s K E O) :
      IsUnit E.det ∧ K=T ∧ s=b := by
    obtain ⟨even,odd⟩ := hit
    have eq : (1-K*K)*E=diagonal s := by
      rw [sub_mul,one_mul,mul_assoc,← odd]; exact sub_eq_of_eq_add even
    have unit : IsUnit (diagonal s) := (isUnit_iff_isUnit_det _).mpr (by
      rw [det_diagonal]
      exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr (fun i _ ↦ (ok.1 i).1.ne')))
    have eu : IsUnit E := isUnit_of_mul_isUnit_right (eq ▸ unit : IsUnit ((1-K*K)*E))
    have ed := (isUnit_iff_isUnit_det _).mp eu
    have kernel : K=T := by dsimp only [T]; rw [odd,mul_assoc,mul_nonsing_inv E ed,mul_one]
    refine ⟨ed,kernel,?_⟩; funext i; dsimp only [b]; rw [← kernel,ok.2.2]; ring
  refine ⟨unique,⟨?_,?_⟩,?_⟩
  · rintro ⟨s,K,h,hit⟩; obtain ⟨ed,rfl,rfl⟩ := unique s K h hit; exact ⟨ed,h,hit.1⟩
  · rintro ⟨ed,h,test⟩; refine ⟨b,T,h,test,?_⟩; dsimp [T]
    rw [mul_assoc,nonsing_inv_mul E ed,mul_one]
  · intro s P K ok hit i j; obtain ⟨_,kernel,src⟩ := unique s K ok hit
    have nz := (sub_pos.mpr (ok.1 i).2).ne'; rw [← src,← kernel]
    exact (eq_div_iff nz).mpr (mul_comm ..)

end MathlibExt.Probability.ParityTaggedStopKernelRecovery
