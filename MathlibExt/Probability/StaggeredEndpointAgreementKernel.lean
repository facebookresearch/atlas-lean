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
# Endpoint agreement experiments with an extra step

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk matrices, pp. 35–37; §4.1, collision probability, pp. 85–86. Vadhan propagates row
distributions and uses collision probabilities. The staggered-horizon inverse with unknown readout
channels is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.StaggeredEndpointAgreementKernel
open Finset Matrix
variable {I J S : Type*} [Fintype I] [Fintype J] [Fintype S]

/-- **Cross-agreement table of independent endpoint readings.** For each experiment
and starting site supply the two effective output laws. Its entry at two starts is the sum
of their output-mass products. Pool the tables across experiments without pooling the
underlying laws first; a common known averaging factor cancels from the inverse.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk matrices, pp. 35–37; §4.1, collision probability, pp. 85–86. Vadhan studies
collision probabilities of finite row distributions. The cross-agreement table is defined here.
-/
noncomputable def pooled (A B : S → Matrix I J ℝ) : Matrix I I ℝ :=
  ∑ s,A s*(B s).transpose

/-- **Staggering one endpoint recovers a transition matrix without sensor labels.**
Run two walks independently from every pair of starting sites. In each experiment the
effective sensor row already includes any common number of steps before the observation.
In the staggered trial the first walk takes one additional initial step. If the pooled
same-horizon agreement matrix is nonsingular, multiplying the staggered table by its
inverse identifies the walk even among fits with different sensor rows. An uninformative
sensor can instead hide both the identity and the two-state deterministic swap at every lag.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk matrices, pp. 35–37; §4.1, collision probability, pp. 85–86. Vadhan composes
transition matrices and measures collisions of walk laws. The staggered agreement inverse and the
singular obstruction are proved here. -/
theorem recover [DecidableEq I] (P : Matrix I I ℝ) (A : S → Matrix I J ℝ)
    [Invertible (pooled A A)] :
    let G := pooled A A; let H := pooled (fun s ↦ P*A s) A
    H=P*G ∧ H*G⁻¹=P ∧
      (∀ (Q : Matrix I I ℝ) (B : S → Matrix I J ℝ),
        pooled B B=G → pooled (fun s ↦ Q*B s) B=H → Q=P) ∧
      (let K : Matrix Bool Unit ℝ := fun _ _ ↦ 1
       let X : Matrix Bool Bool ℝ := fun i j ↦ if i=(!j) then 1 else 0
       X≠1 ∧ ∀ n : ℕ,X^n*K=(1 : Matrix Bool Bool ℝ)^n*K) := by
  intro G H
  have step (Q : Matrix I I ℝ) (B : S → Matrix I J ℝ) :
      pooled (fun s ↦ Q*B s) B=Q*pooled B B := by
    dsimp only [pooled]; rw [Matrix.mul_sum]; exact sum_congr rfl (fun s _ ↦ Matrix.mul_assoc ..)
  have cancel : G*G⁻¹=1 := Matrix.mul_inv_of_invertible (pooled A A)
  have eq : H=P*G := step P A
  refine ⟨eq,by rw [eq,mul_assoc,cancel,mul_one],?_,?_⟩
  · intro Q B old next; rw [step,old] at next; rw [eq] at next
    have z := congrArg (fun T : Matrix I I ℝ ↦ T*G⁻¹) next
    simpa only [mul_assoc,cancel,mul_one] using z
  · intro K X; have stay : X*K=K := by
      ext i j; change (∑ t : Bool,X i t*K t j)=1
      cases i <;> norm_num [Fintype.sum_bool,X,K]
    constructor
    · intro bad; have e := congrArg (fun T : Matrix Bool Bool ℝ ↦ T false true) bad
      norm_num [X,Matrix.one_apply] at e
    · intro n; rw [one_pow,Matrix.one_mul]; induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,Matrix.mul_assoc,stay,ih]

end MathlibExt.Probability.StaggeredEndpointAgreementKernel
