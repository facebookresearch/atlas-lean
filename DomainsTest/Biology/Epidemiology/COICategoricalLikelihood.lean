/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.COICategoricalLikelihood
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Checks for the categorical COI likelihood -/

@[expose] public section

open Domains.Biology.Epidemiology.COICategoricalLikelihood

-- An asymmetric frequency distinguishes the two homozygotes; the split mixed-call error
-- contributes to both of them. The observed masses sum to 128/128.
example : observedProb 2 (1 / 4) (1 / 8) (1 / 2) .minor = 75 / 128 ∧
    observedProb 2 (1 / 4) (1 / 8) (1 / 2) .mixed = 17 / 64 ∧
    observedProb 2 (1 / 4) (1 / 8) (1 / 2) .major = 19 / 128 := by
  norm_num [observedProb_eq, trueProb]

-- For one lineage there are no true mixed calls, but a readout error can create one.
example : observedProb 1 (3 / 5) (1 / 8) 1 .mixed = 1 / 8 := by
  rw [observedProb_one_lineage]

-- Without errors, two independent lineages mix with probability 2p(1-p).
example : observedProb 2 (1 / 4) 0 0 .mixed = 3 / 8 := by
  norm_num [trueProb]

-- At either monomorphic endpoint a homozygote never changes into the opposite homozygote.
example (m : ℕ+) : observedProb m 0 1 1 .major = 0 ∧ observedProb m 1 1 1 .minor = 0 := by
  simp [callError]

-- On the singular boundary, distinct positive COIs may have the very same observed law.
example : observedProb 1 (1 / 2) (1 / 2) (1 / 2) = observedProb 2 (1 / 2) (1 / 2) (1 / 2) := by
  funext o
  cases o <;> norm_num [observedProb_eq, trueProb]

-- With both error rates one, increasing COI actually decreases observed heterozygosity.
example : observedProb 2 (1 / 2) 1 1 .mixed < observedProb 1 (1 / 2) 1 1 .mixed := by
  norm_num [observedProb_eq, trueProb]

-- A two-host, two-locus panel: the two rows contribute (3/4)(1/2) and (3/8)(1/4).
example : likelihood (n := 2) (k := 2) (fun i => if i = 0 then 1 else 2)
    (fun j => if j = 0 then 1 / 4 else 1 / 2) 0 0
    (fun i j => if i = 0 then (if j = 0 then .minor else .major)
      else (if j = 0 then .mixed else .minor)) = 9 / 256 := by
  norm_num [likelihood, Fin.prod_univ_two, trueProb]

example (P : Fin 3 → ℝ) (e₁ e₂ : ℝ) (B : Fin 0 → Fin 3 → Call) :
    likelihood (fun i => i.elim0) P e₁ e₂ B = 1 := by simp [likelihood]

example (M : Fin 2 → ℕ+) (e₁ e₂ : ℝ) (B : Fin 2 → Fin 0 → Call) :
    likelihood M (fun j => j.elim0) e₁ e₂ B = 1 := by simp [likelihood]

private def singleLocus (m : ℕ) (p : ℝ) : Parameters 1 1 :=
  ⟨fun _ => m, fun _ => p, 0, 0⟩

-- One major call, cap two: increasing COI takes weight from 1/4 to 1/8. The reverse move
-- is always accepted. A frequency proposal has the analogous likelihood ratio.
example : let B : Fin 1 → Fin 1 → Call := fun _ _ => .major
    let x := singleLocus 1 (1 / 2)
    let y := singleLocus 2 (1 / 2)
    posteriorWeight 2 B x = 1 / 4 ∧ posteriorWeight 2 B y = 1 / 8 ∧
      mhAcceptance 2 B x y = 1 / 2 ∧ mhAcceptance 2 B y x = 1 ∧
      mhAcceptance 2 B x (singleLocus 1 (1 / 4)) = 1 / 2 := by
  norm_num [mhAcceptance, posteriorWeight, Parameters.InPriorSupport, singleLocus, Set.mem_Icc,
    likelihood, trueProb, Nat.toPNat', Nat.succPNat]

-- A move below one, above the prior cap, or outside the unit interval is rejected, not clipped.
example : let B : Fin 1 → Fin 1 → Call := fun _ _ => .major
    let x := singleLocus 1 1
    mhAcceptance 2 B x (singleLocus 0 1) = 0 ∧ mhAcceptance 2 B x (singleLocus 3 1) = 0 ∧
      mhAcceptance 2 B x (singleLocus 1 (3 / 2)) = 0 := by
  norm_num [mhAcceptance, posteriorWeight, Parameters.InPriorSupport, singleLocus, Set.mem_Icc,
    likelihood, trueProb, Nat.toPNat', Nat.succPNat]

-- In-support states too can have zero likelihood: a true mixed call needs at least two lineages.
example : let B : Fin 1 → Fin 1 → Call := fun _ _ => .mixed
    let x := singleLocus 1 (1 / 2)
    let y := singleLocus 2 (1 / 2)
    mhAcceptance 2 B x y = 1 ∧ mhAcceptance 2 B y x = 0 ∧ mhAcceptance 2 B x x = 0 := by
  norm_num [mhAcceptance, posteriorWeight, Parameters.InPriorSupport, singleLocus, Set.mem_Icc,
    likelihood, trueProb, Nat.toPNat', Nat.succPNat]

open MeasureTheory ProbabilityTheory
open scoped unitInterval

-- A count of one can propose zero or two, each with probability one half. Invalid proposals
-- are rejected by the subsequent step, not removed from the proposal and renormalized.
example : (coiProposal 1).real {0} = 1 / 2 ∧ (coiProposal 1).real {2} = 1 / 2 := by
  change (bernoulliMeasure (2 : ℕ) 0 _).real {0} = _ ∧
    (bernoulliMeasure (2 : ℕ) 0 _).real {2} = _
  norm_num [bernoulliMeasure_real_apply, unitInterval.toNNReal, unitInterval.symm]

-- Frequency proposals use the full normal law even at a boundary, not a truncated normal.
example : gaussianProposal (1 / 10) 0 = gaussianReal 0 (1 / 10) := rfl

-- A move of acceptance 1/2 is taken below the threshold and rejected at equality.
example : let B : Fin 1 → Fin 1 → Call := fun _ _ => .major
    let x := singleLocus 1 (1 / 2)
    let y := singleLocus 2 (1 / 2)
    acceptOrStay 2 B x y ⟨1 / 4, by constructor <;> norm_num⟩ = y ∧
      acceptOrStay 2 B x y ⟨1 / 2, by constructor <;> norm_num⟩ = x := by
  norm_num [acceptOrStay, mhAcceptance, posteriorWeight, Parameters.InPriorSupport, singleLocus,
    Set.mem_Icc, likelihood, trueProb, Nat.toPNat', Nat.succPNat]

example (B : Fin 1 → Fin 1 → Call) (x : Parameters 1 1) :
    transitionKernel 2 B (.frequency 0) x Set.univ = 1 ∧
      transitionKernel 2 B (.count 0) x Set.univ = 1 := by simp
