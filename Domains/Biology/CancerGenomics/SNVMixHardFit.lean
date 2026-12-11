/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.SNVMix

/-!
# Hard-assignment fitting of SNVMix1

The deterministic fitting loop of SNVMix1 (§2.3) on the model of
`Domains.Biology.CancerGenomics.SNVMix`. Each pass assigns every site a class of largest
posterior weight, with ties broken in the order `aa`, `ab`, `bb`, applies the indicator updates
`assignedUpdate`, and keeps running exactly when the complete-data score `completeScore`
strictly increased. Fitting starts from the prior means `initial`. No termination claim is made.

Source: R. Goya et al., *SNVMix: predicting single nucleotide variants from next-generation
sequencing of tumors*, Bioinformatics 26 (2010), 730–736, §2.3,
https://doi.org/10.1093/bioinformatics/btq040.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.SNVMix

open Finset

/-- **Hard class assignment.** Each site gets a class of largest unnormalized posterior weight
`θ.mix.weights k * component θ (x i) k`, with ties broken in the order `0`, `1`, `2` (`aa`, `ab`,
`bb`). Where the evidence is positive, these weights are proportional to the posterior. -/
def hardAssignment {T : ℕ} (θ : Parameters) (x : Fin T → Site) : Fin T → Fin 3 := fun i =>
  let w : Fin 3 → ℝ := fun k => θ.mix.weights k * component θ (x i) k
  if w 1 ≤ w 0 ∧ w 2 ≤ w 0 then 0 else if w 2 ≤ w 1 then 1 else 2

/-- **Nonnegative Beta exponents of a hard M-step.** With Beta shapes at least one, every Beta
exponent of the M-step at a hard assignment is nonnegative, whatever the Dirichlet shapes. -/
theorem powers_indicators_outcomes_nonneg {T : ℕ} (p : Prior) (x : Fin T → Site)
    (g : Fin T → Fin 3) (ha : ∀ k, 1 ≤ p.alpha k) (hb : ∀ k, 1 ≤ p.beta k) :
    ∀ k j, 0 ≤ (powers p x (indicators g)).outcomes k j := by
  intro k j
  fin_cases j
  · change 0 ≤ (∑ i, (indicators g i).weights k * ((x i).refCount : ℕ)) + p.alpha k - 1
    exact sub_nonneg.mpr ((ha k).trans (le_add_of_nonneg_left
      (sum_nonneg fun i _ => mul_nonneg ((indicators g i).nonneg k) (Nat.cast_nonneg _))))
  · change 0 ≤ (∑ i, (indicators g i).weights k *
        (((x i).depth - ((x i).refCount : ℕ) : ℕ) : ℝ)) + p.beta k - 1
    exact sub_nonneg.mpr ((hb k).trans (le_add_of_nonneg_left
      (sum_nonneg fun i _ => mul_nonneg ((indicators g i).nonneg k) (Nat.cast_nonneg _))))

/-- **State of the hard-assignment fit.** The current parameters, the assignment they were
fitted to, and whether the fit is still running. -/
structure HardFitState (T : ℕ) where
  /-- The current parameters. -/
  parameters : Parameters
  /-- The class assignment behind the current parameters. -/
  assignment : Fin T → Fin 3
  /-- Whether the fit is still running. -/
  running : Bool

/-- **One hard-assignment pass.** While the fit is running, reassign the classes under the
current parameters with `hardAssignment`, update the parameters with `assignedUpdate`, and keep
running exactly when `completeScore` strictly increased. A stopped state is unchanged. -/
def hardStep {T : ℕ} (p : Prior) (x : Fin T → Site) (ha : ∀ k, 1 ≤ p.alpha k)
    (hb : ∀ k, 1 ≤ p.beta k) (s : HardFitState T) : HardFitState T :=
  if s.running then
    let g := hardAssignment s.parameters x
    let θ := assignedUpdate p x g (powers_indicators_outcomes_nonneg p x g ha hb)
    ⟨θ, g, decide (completeScore p x s.assignment s.parameters < completeScore p x g θ)⟩
  else s

/-- **The hard-assignment fitting sequence.** Step `0` takes the prior means `initial p` and the
hard assignment under them, and is running. Each later step is `hardStep` of the one before. -/
def hardFit {T : ℕ} (p : Prior) (x : Fin T → Site) (ha : ∀ k, 1 ≤ p.alpha k)
    (hb : ∀ k, 1 ≤ p.beta k) : ℕ → HardFitState T
  | 0 => ⟨initial p, hardAssignment (initial p) x, true⟩
  | t + 1 => hardStep p x ha hb (hardFit p x ha hb t)

end Domains.Biology.CancerGenomics.SNVMix
