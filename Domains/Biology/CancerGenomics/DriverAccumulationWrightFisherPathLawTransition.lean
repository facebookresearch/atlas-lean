/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher

/-!
# Transition of the driver-accumulation Wright–Fisher path law

The theorem `WantedExt.Biology.DriverAccumulationWrightFisherWanted.pathLaw_transition`
identifies the joint probability of a finite history event and the next state with the
integral of the next-generation mass over that event.

## Main results

* `WantedExt.Biology.DriverAccumulationWrightFisherWanted.pathLaw_transition` gives the
  transition identity at every generation, for arbitrary history events and next states.

## References

N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225.
-/

@[expose] public section

namespace WantedExt.Biology.DriverAccumulationWrightFisherWanted

open MeasureTheory ProbabilityTheory Finset Preorder
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
open scoped ENNReal BigOperators

/-- **Transition of the driver-accumulation Wright–Fisher path law at every generation.** For
population sizes `N`, an initial state `m₀`, a generation `t`, a set `A` of histories of the
generations `0, …, t` and a state `b`, the probability under `pathLaw P N m₀` that the history
lies in `A` and generation `t + 1` equals `b` is the integral over the event that the history
lies in `A` of `nextGenLaw P (N (t + 1)) (ω t) b`, the probability that the next generation of
`N (t + 1)` cells is `b` given generation `t`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225. -/
public theorem pathLaw_transition (P : Params) (N : ℕ → ℕ) (m₀ : Fin (P.k + 1) → ℕ) (t : ℕ)
    (A : Set (Fin (t + 1) → Fin (P.k + 1) → ℕ)) (b : Fin (P.k + 1) → ℕ) :
    pathLaw P N m₀ {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A ∧ ω (t + 1) = b} =
      ∫⁻ ω in {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A},
        nextGenLaw P (N (t + 1)) (ω t) b ∂pathLaw P N m₀
 := by
  let κ : (n : ℕ) → Kernel (Finset.Iic n → Fin (P.k + 1) → ℕ)
      (Fin (P.k + 1) → ℕ) := driverKernel P N
  have : ∀ n, IsMarkovKernel (κ n) := fun n => isMarkovKernel_driverKernel P N n
  let B : Set (Finset.Iic t → Fin (P.k + 1) → ℕ) :=
    {h | (fun r : Fin (t + 1) =>
      h ⟨r.val, Finset.mem_Iic.2 (Nat.le_of_lt_succ r.isLt)⟩) ∈ A}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hb : MeasurableSet ({b} : Set (Fin (P.k + 1) → ℕ)) := measurableSet_singleton b
  have hjoint := congrArg
    (fun μ : Measure ((Finset.Iic t → Fin (P.k + 1) → ℕ) × (Fin (P.k + 1) → ℕ)) =>
      μ (B ×ˢ {b}))
    (Kernel.partialTraj_compProd_eq_map_traj (X := fun _ => Fin (P.k + 1) → ℕ)
      (κ := κ)
      (x₀ := fun _ => m₀) (Nat.zero_le t))
  rw [Measure.compProd_apply_prod hB hb,
    Measure.map_apply ((measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1)))
      (hB.prod hb)] at hjoint
  calc
    pathLaw P N m₀ {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A ∧ ω (t + 1) = b} =
        ∫⁻ h in B, κ t h {b}
          ∂Kernel.partialTraj (X := fun _ => Fin (P.k + 1) → ℕ) κ 0 t (fun _ => m₀) := hjoint.symm
    _ = ∫⁻ ω in (frestrictLe t) ⁻¹' B, κ t (frestrictLe t ω) {b}
        ∂pathLaw P N m₀ := by
      rw [← Kernel.traj_map_frestrictLe_apply (X := fun _ => Fin (P.k + 1) → ℕ)
        (κ := κ) 0 t (fun _ => m₀)]
      exact setLIntegral_map hB ((κ t).measurable_coe hb)
        (measurable_frestrictLe t)
    _ = _ := by
      change (∫⁻ ω in {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A},
        (nextGenLaw P (N (t + 1)) (ω t)).toMeasure {b} ∂pathLaw P N m₀) = _
      simp only [PMF.toMeasure_apply_singleton _ _ hb]

end WantedExt.Biology.DriverAccumulationWrightFisherWanted
