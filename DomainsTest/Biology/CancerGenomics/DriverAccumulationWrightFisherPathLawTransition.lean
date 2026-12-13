/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisherPathLawTransition
import Mathlib.Tactic.NormNum

/-!
# Tests for the driver-accumulation Wright–Fisher transition identity

The private parameter set
`DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherPathLawTransition.params`
has two susceptible driver genes, cancer at one driver, mutation probability `1/3`, and
selective advantage `1/2`. The theorems apply the transition identity at generations zero
and one, starting with two unmutated cells and using population sizes `N n = n + 2`.
The positive-generation test conditions on the initial state and a mixed generation of
three cells, then tests a mixed next generation of four cells.

## Main results

* `DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherPathLawTransition.at_zero`
  checks the transition from two initial cells to a mixed population of three cells.
* `DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherPathLawTransition.at_one`
  checks generation one with a history event and a mixed next generation of four cells.

## References

N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherPathLawTransition

open MeasureTheory
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
open WantedExt.Biology.DriverAccumulationWrightFisherWanted

private noncomputable def params : Params :=
  ⟨2, 1, 1 / 3, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherPathLawTransition.at_zero`
checks the initial transition with three offspring and a nonempty initial generation. -/
private theorem at_zero :
    pathLaw params (fun n => n + 2) (fun i => if i = 0 then 2 else 0)
      {ω | ω 0 = (fun i => if i = 0 then 2 else 0) ∧
        ω 1 = (fun i => if i = 0 then 1 else 2)} =
      ∫⁻ ω in {ω | ω 0 = (fun i => if i = 0 then 2 else 0)},
        nextGenLaw params 3 (ω 0) (fun i => if i = 0 then 1 else 2)
          ∂pathLaw params (fun n => n + 2) (fun i => if i = 0 then 2 else 0) := by
  simpa only [Set.mem_ofPred_eq, Fin.val_zero, Nat.reduceAdd] using
    pathLaw_transition params (fun n => n + 2) (fun i => if i = 0 then 2 else 0) 0
      {h | h 0 = (fun i => if i = 0 then 2 else 0)} (fun i => if i = 0 then 1 else 2)

/-- `DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherPathLawTransition.at_one`
checks a history event through generation one and the transition to four offspring. -/
private theorem at_one :
    pathLaw params (fun n => n + 2) (fun i => if i = 0 then 2 else 0)
      {ω | ω 0 = (fun i => if i = 0 then 2 else 0) ∧
        ω 1 = (fun i => if i = 0 then 2 else 1) ∧
        ω 2 = (fun i => if i = 0 then 1 else 3)} =
      ∫⁻ ω in {ω | ω 0 = (fun i => if i = 0 then 2 else 0) ∧
          ω 1 = (fun i => if i = 0 then 2 else 1)},
        nextGenLaw params 4 (ω 1) (fun i => if i = 0 then 1 else 3)
          ∂pathLaw params (fun n => n + 2) (fun i => if i = 0 then 2 else 0) := by
  simpa only [Set.mem_ofPred_eq, Fin.val_zero, Fin.val_one, Nat.reduceAdd, and_assoc] using
    pathLaw_transition params (fun n => n + 2) (fun i => if i = 0 then 2 else 0) 1
      {h | h 0 = (fun i => if i = 0 then 2 else 0) ∧
        h 1 = (fun i => if i = 0 then 2 else 1)} (fun i => if i = 0 then 1 else 3)

end DomainsTest.Biology.CancerGenomics.DriverAccumulationWrightFisherPathLawTransition
