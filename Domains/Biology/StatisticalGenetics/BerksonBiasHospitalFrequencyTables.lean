/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum


/-!
# Berkson's hospital frequency comparisons

The admitted frequency comparisons in Tables 7 and 9 have opposite signs for the stated
incidences and selective rates.

Sources: J. Berkson, "Limitations of the application of fourfold table analysis to hospital
data", Biometrics Bull. 2 (1946) 47–53; reprinted Int. J. Epidemiol. 43 (2014) 511–515.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted

open Domains.Biology.StatisticalGenetics.BerksonFiniteSelection
  (diseaseSetProb hospitalMass hospitalFrequency)

private theorem diabeticSets :
    (Finset.univ.filter (fun S : Finset (Fin 3) => 1 ∈ S)) =
      {{1}, {0, 1}, {1, 2}, {0, 1, 2}} := by
  decide

private theorem diabeticWithCholecystitisSets :
    (Finset.univ.filter (fun S : Finset (Fin 3) => 1 ∈ S ∧ 0 ∈ S)) =
      {{0, 1}, {0, 1, 2}} := by
  decide

private theorem refractiveSets :
    (Finset.univ.filter (fun S : Finset (Fin 3) => 2 ∈ S ∧ 1 ∉ S)) =
      {{2}, {0, 2}} := by
  decide

private theorem refractiveWithCholecystitisSets :
    (Finset.univ.filter (fun S : Finset (Fin 3) => (2 ∈ S ∧ 1 ∉ S) ∧ 0 ∈ S)) =
      {{0, 2}} := by
  decide

/-- **The spurious difference can have either sign** (Berkson 1946, Tables 7 and 9). Take three
diseases, cholecystitis `0`, diabetes `1` and refractive errors `2`, with incidences
`p = (0.03, 0.01, 0.1)` and `t₀ = 1`. Compare the frequency of cholecystitis among admitted
diabetics with its frequency among admitted persons with refractive errors and no diabetes.
With equal selective rates `s = (0.05, 0.05, 0.05)` it is lower among the diabetics (Table 7:
about 5.45% against 5.69%). With `s = (0.15, 0.05, 0.20)` it is higher (Table 9: about 8.55%
against 4.72%). In the population the frequency is 3% in both groups.

Source: Berkson (1946), Tables 5, 7 and 9. -/
public theorem hospitalFrequency_tables :
    hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 1 ∈ S) 0 <
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.95, 0.95, 0.95] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 ∧
      hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 2 ∈ S ∧ 1 ∉ S) 0 <
        hospitalFrequency ![0.03, 0.01, 0.1] 1 ![0.85, 0.95, 0.80] (fun S => 1 ∈ S) 0
    := by
  simp only [hospitalFrequency, diabeticSets, diabeticWithCholecystitisSets, refractiveSets,
    refractiveWithCholecystitisSets]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  norm_num [hospitalMass, diseaseSetProb,
    Domains.Biology.StatisticalGenetics.BerksonFiniteSelection.admissionProb,
    Finset.compl_eq_univ_sdiff, Fin.univ_succ, Finset.prod_insert, Finset.sdiff_insert,
    Finset.sdiff_singleton_eq_erase, Finset.erase_insert, Finset.erase_insert_of_ne]

end WantedExt.Biology.StatisticalGenetics.BerksonBiasWanted
