/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SelectionScan.SAFE
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for HAF and SAFE scores on small binary samples -/

open Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan (carriers)
open Domains.Biology.PopulationGenetics.SelectionScan.SAFE
open Finset

namespace DomainsTest.Biology.PopulationGenetics.SelectionScan.SAFE

/-- Rows `10, 01`: distinct sequences, but identical HAF scores. -/
private def tied (r j : Fin 2) : Bool := decide (r = j)

private theorem tied_fractions :
    frequency tied 0 = 1 / 2 ∧ kappa tied 0 = 1 ∧ phi tied 0 = 1 / 2 := by
  have hcount : derivedCount tied 0 = 1 := by decide
  have hclasses : ((carriers tied 0 true).image (haf tied)).card = 1 := by decide
  have hall : (univ.image (haf tied)).card = 1 := by decide
  have hmass : hafMass tied (carriers tied 0 true) = 1 := by decide
  have htotal : hafMass tied univ = 2 := by decide
  norm_num [frequency, kappa, phi, hcount, hclasses, hall, hmass, htotal]

/-- Counting sequences instead of HAF values, or clipping negative scores, would give zero. -/
example : score? tied 0 = some (-1) := by
  have hcount : derivedCount tied 0 = 1 := by decide
  norm_num [score?, hcount, tied_fractions.1, tied_fractions.2.1, tied_fractions.2.2,
    Real.sqrt_div]

/-- Rows `10, 10, 01`: the repeated sequence occurs twice in the sample. -/
private def repeated (r : Fin 3) (j : Fin 2) : Bool :=
  if r = 2 then decide (j = 1) else decide (j = 0)

/-- Each copy of `10` scores two. The two copies contribute four of the five HAF units,
but represent only one of the two distinct HAF values. -/
example : haf repeated 0 = 2 ∧ haf repeated 1 = 2 ∧ haf repeated 2 = 1 ∧
    kappa repeated 0 = 1 / 2 ∧ phi repeated 0 = 4 / 5 := by
  have hclasses : ((carriers repeated 0 true).image (haf repeated)).card = 1 := by decide
  have hall : (univ.image (haf repeated)).card = 2 := by decide
  have hmass : hafMass repeated (carriers repeated 0 true) = 4 := by decide
  have htotal : hafMass repeated univ = 5 := by decide
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num [kappa, phi, hclasses, hall, hmass, htotal]

/-- At a fixed site the two fractions are both one, but zero divided by zero is not a score. -/
example : score? (fun (_ : Fin 2) (_ : Fin 1) ↦ true) 0 = none := by
  have hc : derivedCount (fun (_ : Fin 2) (_ : Fin 1) ↦ true) 0 = 2 := by decide
  simp [score?, hc]

/-- With no rows, the target is absent; in particular there is no neutral score of zero. -/
example : score? (fun (r : Fin 0) (_ : Fin 1) ↦ r.elim0) 0 = none := by
  have hc : derivedCount (fun (r : Fin 0) (_ : Fin 1) ↦ r.elim0) 0 = 0 := by decide
  simp [score?, hc]

/-- In a nonempty all-ancestral sample the value zero is represented, but the total mass
vanishes and the focal score is undefined. -/
example : let M := fun (_ : Fin 2) (_ : Fin 1) ↦ false
    univ.image (haf M) = {0} ∧ hafMass M univ = 0 ∧ score? M 0 = none := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  exact (score?_eq_none_iff _ _).mpr (Or.inl (by decide))

/-- Rows `1, 0`: the zero-HAF noncarrier is a distinct value. The carrier accounts for all
HAF mass, but only half the attained values, so the signed score is positive. -/
example : score? (fun (r : Fin 2) (_ : Fin 1) ↦ decide (r = 0)) 0 = some 1 := by
  let M : Fin 2 → Fin 1 → Bool := fun r _ ↦ decide (r = 0)
  change score? M 0 = some 1
  have hc : derivedCount M 0 = 1 := by decide
  have hclasses : ((carriers M 0 true).image (haf M)).card = 1 := by decide
  have hall : (univ.image (haf M)).card = 2 := by decide
  have hmass : hafMass M (carriers M 0 true) = 1 := by decide
  have htotal : hafMass M univ = 1 := by decide
  norm_num [score?, frequency, kappa, phi, hc, hclasses, hall, hmass, htotal, Real.sqrt_div]

/-- Five singleton sites on five different rows: all five scores tie. The minority allele
has frequency `1/5`; the square-root normalization gives `-2`, outside `[-1, 1]`. -/
example : score? (fun (r j : Fin 5) ↦ decide (r = j)) 0 = some (-2) := by
  let M : Fin 5 → Fin 5 → Bool := fun r j ↦ decide (r = j)
  change score? M 0 = some (-2)
  have hc : derivedCount M 0 = 1 := by decide
  have hclasses : ((carriers M 0 true).image (haf M)).card = 1 := by decide
  have hall : (univ.image (haf M)).card = 1 := by decide
  have hmass : hafMass M (carriers M 0 true) = 1 := by decide
  have htotal : hafMass M univ = 5 := by decide
  norm_num [score?, frequency, kappa, phi, hc, hclasses, hall, hmass, htotal, Real.sqrt_div]

end DomainsTest.Biology.PopulationGenetics.SelectionScan.SAFE
