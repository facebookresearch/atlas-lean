/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.MetabolitePolytopeEnzymeCost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for metabolite polytope and enzyme cost function

The example applies
`WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted.polytope_and_enzymeCost` to one metabolite
and one active reaction with driving force `2 - x`, flux `3`, catalytic constant `2`, burden `5`
and kinetic factor `1/2`. It checks an interior feasible profile, zero and negative driving
forces, violations of both bounds, positive enzyme demand, the rate law, its quotient formula,
uniqueness among all rate-law solutions and the burden-weighted cost.

Source: E. Noor, A. Flamholz, A. Bar-Even, D. Davidi, R. Milo and W. Liebermeister,
"The protein cost of metabolic fluxes: prediction from enzymatic rate laws and cost
minimization", PLOS Computational Biology 12 (2016), e1005167,
https://doi.org/10.1371/journal.pcbi.1005167, published open-access version (PMC5094713):
Results, "Enzyme cost as a function of metabolite profiles", Eqs. (3)–(6) and Table 1;
Materials and Methods, "Metabolite polytope and enzyme cost functions".
-/

namespace DomainsTest.Biology.MetabolitePolytopeEnzymeCost

open WantedExt.Biology.MetabolitePolytopeEnzymeCostWanted

private def polytope : Set (Fin 1 → ℝ) :=
  metabolitePolytope (m := 1) (r := 1) (fun _ _ => 1) (fun _ => -2) (fun _ => 3) 1 2
    (fun _ => -1) (fun _ => 3)

example :
    (fun _ => (1 : ℝ)) ∈ polytope ∧
    (fun _ => (2 : ℝ)) ∉ polytope ∧
    (fun _ => (5 / 2 : ℝ)) ∉ polytope ∧
    (fun _ => (-2 : ℝ)) ∉ polytope ∧
    (fun _ => (4 : ℝ)) ∉ polytope ∧
    ∃ E : Fin 1 → ℝ,
      (0 < E 0 ∧ 3 = E 0 * 2 * (1 - Real.exp (-1)) * (1 / 2) ∧
        E 0 = 3 / (1 - Real.exp (-1))) ∧
      (∀ E' : Fin 1 → ℝ,
        (∀ l, 3 = E' l * 2 * (1 - Real.exp (-1)) * (1 / 2)) → E' = E) ∧
      enzymeCost (fun _ => 5) E = 15 / (1 - Real.exp (-1)) := by
  obtain ⟨hp, hθ, E, hE, hunique, hcost⟩ := polytope_and_enzymeCost 1 1
    (fun _ _ => 1) (fun _ => -2) (fun _ => 3) 1 2 (fun _ => -1) (fun _ => 3)
    (by intro l; norm_num) (by norm_num) (by norm_num) (by intro i; norm_num)
    (fun _ => 2) (fun _ => 5) (by intro l; norm_num) (by intro l; norm_num)
    (fun _ _ => 1 / 2) (by intro x hx l; norm_num)
  have hmem : (fun _ => (1 : ℝ)) ∈ polytope := by
    apply (hp _).mpr
    norm_num [drivingForce]
  have hzero : (fun _ => (2 : ℝ)) ∉ polytope := by
    intro hx
    have h := ((hθ _).mp hx).2 0
    norm_num [drivingForce] at h
  have hnegative : (fun _ => (5 / 2 : ℝ)) ∉ polytope := by
    intro hx
    have h := ((hθ _).mp hx).2 0
    norm_num [drivingForce] at h
  have hlower : (fun _ => (-2 : ℝ)) ∉ polytope := by
    intro hx
    have h := ((hp _).mp hx).1 0
    norm_num at h
  have hupper : (fun _ => (4 : ℝ)) ∉ polytope := by
    intro hx
    have h := ((hp _).mp hx).1 0
    norm_num at h
  let x : polytope := ⟨fun _ => 1, hmem⟩
  have hden : (2 : ℝ) * (1 - Real.exp (-1)) * (1 / 2) = 1 - Real.exp (-1) := by
    ring
  have hd : ∀ l : Fin 1, drivingForce (fun _ _ => 1) (fun _ => -2) 1 x.val l = 1 := by
    intro l
    norm_num [drivingForce, x]
  refine ⟨hmem, hzero, hnegative, hlower, hupper, E x, ?_, ?_, ?_⟩
  · simpa only [hd, hden] using hE x 0
  · intro E' hE'
    apply hunique x E'
    simpa only [hd] using hE'
  · rw [hcost x]
    simp only [hd, hden, Fin.sum_univ_one]
    ring

end DomainsTest.Biology.MetabolitePolytopeEnzymeCost
