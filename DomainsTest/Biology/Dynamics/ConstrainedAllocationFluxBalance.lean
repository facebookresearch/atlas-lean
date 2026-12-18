/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.ConstrainedAllocationFluxBalance
import Mathlib.Tactic

/-!
# Tests for constrained allocation flux balance analysis

A network with no metabolites and two reactions, biomass and carbon intake, has one optimal flux:
all of the available proteome goes to growth. With a lower bound above the upper bound the set is
empty, outside the source's setting. The requested set is the general one.
-/

namespace DomainsTest.Biology.Dynamics.ConstrainedAllocationFluxBalance

open WantedExt.Biology.ConstrainedAllocationFluxBalanceWanted
open MathlibExt.Biology.Dynamics.SystemsBiology (fbaFeasible)

/-- No metabolites, biomass reaction `0` and carbon intake reaction `1`, bounds `0 ≤ v ≤ 1`, unit
carbon and ribosomal weights, an empty enzyme sum and `φmax = 1`: the flux vector `(1, 0)`, all
growth and no intake, is optimal. -/
example : ![1, 0] ∈ cafbaOptimalFluxes (0 : Matrix (Fin 0) (Fin 2) ℝ) 0 1 0 1 ∅ 1 1 0 1 := by
  simp only [cafbaOptimalFluxes, Set.mem_ofPred_eq, fbaFeasible]
  refine ⟨⟨⟨Subsingleton.elim _ _, ?_, ?_⟩, by simp, by simp⟩, fun x hx => ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · simpa using hx.1.2.2 0

/-- With a lower bound above the upper bound, no flux vector is feasible, so the set is empty. -/
example : cafbaOptimalFluxes (0 : Matrix (Fin 0) (Fin 1) ℝ) 1 0 0 0 ∅ 0 0 0 0 = ∅ := by
  ext v
  simp only [cafbaOptimalFluxes, Set.mem_ofPred_eq, fbaFeasible, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨⟨-, hl, hu⟩, -⟩, -⟩
  have h := (hl 0).trans (hu 0)
  norm_num at h

/-- The requested set is the general set; the statement's hypotheses play no part in it. -/
example (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ) (ℓ u : Fin n → ℝ) (hBounds : ℓ ≤ u)
    (biomass carbon atpMaintenance : Fin n)
    (enzymeCatalysed transports exchanges carbonPathways E : Finset (Fin n))
    (hE : ∀ i, i ∈ E ↔ i ∈ enzymeCatalysed ∧ i ∉ transports ∧ i ∉ exchanges ∧
      i ∉ carbonPathways ∧ i ≠ carbon ∧ i ≠ biomass ∧ i ≠ atpMaintenance)
    (wC wR : ℝ) (w : Fin n → ℝ) (hwC : 0 ≤ wC) (hwR : 0 ≤ wR) (hw : ∀ i ∈ E, 0 ≤ w i)
    (φQ φC₀ φE₀ φR₀ φmax : ℝ) (hφmax : φmax = 1 - φQ - φC₀ - φE₀ - φR₀) :
    (constrainedAllocationFluxBalance m n S ℓ u hBounds biomass carbon atpMaintenance
        enzymeCatalysed transports exchanges carbonPathways E hE wC wR w hwC hwR hw
        φQ φC₀ φE₀ φR₀ φmax hφmax).1 =
      cafbaOptimalFluxes S ℓ u biomass carbon E wC wR w φmax :=
  rfl

end DomainsTest.Biology.Dynamics.ConstrainedAllocationFluxBalance
