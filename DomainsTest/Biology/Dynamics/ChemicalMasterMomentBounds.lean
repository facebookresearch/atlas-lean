/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ChemicalMasterMomentBounds

/-!
# Nested intervals for a linear stationary moment

`DomainsTest.Biology.Dynamics.ChemicalMasterMomentBounds.nested_intervals` specializes the
bounds to one species, two reactions, a linear observable, and positive orders one, three,
and four. It derives interval inclusions and membership of the stationary average at order
four, exercising both conclusions of the moment-bounds theorem.
-/

namespace DomainsTest.Biology.Dynamics.ChemicalMasterMomentBounds

open WantedExt.Biology.ChemicalMasterMomentBoundsWanted
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion (StochasticCRN)
open scoped BigOperators

private theorem nested_intervals
    (crn : StochasticCRN (Fin 1) (Fin 2)) (S : Set (Fin 1 → ℕ))
    (b : Fin 2 → MvPolynomial (Fin 1) ℝ) (s : MvPolynomial (Fin 1) ℝ)
    (π : (Fin 1 → ℕ) → ℝ)
    (hS : ∀ j x, x ∈ S → crn.propensity j x ≠ 0 → crn.network.fire j x ∈ S)
    (ha_rat : ∀ j x, x ∈ S → crn.propensity j x = polyEval (b j) x / polyEval s x)
    (hs_pos : ∀ x ∈ S, 0 < polyEval s x)
    (hb_deg : ∀ j, (b j).totalDegree ≤ 1) (hs_deg : s.totalDegree ≤ 0)
    (hstat : IsStationarySolution crn S π)
    (hA1 : ∀ β : Fin 1 → ℕ, (∑ i, β i) ≤ 5 →
      Summable fun x => π x * (monomialEval x β / polyEval s x))
    (hg_supp : ∀ α : Fin 1 → ℕ, (∑ i, α i) + 1 ≤ 5 →
      ∀ β : Fin 1 → ℕ, 4 < (∑ i, β i) → polyCoeff (gPoly crn.network b α) β = 0) :
    let f : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0
    let L := lowerBound crn.network b s 1 0 f
    let U := upperBound crn.network b s 1 0 f
    Set.Icc (L 4) (U 4) ⊆ Set.Icc (L 3) (U 3) ∧
      Set.Icc (L 3) (U 3) ⊆ Set.Icc (L 1) (U 1) ∧
      (stationaryAvg π f s : EReal) ∈ Set.Icc (L 4) (U 4) := by
  dsimp only
  have h := monotone_moment_bounds crn S b s 1 0 4 π (MvPolynomial.X 0) 1
    hS ha_rat hs_pos hb_deg hs_deg (by decide) hstat hA1 hg_supp
    (by simp) (by decide) (by decide)
  have h₁₃ := h.1 1 3 (by decide) (by decide) (by decide)
  have h₃₄ := h.1 3 4 (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, h.2 4 (by decide) (by decide)⟩
  · intro v hv
    exact ⟨h₃₄.1.trans hv.1, hv.2.trans h₃₄.2⟩
  · intro v hv
    exact ⟨h₁₃.1.trans hv.1, hv.2.trans h₁₃.2⟩

end DomainsTest.Biology.Dynamics.ChemicalMasterMomentBounds
