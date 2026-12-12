/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two-locus continent–island flow -/

open Set
open scoped Topology
open MathlibExt.Biology.PopulationGenetics.Linkage

@[expose] public section

namespace Domains.Biology.PopulationGenetics.ContinentIsland

/-- Genic selection at two diallelic loci, unidirectional migration of the continental
haplotype, and recombination. Positivity and ordering of rates are hypotheses when needed.

Source: Bürger and Akerman, [PMC3257863, §2, equations (2.1)–(2.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
structure Rates where
  /-- Selection advantage at the first locus. -/
  a : ℝ
  /-- Selection advantage at the second locus. -/
  b : ℝ
  /-- Immigration rate from the continent. -/
  m : ℝ
  /-- Between-locus recombination rate. -/
  r : ℝ

/-- Rate convention of the classification: `0 < α ≤ β`, `m ≥ 0`, and `ρ ≥ 0`.

Source: Bürger and Akerman, [PMC3257863, §§2–3, before (3.1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def Admissible (R : Rates) : Prop := 0 < R.a ∧ R.a ≤ R.b ∧ 0 ≤ R.m ∧ 0 ≤ R.r

/-- The island coordinates `(p,q,D)`, indexed in that order.

Source: Bürger and Akerman, [PMC3257863, §2, equations (2.3) and (2.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
abbrev State := Fin 3 → ℝ

/-- A pair of alleles, with `true` the island allele and `false` the continental allele.

Source: Bürger and Akerman, [PMC3257863, §2, description of gametes](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
abbrev Gamete := Bool × Bool

/-- Recover the four gamete frequencies from allele frequencies and linkage disequilibrium.
The order is `A₁B₁`, `A₁B₂`, `A₂B₁`, `A₂B₂`.

Source: Bürger and Akerman, [PMC3257863, equation (2.3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def gametes (z : State) : Gamete → ℝ
  | (true, true) => z 0 * z 1 + z 2
  | (true, false) => z 0 * (1 - z 1) - z 2
  | (false, true) => (1 - z 0) * z 1 - z 2
  | (false, false) => (1 - z 0) * (1 - z 1) + z 2

/-- The product of the two allele-frequency intervals truncated by the four LD bounds.
This is the image of the gamete simplex; it is not a Cartesian box in three variables.

Source: Bürger and Akerman, [PMC3257863, equation (2.4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
structure Feasible (z : State) : Prop where
  /-- First-locus frequency is nonnegative. -/
  p0 : 0 ≤ z 0
  /-- First-locus frequency is at most one. -/
  p1 : z 0 ≤ 1
  /-- Second-locus frequency is nonnegative. -/
  q0 : 0 ≤ z 1
  /-- Second-locus frequency is at most one. -/
  q1 : z 1 ≤ 1
  /-- Two lower LD bounds, from the coupling haplotypes. -/
  lower : -min (z 0 * z 1) ((1 - z 0) * (1 - z 1)) ≤ z 2
  /-- Two upper LD bounds, from the repulsion haplotypes. -/
  upper : z 2 ≤ min (z 0 * (1 - z 1)) ((1 - z 0) * z 1)

/-- On the gamete boundary at least one of the four gametes is absent. This is broader than
fixation of an allele at a locus.

Source: Bürger and Akerman, [PMC3257863, §§2 and 3.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def OnBoundary (z : State) : Prop := ∃ g, gametes z g = 0

/-- The reconstructed gamete frequencies always sum to one.

Source: Bürger and Akerman, [PMC3257863, equation (2.3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The normalization is an algebraic identity before imposing nonnegativity. -/
theorem sum_gametes (z : State) : ∑ g, gametes z g = 1 := by
  rw [sum_four]
  simp only [gametes]
  ring

/-- The reconstructed gametes recover the original coordinates under the existing
allele-frequency and linkage-disequilibrium definitions.

Source: Bürger and Akerman, [PMC3257863, §2, equation (2.3)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The inverse identities follow by expansion. -/
theorem coordinates_gametes (z : State) :
    alleleFreqFst (gametes z) true = z 0 ∧
      alleleFreqSnd (gametes z) true = z 1 ∧ linkageDiseq (gametes z) = z 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [alleleFreqFst, alleleFreqSnd, linkageDiseq, Fintype.sum_bool, gametes] <;> ring

/-- The LD inequalities are equivalent to nonnegativity of all four reconstructed gametes.

Source: Bürger and Akerman, [PMC3257863, equations (2.3)–(2.4)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The equivalence is derived here in both directions. -/
theorem feasible_iff_gametes (z : State) : Feasible z ↔ ∀ g, 0 ≤ gametes z g := by
  constructor
  · intro hz g
    have hu1 := hz.upper.trans (min_le_left _ _)
    have hu2 := hz.upper.trans (min_le_right _ _)
    have hl1 := (neg_le_neg (min_le_left (z 0 * z 1) ((1 - z 0) * (1 - z 1)))).trans hz.lower
    have hl2 := (neg_le_neg (min_le_right (z 0 * z 1) ((1 - z 0) * (1 - z 1)))).trans hz.lower
    obtain ⟨i, j⟩ := g
    cases i <;> cases j <;> simp only [gametes] <;> linarith
  · intro h
    have h11 := h (true, true)
    have h10 := h (true, false)
    have h01 := h (false, true)
    have h00 := h (false, false)
    simp only [gametes] at h11 h10 h01 h00
    refine ⟨?_, ?_, ?_, ?_, ?_, le_min (by linarith) (by linarith)⟩
    · nlinarith only [h11, h10]
    · nlinarith only [h01, h00]
    · nlinarith only [h11, h01]
    · nlinarith only [h10, h00]
    · rcases le_total (z 0 * z 1) ((1 - z 0) * (1 - z 1)) with h | h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith

/-- The continuous-time field on `(p,q,D)`. Migration removes the island alleles but
contributes `m(pq-D)` to the LD derivative; recombination contributes `−ρD`.

Source: Bürger and Akerman, [PMC3257863, equation (2.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def field (R : Rates) (z : State) : State :=
  ![R.a * z 0 * (1 - z 0) - R.m * z 0 + R.b * z 2,
    R.b * z 1 * (1 - z 1) - R.m * z 1 + R.a * z 2,
    (R.a * (1 - 2 * z 0) + R.b * (1 - 2 * z 1)) * z 2 +
      R.m * (z 0 * z 1 - z 2) - R.r * z 2]

/-- The additive island score of a gamete, with the continental gamete scored at zero.
Subtracting this reference constant does not affect relative fitness.

Source: Bürger and Akerman, [PMC3257863, §2, equations (2.1)–(2.2)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def score (R : Rates) (g : Gamete) : ℝ :=
  (if g.1 then R.a else 0) + (if g.2 then R.b else 0)

/-- Gamete-coordinate migration, recombination and genic selection. Immigration adds
frequency only to the double-continental gamete; recombination subtracts from the
coupling gametes and adds to the repulsion gametes when `D > 0`.

Source: Bürger and Akerman, [PMC3257863, equation (2.2)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def gameteField (R : Rates) (x : Gamete → ℝ) (g : Gamete) : ℝ :=
  x g * (score R g - (R.a * alleleFreqFst x true + R.b * alleleFreqSnd x true)) +
    (if g.1 = g.2 then -1 else 1) * R.r * linkageDiseq x +
      R.m * ((if g = (false, false) then 1 else 0) - x g)

/-- Differentiating the reconstruction (2.3) in direction `v` gives the gamete velocity.

Source: Bürger and Akerman, [PMC3257863, equations (2.2)–(2.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The product-rule expression is derived here. -/
def gameteVelocity (z v : State) : Gamete → ℝ
  | (true, true) => v 0 * z 1 + z 0 * v 1 + v 2
  | (true, false) => v 0 * (1 - z 1) - z 0 * v 1 - v 2
  | (false, true) => -v 0 * z 1 + (1 - z 0) * v 1 - v 2
  | (false, false) => -v 0 * (1 - z 1) - (1 - z 0) * v 1 + v 2

/-- The gamete-coordinate field agrees with the change of coordinates from `(p,q,D)`.

Source: Bürger and Akerman, [PMC3257863, equations (2.2)–(2.5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The equality is checked by polynomial expansion. -/
theorem gameteVelocity_field (R : Rates) (z : State) :
    gameteVelocity z (field R z) = gameteField R (gametes z) := by
  obtain ⟨hp, hq, hD⟩ := coordinates_gametes z
  funext g
  obtain ⟨i, j⟩ := g
  cases i <;> cases j <;>
    simp [gameteVelocity, gameteField, hp, hq, hD, score, gametes, field] <;> ring

/-- At zero recombination the quotient-rule numerators for the two repulsion-to-island
haplotype ratios are `−α x₁x₃` and `−β x₁x₂`. Dividing by `x₁²` gives the actual
ratio derivatives when `x₁ > 0`.

Source: Bürger and Akerman, [PMC3257863, equations (2.2) and (3.34)–(3.35)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/).

The cross-multiplied identity is derived here; (3.34)–(3.35) omit the quotient denominator. -/
theorem coupling_ratio_numerators (R : Rates) (hr : R.r = 0) (x : Gamete → ℝ) :
    (gameteField R x (false, true) * x (true, true) -
      x (false, true) * gameteField R x (true, true) = -R.a * x (true, true) * x (false, true)) ∧
    (gameteField R x (true, false) * x (true, true) -
      x (true, false) * gameteField R x (true, true) =
        -R.b * x (true, true) * x (true, false)) := by
  constructor <;> simp [gameteField, hr, score] <;> ring

/-- A stationary state of the field. Feasibility is imposed separately for each result.

Source: Bürger and Akerman, [PMC3257863, §3, equations (3.2)–(3.14)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
def IsEquilibrium (R : Rates) (z : State) : Prop := field R z = 0

/-- A global solution on the feasible state space. At time zero we use a representative
extended to negative times with the same derivative, which does not change its forward orbit.

Source: Bürger and Akerman, [PMC3257863, §2 and §3.4](https://pmc.ncbi.nlm.nih.gov/articles/PMC3257863/). -/
structure IsTrajectory (R : Rates) (u : ℝ → State) : Prop where
  /-- The solution stays in the gamete simplex. -/
  feasible : ∀ t ≥ 0, Feasible (u t)
  /-- The derivative of the vector equals the field on the state. -/
  solves : ∀ t ≥ 0, HasDerivAt u (field R (u t)) t

end Domains.Biology.PopulationGenetics.ContinentIsland
