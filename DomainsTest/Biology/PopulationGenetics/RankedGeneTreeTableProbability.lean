/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeTableProbability

/-!
# The spectral forward table and the conditioning recursion, on concrete trees

On a dated two-leaf species tree the only ranked history has probability one, read off from the
forward table. On a dated three-leaf species tree, a gene history whose first merger crosses the
two species keeps all three lineages through the finite epoch with that epoch's survival weight.
-/

@[expose] public section

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTreeTableProbability

open Domains.Biology.PopulationGenetics.RankedGeneTree
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Finset

/-- Species history on three leaves: merge `{0, 1}`, then the rest. -/
def speciesHist3 : RankedHistory 3 := fun i => match i with
  | ⟨0, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 3)
  | ⟨1, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)
  | ⟨n + 2, hi⟩ => absurd hi (by omega)

/-- Gene history whose first merger crosses the species populations. -/
def geneCross3 : RankedHistory 3 := fun i => match i with
  | ⟨0, _⟩ => (⟨{0, 2}, by decide⟩ : LineagePair 3)
  | ⟨1, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)
  | ⟨n + 2, hi⟩ => absurd hi (by omega)

/-- The only ranked history on two leaves: merge `{0, 1}` at once. -/
def hist2 : RankedHistory 2 := fun i => match i with
  | ⟨0, _⟩ => (⟨{0, 1}, by decide⟩ : LineagePair 2)
  | ⟨n + 1, hi⟩ => absurd hi (by omega)

/-- Dated species tree on three leaves with divergence ages `1, 2`. -/
def tree3 : DatedTree 3 :=
  ⟨speciesHist3, fun i => ((i.val + 1 : ℕ) : ℝ), by
    intro a b hab
    dsimp only
    exact Nat.cast_lt.mpr (by have hval : a.val < b.val := Fin.lt_def.mp hab; omega),
    by
    intro i
    exact Nat.cast_nonneg _⟩

/-- Dated species tree on two leaves with divergence age `1`. -/
def tree2 : DatedTree 2 :=
  ⟨hist2, fun i => ((i.val + 1 : ℕ) : ℝ), by
    intro a b hab
    have hval : a.val < b.val := Fin.lt_def.mp hab
    have ha0 := a.isLt
    have hb0 := b.isLt
    exact absurd hval (by omega),
    by
    intro i
    exact Nat.cast_nonneg _⟩

/-- With two leaves the only ranked history has probability one, by the forward table. -/
theorem rankedProbability_two : rankedProbability tree2 hist2 = 1 := by
  rw [← tableProbability_correct tree2 hist2 le_rfl, tableProbability]
  have hcut : minimumLineages tree2 hist2 (2 - 2) = 2 := by decide
  rw [hcut]
  simp [forwardRow]

/-- For the crossing history, keeping all three lineages through the finite epoch has that
epoch's survival weight. -/
theorem boundaryMass_cross :
    boundaryMass tree3 geneCross3 1 3 =
      intervalMass (epoch tree3 0).1 geneCross3 0 0 (epoch tree3 0).2 := by
  have h := boundaryMass_condition tree3 geneCross3 (0 : Fin (3 - 2)) (ℓ := 3)
    (mem_Icc.mpr ⟨by decide, le_rfl⟩)
  have hcut : max 3 (minimumLineages tree3 geneCross3 0) = 3 := by decide
  simp only [Fin.val_zero, hcut] at h
  simpa [boundaryMass_initial] using h

end DomainsTest.Biology.PopulationGenetics.RankedGeneTreeTableProbability
