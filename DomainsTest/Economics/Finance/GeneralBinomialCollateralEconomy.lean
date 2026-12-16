/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.GeneralBinomialCollateralEconomy
import Mathlib.Tactic.NormNum

/-!
# Tests for the general binomial collateral economy

The page's specification is the general one. Primitives with one state that break the economy's
conditions (the root has date `1`, and the only contract is issued at the root, which is
terminal) still give a specification: the economy is binomial vacuously, zero prices are
admissible and a negative goods price is not, and a contract priced at `1` against collateral
priced at `2` has loan-to-value ratio `1/2`, margin `1/2` and leverage `2`.
-/

open WantedExt.Economics.GeneralBinomialCollateralEconomy

namespace GeneralBinomialCollateralEconomyTest

-- The page's specification is the general one.
example (S H J : Type) (L K : ℕ) [Fintype S] [Fintype H] (E : Primitives S H J L K)
    (hE : EconomyConditions E) :
    (generalBinomialCollateralEconomy S H J L K E hE).1 = Specification.ofPrimitives E :=
  rfl

-- One state, one investor, one contract, one good and one asset; the root has date `1`.
private def bad : Primitives Unit Unit Unit 1 1 where
  root := ()
  terminal := Set.univ
  date := fun _ => 1
  predecessor := id
  successors := fun _ => ∅
  dividend := fun _ => 0
  utility := fun _ x => x 0
  discount := fun _ => 1
  probability := fun _ _ => 1
  endowment := fun _ _ => 0
  initialAssets := fun _ => 0
  production := fun _ _ x => x
  feasibleProduction := fun _ _ => Set.univ
  issue := fun _ => ()
  collateral := fun _ => 0
  promise := fun _ _ => 0

-- These primitives break the economy's conditions.
example : ¬ EconomyConditions bad := fun h => by
  have h0 := h.date_root
  simp [bad] at h0

-- The economy is binomial, vacuously: its only state is terminal.
example : (Specification.ofPrimitives bad).isBinomial := by
  change isBinomial bad
  intro s hs
  exact (hs (Set.mem_univ s)).elim

-- Zero prices are admissible.
example : (⟨0, 0, 0⟩ : Prices Unit Unit 1 1) ∈ (Specification.ofPrimitives bad).prices := by
  change priceSystem bad _
  exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl, fun _ => le_rfl⟩

-- A negative goods price is not.
example :
    (⟨fun _ => -1, 0, 0⟩ : Prices Unit Unit 1 1) ∉ (Specification.ofPrimitives bad).prices := by
  intro hP
  change priceSystem bad _ at hP
  have h0 := hP.1 () 0
  norm_num at h0

-- Goods are free, the asset costs `2` and the contract costs `1`.
private def prices : Prices Unit Unit 1 1 := ⟨0, fun _ _ => 2, fun _ => 1⟩

example : (Specification.ofPrimitives bad).loanToValue prices () = some (1 / 2) := by
  norm_num [Specification.ofPrimitives, loanToValue, positiveRatio, prices]

example : (Specification.ofPrimitives bad).margin prices () = some (1 / 2) := by
  norm_num [Specification.ofPrimitives, margin, loanToValue, positiveRatio, prices]

example : (Specification.ofPrimitives bad).leverage prices () = some 2 := by
  norm_num [Specification.ofPrimitives, leverage, margin, loanToValue, positiveRatio, prices]

end GeneralBinomialCollateralEconomyTest
