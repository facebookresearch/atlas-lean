/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631PlanarListChromaticFiveAttainedHolds

import Mathlib.Tactic.Push

/-!
# Consequences of attaining planar choice number five

The planar witness admits an ordinary five-coloring and fails four-list-colorability.
Its failure supplies a list assignment of at least four colors at each vertex for which
every proper coloring violates a list.

Source: T. F. Bloom, Erdős Problems, Problem #631, https://www.erdosproblems.com/631 (status
PROVED); M. Voigt, List colourings of planar graphs, Discrete Math. (1993), 215-219.
-/

@[expose] public section

namespace MathlibExtTest.GraphTheory.PlanarFiveChoosabilityErdosProblem631PlanarListChromaticFiveAttainedHolds

open MathlibExt.GraphTheory.PlanarFiveChoosabilityErdosProblem631Wanted

example : ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsPlanar ∧ G.Colorable 5 ∧ ¬G.IsListColorable 4 := by
  obtain ⟨n, G, hp, hc⟩ := planarListChromaticFiveAttained_holds
  exact ⟨n, G, hp, hc.1.colorable, hc.2 4 (by decide)⟩

example : ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (C : Type),
    ∃ (_ : DecidableEq C) (lists : Fin n → Finset C),
      G.IsPlanar ∧ G.IsListColorable 5 ∧ (∀ v, 4 ≤ (lists v).card) ∧
        ∀ color : G.Coloring C, ∃ v, color v ∉ lists v := by
  classical
  obtain ⟨n, G, hp, hc⟩ := planarListChromaticFiveAttained_holds
  have hfour := hc.2 4 (by decide)
  unfold SimpleGraph.IsListColorable at hfour
  push Not at hfour
  obtain ⟨C, inst, lists, hcard, hbad⟩ := hfour
  exact ⟨n, G, C, inst, lists, hp, hc.1, hcard, hbad⟩

end MathlibExtTest.GraphTheory.PlanarFiveChoosabilityErdosProblem631PlanarListChromaticFiveAttainedHolds

end
