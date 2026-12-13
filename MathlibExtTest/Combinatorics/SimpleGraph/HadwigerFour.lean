/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.HadwigerFour
import MathlibExt.Combinatorics.Graph.MycielskiTheorem

open SimpleGraph MetaMathlibExt

-- The chromatic threshold includes equality.
example : IsMinor (cliqueFinGraph 4) (cliqueFinGraph 4) := by
  apply isMinor_cliqueFinGraph_four_of_chromaticNumber (⊤ : SimpleGraph (Fin 4))
  simp [chromaticNumber_top]

-- A triangle-free graph cannot contain a four-clique as a subgraph, but can have it as a minor.
example : ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W),
    G.CliqueFree 3 ∧ IsMinor (cliqueFinGraph 4) ⟨W, G⟩ := by
  obtain ⟨W, hW, G, hf, hχ⟩ := mycielski_theorem.{0, 0, 0}.2 4
  exact ⟨W, hW, G, hf, isMinor_cliqueFinGraph_four_of_chromaticNumber G hχ⟩
