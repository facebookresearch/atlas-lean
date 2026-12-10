/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted

namespace MathlibExt.GraphTheory.OpenGardenProblem46634Wanted

/-- The statement is proved and available under its name. -/
example : ¬ conjecture := conjecture_refuted

/-- Jung's triangulation is a planar graph on 31 vertices. -/
example : Jung.jungGraph.IsPlanar := Jung.jungGraph_planar

/-- Its induced forests have at most 15 vertices, and `31 > 2 * 15`. -/
example (S : Finset (Fin 31)) (hS : (Jung.jungGraph.induce (S : Set (Fin 31))).IsAcyclic) :
    2 * S.card < Fintype.card (Fin 31) := by
  have := Jung.bound S hS
  rw [Fintype.card_fin]
  omega

/-- The triangulation has the 87 edges of a plane triangulation on 31 vertices
(`3 * 31 - 6 = 87`). -/
example : Jung.jungGraph.edgeFinset.card = 87 := by decide +kernel

/-- The degrees of the triangulation range from 4 to 7. -/
example : ∀ v : Fin 31, 4 ≤ Jung.jungGraph.degree v ∧ Jung.jungGraph.degree v ≤ 7 := by
  decide +kernel

end MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
