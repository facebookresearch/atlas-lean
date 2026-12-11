/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourColor.Graph.FourColorOfHypermap

/-! # Checks for the graph side of the four color theorem -/

namespace MetaMathlibExt.FourColor

open SimpleGraph

-- `K₅` and `K₃,₃` contain themselves as minors, so neither satisfies `IsPlanar`.
example : HasK5Minor (⊤ : SimpleGraph (Fin 5)) := (hasK5Minor_iff _).mpr (IsMinor.refl _)

example : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := fun h =>
  h.1 ((hasK5Minor_iff _).mpr (IsMinor.refl _))

example : ¬ IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := fun h =>
  h.2 ((hasK33Minor_iff _).mpr (IsMinor.refl _))

-- `K₅` is a minor of `K₆`, so `K₆` has a `K₅` minor as well.
example : HasK5Minor (⊤ : SimpleGraph (Fin 6)) :=
  (hasK5Minor_iff _).mpr (IsMinor.of_injective
    ⟨Fin.castSucc, fun h => (Fin.castSucc_injective 5).ne h⟩ (Fin.castSucc_injective 5))

-- The base case of Kuratowski's induction: `K₄` has a planar rotation system.
example : ∃ R : RotationSystem (⊤ : SimpleGraph (Fin 4)), R.toHypermap.Planar :=
  exists_planar_of_complete 4 (by omega) le_rfl (Fin 4) ⊤ rfl fun _ _ h => h

-- A planar rotation system of `K₄` satisfies the Euler formula with one component.
example (R : RotationSystem (⊤ : SimpleGraph (Fin 4))) (hR : R.toHypermap.Planar) :
    R.toHypermap.eulerLhs = R.toHypermap.eulerRhs :=
  (Hypermap.planar_iff_eulerLhs_eq _).mp hR

-- Every rotation system of `K₄` has one cycle per vertex.
example (R : RotationSystem (⊤ : SimpleGraph (Fin 4))) : numOrbits R.rot = 4 :=
  R.numOrbits_rot fun v => ⟨v + 1, by simp⟩

-- Contracting an edge of `K₄` leaves a complete graph on three vertices.
example : (contractEdge (⊤ : SimpleGraph (Fin 4)) 0 1).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ :=
  (contractEdge_adj_merged (G := ⊤) (by decide)).mpr ⟨by decide, Or.inl (by decide)⟩

example : IsMinor (contractEdge (⊤ : SimpleGraph (Fin 4)) 0 1) (⊤ : SimpleGraph (Fin 4)) :=
  isMinor_contractEdge (G := ⊤) (by decide)

end MetaMathlibExt.FourColor
