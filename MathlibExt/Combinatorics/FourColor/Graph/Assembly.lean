/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourColor.Graph.Reduction
public import MathlibExt.Combinatorics.FourColor.Graph.Rotation

/-!
# From planar hypermaps to graphs without `K₅` and `K₃,₃` minors

Assuming the four color theorem for planar bridgeless hypermaps and the existence of a planar
rotation system for every 3-connected graph without `K₅` and `K₃,₃` minors, every finite simple
graph without such minors is 4-colorable. The proof is by strong induction on the number of
vertices: a graph that is not 3-connected is colored through
`colorable_of_not_isVertexConnected_three`, and a 3-connected one through its planar rotation
system and the dual hypermap.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open SimpleGraph

/-- **Graphs without $K_5$ and $K_{3,3}$ minors are 4-colorable**, given the four color theorem
for planar bridgeless hypermaps and planar rotation systems for 3-connected graphs without such
minors. -/
theorem colorable_of_isPlanar_of_rotationSystem
    (h : ∀ M : Hypermap, M.Planar → M.Bridgeless → M.FourColorable)
    (hK : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsVertexConnected 3 → IsPlanar G → ∃ R : RotationSystem G, R.toHypermap.Planar)
    {V : Type} [Finite V] (G : SimpleGraph V) (hp : IsPlanar G) : G.Colorable 4 := by
  have := Fintype.ofFinite V
  suffices key : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → IsPlanar G → G.Colorable 4 from key _ V G rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hn hp
    classical
    by_cases h3 : G.IsVertexConnected 3
    · obtain ⟨R, hR⟩ := hK V G h3 hp
      exact R.colorable_of_planar h hR
    · exact colorable_of_not_isVertexConnected_three G
        (fun W _ H hW hm => ih _ (hn ▸ hW) W H rfl (hp.of_isMinor hm)) h3

end MetaMathlibExt.FourColor
