/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ReingoldTransform
public meta import MathlibExt.Combinatorics.ReingoldTransform

/-! Tests for Reingold's family of rotation maps. -/

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

namespace MathlibExtTest.Combinatorics.ReingoldTransform

/-- The single-vertex rotation map with one label. -/
def point : RotationMap Unit Unit where
  rot p := p
  rot_rot _ := rfl

/-- The rotation map on `Fin 3` with labels `Bool × Bool`: `(true, true)` steps forward
cyclically, `(false, false)` backward, the other two labels are loops. -/
def cycle3 : RotationMap (Fin 3) (Bool × Bool) where
  rot p := match p.2 with
    | (true, true) => (p.1 + 1, (false, false))
    | (false, false) => (p.1 - 1, (true, true))
    | l => (p.1, l)
  rot_rot := by decide

/-- The labels of `cycle3²`, used as the vertices of the small graph. -/
abbrev K16 := (Bool × Bool) × (Bool × Bool)

/-- A rotation map on `K16` with labels `Bool`: `true` swaps the two halves, `false` is a loop. -/
def swap16 : RotationMap K16 Bool where
  rot p := if p.2 then ((p.1.2, p.1.1), true) else p
  rot_rot := by decide

-- One level, with `e` the identity: from `(v, k)`, the label `(false, _)` keeps `k`, and the step
-- of `cycle3²` follows the two labels of `cycle3` stored in `k`.
#guard ReingoldVertex.base 1 ((reingoldFamily cycle3 swap16 (Equiv.refl K16) 1).walkEnd
  ((0 : Fin 3), (((true, true), (true, true)) : K16)) [(false, false)]) = 2
#guard ReingoldVertex.base 1 ((reingoldFamily cycle3 swap16 (Equiv.refl K16) 1).walkEnd
  ((0 : Fin 3), (((true, true), (false, false)) : K16)) [(false, true)]) = 0
#guard ReingoldVertex.base 1 ((reingoldFamily cycle3 swap16 (Equiv.refl K16) 1).walkEnd
  ((0 : Fin 3), (((false, false), (false, false)) : K16)) [(false, true), (false, true)]) = 0

/-- Walks of the family project to walks of the base graph. -/
example (x : ReingoldVertex (Fin 3) K16 2) (ls : List (Bool × Bool)) :
    ∃ ls₀, cycle3.walkEnd (ReingoldVertex.base 2 x) ls₀ =
      ReingoldVertex.base 2 ((reingoldFamily cycle3 swap16 (Equiv.refl K16) 2).walkEnd x ls) :=
  exists_walkEnd_base 2 x ls

/-- The vertex count `|V| |K|^t`. -/
example : Fintype.card (ReingoldVertex (Fin 3) K16 2) = 768 := by
  rw [card_reingoldVertex]; rfl

/-- A rotation map on a single vertex is a `(1, D, λ)`-graph for every `λ ≥ 0`. -/
theorem unit_isNDLambdaGraph {L : Type*} [Fintype L] (G : RotationMap Unit L) {lam : ℝ}
    (h : 0 ≤ lam) : G.IsNDLambdaGraph lam := by
  refine ⟨h, fun x hx => ?_⟩
  have : x = 0 := by funext u; simpa using hx
  subst this
  simp

/-- The square of the single vertex, as a base graph with labels `Unit × Unit`. -/
example (e : (Unit × Unit) × (Unit × Unit) ≃ Unit) :
    (reingoldFamily point.square point e 3).IsNDLambdaGraph (1 / 2) :=
  isNDLambdaGraph_reingoldFamily_half (N := 1)
    (unit_isNDLambdaGraph point (lam := 1 / 16) (by norm_num)) le_rfl one_pos
    (unit_isNDLambdaGraph _ (by norm_num))
    (by simp [Nat.clog_of_right_le_one])

end MathlibExtTest.Combinatorics.ReingoldTransform
