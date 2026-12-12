/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.BasedSphereMaps

/-!
# Based sphere map tests

The pullback of the constant based map represents the identity loop. In degree one, equality of
pullbacks detects a homotopy fixing the basepoint, and every loop class has a sphere representative.
-/

open ContinuousMap ContinuousMap.BasedHomotopyClass
open scoped Topology unitInterval

namespace MathlibExtTest.BasedSphereMaps

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] (x : X)

example {s : S} (q : C(I^(Fin 2), S)) (hb : ∀ u ∈ Cube.boundary _, q u = s) :
    precompCube x q hb (mk (const S x) (show const S x s = x from rfl)) = (1 : π_ 2 X x) := by
  rw [HomotopyGroup.one_def]
  rfl

private noncomputable abbrev CircleSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

variable {s : CircleSphere} (q : C(I^(Fin 1), CircleSphere)) (hq : Function.Surjective q)
  (hb : ∀ u ∈ Cube.boundary _, q u = s)
  (hk : ∀ u v, q u = q v → u = v ∨ u ∈ Cube.boundary _ ∧ v ∈ Cube.boundary _)

example (g h : C(CircleSphere, X)) (hg : g s = x) (hh : h s = x)
    (he : precompCube x q hb (mk g hg) = precompCube x q hb (mk h hh)) :
    g.HomotopicRel h {s} :=
  Quotient.exact ((precompCube_bijective_sphere 0 x q hq hb hk).injective he)

example (a : π_ 1 X x) :
    ∃ (g : C(CircleSphere, X)) (hg : g s = x), precompCube x q hb (mk g hg) = a := by
  obtain ⟨⟨g⟩, h⟩ := (precompCube_bijective_sphere 0 x q hq hb hk).surjective a
  exact ⟨g.1, g.2, h⟩

end MathlibExtTest.BasedSphereMaps
