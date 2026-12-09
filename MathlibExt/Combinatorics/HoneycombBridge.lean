/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/HoneycombBridgeFiniteness.lean`, lines 12–50
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
Original copyright notice: no holder stated in the source file or `lean/LICENSE`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
This version uses the existing ATLAS vertex and step types and retains only the horizontal
coordinate needed to define the corridor.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Combinatorics.HoneycombLattice

/-!
# Critical honeycomb bridges in strips and corridors

A bridge is a vertex-simple walk from the lower up-vertex at the origin to
any down-vertex at the top of the strip. The critical weight counts listed
vertices, including both ends. A log-corridor bridge also satisfies a bound
on the absolute horizontal coordinate of every vertex.

## References

* OpenAI, *Polynomial vacuum representations and bridge mass for honeycomb walks*,
  September 26, 2026, and the [pinned comparator][comparator], lines 12–50.

[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombBridgeFiniteness.lean#L12-L50
-/

@[expose] public section

namespace Combinatorics.HoneycombBridge

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant

/-- Two vertices are adjacent when a lattice step takes the first to the second. -/
def Adjacent (v w : HoneycombVertex) : Prop := ∃ d : Fin 3, step v d = w

theorem Adjacent.symm {v w : HoneycombVertex} (h : Adjacent v w) : Adjacent w v := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d, step_step v d⟩

/-- A vertex-simple bridge at strip height `h`. Its vertices have layers in `[0,h)`,
it starts at `U₀,₀`, and its last vertex is some `Dᵢ,ₕ₋₁`. -/
structure BridgePath (h : ℕ) where
  /-- The listed vertices, including the endpoints. -/
  vertices : List HoneycombVertex
  /-- The walk has no repeated vertices. -/
  distinct : vertices.Nodup
  /-- Consecutive vertices are adjacent. -/
  connected : vertices.IsChain Adjacent
  /-- The first vertex is the lower up-vertex at the origin. -/
  source : vertices.head? = some origin
  /-- The last vertex is a down-vertex in the top layer. -/
  terminal : ∃ i : ℤ, vertices.getLast? = some ⟨i, (h : ℤ) - 1, true⟩
  /-- Every vertex is in the strip. -/
  inStrip : ∀ v ∈ vertices, 0 ≤ v.y ∧ v.y < (h : ℤ)

/-- The critical activity per listed vertex, `(2 cos (π/8))⁻¹`. -/
noncomputable def criticalActivity : ℝ := (2 * Real.cos (Real.pi / 8))⁻¹

/-- The critical weight of a bridge, with the exponent counting vertices, not edges. -/
noncomputable def weight {h : ℕ} (p : BridgePath h) : ℝ :=
  criticalActivity ^ p.vertices.length

/-- The critical weight multiplied by the number of listed vertices. -/
noncomputable def lengthWeight {h : ℕ} (p : BridgePath h) : ℝ :=
  (p.vertices.length : ℝ) * weight p

/-- A vertex's horizontal coordinate: `i + j/2` on the up side, and `i + j/2 + 1/2`
on the down side. -/
noncomputable def horizontal (v : HoneycombVertex) : ℝ :=
  (v.x : ℝ) + (v.y : ℝ) / 2 + if v.side then 1 / 2 else 0

/-- A bridge lies in the logarithmic corridor if every listed vertex is at horizontal
distance at most `h (log h)^2` from the line of coordinate zero. -/
def InLogCorridor {h : ℕ} (p : BridgePath h) : Prop :=
  ∀ v ∈ p.vertices, |horizontal v| ≤ (h : ℝ) * Real.log (h : ℝ) ^ 2

/-- The bridges whose vertices all lie in the logarithmic corridor. -/
abbrev ConfinedBridgePath (h : ℕ) := {p : BridgePath h // InLogCorridor p}

/-- The total critical weight over all bridges in the strip. -/
noncomputable def stripMass (h : ℕ) : ℝ := ∑' p : BridgePath h, weight p

/-- The total critical weight over just the confined bridges. -/
noncomputable def corridorMass (h : ℕ) : ℝ := ∑' p : ConfinedBridgePath h, weight p.val

end Combinatorics.HoneycombBridge
