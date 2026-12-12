/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Finset.Basic

@[expose] public section

namespace MathlibExt.Geometry.DirectedYaoGraphWanted

noncomputable def directionAngle (startInclusive : Bool) (axis : ℝ) (u v : ℂ) : ℝ :=
  if startInclusive then
    toIcoMod Real.two_pi_pos 0 ((v - u).arg - axis)
  else
    toIocMod Real.two_pi_pos 0 ((v - u).arg - axis)

def inSector (k : ℕ) (startInclusive : Bool) (axis : ℝ) (u v : ℂ) (j : Fin k) : Prop :=
  let angle := directionAngle startInclusive axis u v
  let width := 2 * Real.pi / (k : ℝ)
  if startInclusive then
    angle ∈ Set.Ico ((j : ℝ) * width) (((j : ℝ) + 1) * width)
  else
    angle ∈ Set.Ioc ((j : ℝ) * width) (((j : ℝ) + 1) * width)

/-- **Directed Yao graph on planar points.** For a positive integer `k`, a finite set `P` of
points in the Euclidean plane `ℂ`, a common polar axis of angle `axis`, one boundary convention
`startInclusive`, and an injective ranking `rank : P → ℕ`, the directed Yao graph `Y_k(P)`
has vertex set `P`. Its arc relation contains `u → v` exactly when `u ≠ v` and, in one of the
`k` sectors about `u` of angle `2π/k`, `v` minimizes the Euclidean distance `‖v - u‖` among
points of `P` other than `u`, and has the smallest rank among points at that minimum distance.
Thus each nonempty sector contributes exactly one outgoing arc and an empty sector contributes
none. The same `rank`, `axis`, and boundary convention are used at every vertex.

When `startInclusive = true`, sector `j` uses `[j·2π/k, (j+1)·2π/k)` with angles reduced to
`[0, 2π)` relative to `axis`. When `startInclusive = false`, it uses
`(j·2π/k, (j+1)·2π/k]` with angles reduced to `(0, 2π]`. In both cases every nonzero direction
belongs to exactly one sector. The distance is Euclidean, not distance to a bisector projection.

Sources: J. Li and W. Zhan, *Almost All Even Yao-Yao Graphs Are Spanners*, ESA 2016, §1,
pp. 62:1–62:2, https://doi.org/10.4230/LIPIcs.ESA.2016.62; Y. Jin, J. Li and W. Zhan,
*Odd Yao-Yao Graphs are Not Spanners*, SoCG 2018, Definition 2 and §1,
https://doi.org/10.4230/LIPIcs.SoCG.2018.49. -/
public def_wanted directedYaoGraph (k : ℕ) (hk : 0 < k) (P : Finset ℂ)
    (axis : ℝ) (startInclusive : Bool) (rank : ↥P → ℕ) (htie : Function.Injective rank) :
    {G : Set (↥P × ↥P) // ∀ u v : ↥P,
      (u, v) ∈ G ↔ u ≠ v ∧ ∃ j : Fin k,
        inSector k startInclusive axis u v j ∧
        ∀ w : ↥P, w ≠ u → inSector k startInclusive axis u w j →
          ‖(v : ℂ) - (u : ℂ)‖ ≤ ‖(w : ℂ) - (u : ℂ)‖ ∧
          (‖(v : ℂ) - (u : ℂ)‖ = ‖(w : ℂ) - (u : ℂ)‖ → rank v ≤ rank w)}

end MathlibExt.Geometry.DirectedYaoGraphWanted
