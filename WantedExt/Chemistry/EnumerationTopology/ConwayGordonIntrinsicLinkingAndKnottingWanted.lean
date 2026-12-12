/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.SpatialGraphModels
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Data.Fin.VecNotation

/-! # Conway–Gordon intrinsic linking of `K₆` and knotting of `K₇` -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- The `10` unordered pairs of vertex-disjoint triangles of `K₆` (triangle through `0` first). -/
def k6TrianglePairs : List (List (Fin 6) × List (Fin 6)) :=
  [([0, 1, 2], [3, 4, 5]), ([0, 1, 3], [2, 4, 5]), ([0, 1, 4], [2, 3, 5]), ([0, 1, 5], [2, 3, 4]),
   ([0, 2, 3], [1, 4, 5]), ([0, 2, 4], [1, 3, 5]), ([0, 2, 5], [1, 3, 4]), ([0, 3, 4], [1, 2, 5]),
   ([0, 3, 5], [1, 2, 4]), ([0, 4, 5], [1, 2, 3])]

/-- A tame knot given by a `1`-periodic loop `γ : ℝ → ℝ³`, polygonal on `[0, 1]` and injective
on `[0, 1)`. -/
def IsPLKnot (γ : ℝ → R3) : Prop :=
  (∀ s, γ (s + 1) = γ s) ∧ IsPolygonalPath γ ∧ Set.InjOn γ (Set.Ico 0 1)

/-- The image of a knot loop. -/
def knotImage (γ : ℝ → R3) : Set R3 := γ '' Set.Icc 0 1

/-- The point `c + r • (x, y, z)` of the crossing box with center `c` and half-side `r`. -/
def boxPt (c : R3) (r x y z : ℝ) : R3 := c + r • ![x, y, z]

/-- The open crossing box `{p | ∀ i, |p i - c i| < r}`. -/
def openBox (c : R3) (r : ℝ) : Set R3 := {p | ∀ i, |p i - c i| < r}

/-- The straight arc `t ↦ p + t • (q - p)`, used on `[0, 1]`. -/
def segArc (p q : R3) (t : ℝ) : R3 := p + t • (q - p)

/-- `γ` on `[a, b]`, reparametrized affinely on `[0, 1]`. -/
def subArc (γ : ℝ → R3) (a b t : ℝ) : R3 := γ (a + t * (b - a))

/-- The affine coordinate `2 (s - a) / (b - a) - 1`, from `-1` at `s = a` to `1` at `s = b`. -/
noncomputable def crossCoord (a b s : ℝ) : ℝ := 2 * (s - a) / (b - a) - 1

/-- The tent height `h (1 - |u|)`: `0` at `u = ±1` and `h` at `u = 0`. -/
noncomputable def tentHeight (h u : ℝ) : ℝ := h * (1 - |u|)

/-- A standard crossing change between tame knots `γ₊` and `γ₋`. For parameters in `[0, 1]`
outside `[s₁, s₂] ∪ [s₃, s₄]` they agree and avoid the open box of center `c` and half-side `r`.
On `[s₁, s₂]` both cross the box in the `+x` direction along the plane `y = 0` by a two-segment
tent from height `0` at `x = ∓r` to height `r / 2` (for `γ₊`) or `-r / 2` (for `γ₋`) at the
center; on `[s₃, s₄]` both cross it in the `+y` direction along `x = 0` by a tent to height
`-r / 2` (for `γ₊`) or `r / 2` (for `γ₋`). The two knots coincide at the four box-boundary points
`s₁, s₂, s₃, s₄`, where the height is `0`. Seen from `+z`, `γ₊` has a positive and `γ₋` a
negative crossing. Every crossing change of tame knots is ambient isotopic to one of this form. -/
def IsCrossingChange (γp γm : ℝ → R3) (c : R3) (r s₁ s₂ s₃ s₄ : ℝ) : Prop :=
  IsPLKnot γp ∧ IsPLKnot γm ∧ 0 < r ∧ 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ < s₃ ∧ s₃ < s₄ ∧ s₄ < 1 ∧
  (∀ s ∈ Set.Icc (0 : ℝ) 1, s ∉ Set.Icc s₁ s₂ → s ∉ Set.Icc s₃ s₄ →
    γp s = γm s ∧ γp s ∉ openBox c r) ∧
  (∀ s ∈ Set.Icc s₁ s₂,
    γp s = boxPt c r (crossCoord s₁ s₂ s) 0 (tentHeight (1 / 2) (crossCoord s₁ s₂ s)) ∧
    γm s = boxPt c r (crossCoord s₁ s₂ s) 0 (tentHeight (-1 / 2) (crossCoord s₁ s₂ s))) ∧
  ∀ s ∈ Set.Icc s₃ s₄,
    γp s = boxPt c r 0 (crossCoord s₃ s₄ s) (tentHeight (-1 / 2) (crossCoord s₃ s₄ s)) ∧
    γm s = boxPt c r 0 (crossCoord s₃ s₄ s) (tentHeight (1 / 2) (crossCoord s₃ s₄ s))

/-- `lk(L₀)` for the oriented smoothing `L₀` of the crossing of `γ₊`. Its components are `γ₊` on
`[s₄, s₁ + 1]`, closed by the polygonal arc in the plane `z = 0` from `γ₊ s₁` (box point
`(-1, 0, 0)`) through `(-1/2, 1/2, 0)` to `γ₊ s₄` (`(0, 1, 0)`), in the part `x < 0 < y` of the
box, and `γ₊` on `[s₂, s₃]`, closed by the arc in `z = 0` from `γ₊ s₃` (`(0, -1, 0)`) through
`(1/2, -1/2, 0)` to `γ₊ s₂` (`(1, 0, 0)`), in the part `y < 0 < x`. The Gauss integral is summed
over all pairs of arcs of the two components. -/
noncomputable def smoothingLinking (γ : ℝ → R3) (c : R3) (r s₁ s₂ s₃ s₄ : ℝ) : ℝ :=
  let compA : List (ℝ → R3) :=
    [subArc γ s₄ (s₁ + 1),
      segArc (boxPt c r (-1) 0 0) (boxPt c r (-1 / 2) (1 / 2) 0),
      segArc (boxPt c r (-1 / 2) (1 / 2) 0) (boxPt c r 0 1 0)]
  let compB : List (ℝ → R3) :=
    [subArc γ s₂ s₃,
      segArc (boxPt c r 0 (-1) 0) (boxPt c r (1 / 2) (-1 / 2) 0),
      segArc (boxPt c r (1 / 2) (-1 / 2) 0) (boxPt c r 1 0 0)]
  (compA.map fun α => (compB.map fun β => gaussPair α β).sum).sum

/-- `a` is the second Conway coefficient `a₂` on tame knots. It takes equal values on knots
related by a homeomorphism of `ℝ³` (ambient isotopy invariance, together with the invariance of
`a₂` under mirroring and reversal), vanishes on the unknot, and satisfies the Conway skein
relation `a₂(K₊) - a₂(K₋) = lk(L₀)` for every standard crossing change. -/
def IsConwayA2 (a : Set R3 → ℤ) : Prop :=
  (∀ γ δ : ℝ → R3, IsPLKnot γ → IsPLKnot δ →
    (∃ h : R3 ≃ₜ R3, h '' knotImage γ = knotImage δ) → a (knotImage γ) = a (knotImage δ)) ∧
  (∀ γ : ℝ → R3, IsPLKnot γ → IsUnknotted (knotImage γ) → a (knotImage γ) = 0) ∧
  ∀ (γp γm : ℝ → R3) (c : R3) (r s₁ s₂ s₃ s₄ : ℝ), IsCrossingChange γp γm c r s₁ s₂ s₃ s₄ →
    ((a (knotImage γp) - a (knotImage γm) : ℤ) : ℝ) = smoothingLinking γp c r s₁ s₂ s₃ s₄

/-- Conway–Gordon. (1) For every tame `K₆`, the Gauss linking numbers of the `10` pairs of
disjoint triangles are integers with odd sum, so some pair has odd linking number. (2) `a₂` exists
and is unique on tame knots; for every tame `K₇` and every such `a₂`, the sum of `a₂` over the
`360` Hamiltonian cycles (listed from vertex `0`, one orientation each) is odd; and some
Hamiltonian cycle is knotted.

Sources: J. H. Conway and C. McA. Gordon, *Knots and links in spatial graphs*, J. Graph Theory 7
(1983), 445–453, https://doi.org/10.1002/jgt.3190070410; E. Flapan, *When Topology Meets
Chemistry*, Cambridge University Press, 2000, https://doi.org/10.1017/cbo9780511626272. -/
public theorem_wanted conway_gordon_intrinsic_linking_and_knotting :
    (∀ f : SpatialGraph (⊤ : SimpleGraph (Fin 6)),
      (∀ p ∈ k6TrianglePairs, ∃ z : ℤ, f.cycleLinking p.1 p.2 = z) ∧
      (∃ z : ℤ, Odd z ∧ (k6TrianglePairs.map fun p => f.cycleLinking p.1 p.2).sum = z) ∧
      ∃ p ∈ k6TrianglePairs, ∃ z : ℤ, Odd z ∧ f.cycleLinking p.1 p.2 = z) ∧
    (∃ a : Set R3 → ℤ, IsConwayA2 a) ∧
    (∀ a b : Set R3 → ℤ, IsConwayA2 a → IsConwayA2 b → ∀ γ : ℝ → R3, IsPLKnot γ →
      a (knotImage γ) = b (knotImage γ)) ∧
    ∀ f : SpatialGraph (⊤ : SimpleGraph (Fin 7)),
      (∀ a : Set R3 → ℤ, IsConwayA2 a →
        Odd (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => σ 0 = 0 ∧ σ 1 < σ 6),
          a (f.cycleImage (List.ofFn σ)))) ∧
      ∃ σ : Equiv.Perm (Fin 7), ¬ IsUnknotted (f.cycleImage (List.ofFn σ))

end WantedExt.Chemistry.EnumerationTopology
