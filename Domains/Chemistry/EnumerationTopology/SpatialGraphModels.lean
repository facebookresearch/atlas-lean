/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tame spatial graphs in `ℝ³`

Polygonal (hence tame) embeddings of finite simple graphs in `ℝ³`, orientation-reversing
homeomorphisms, labeled topological achirality, Gauss linking numbers of edge cycles, and
unknottedness. Embeddings in `S³` reduce to `ℝ³` for these notions, as stated in the sources.

## References

E. Flapan, *When Topology Meets Chemistry*, Cambridge University Press, 2000,
https://doi.org/10.1017/cbo9780511626272.
-/

@[expose] public section

namespace Domains.Chemistry.EnumerationTopology

/-- Euclidean `3`-space as coordinate vectors (product topology). -/
abbrev R3 : Type := Fin 3 → ℝ

/-- `γ` is polygonal on `[0, 1]`: affine on each interval of a partition
`0 = t₀ < ⋯ < t_{k+1} = 1`. -/
def IsPolygonalPath (γ : ℝ → R3) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 2) → ℝ), t 0 = 0 ∧ t (Fin.last (k + 1)) = 1 ∧ StrictMono t ∧
    ∀ i : Fin (k + 1), ∀ s ∈ Set.Icc (t i.castSucc) (t i.succ),
      γ s = γ (t i.castSucc) + ((s - t i.castSucc) / (t i.succ - t i.castSucc)) •
        (γ (t i.succ) - γ (t i.castSucc))

/-- A tame (polygonal) spatial embedding of `Γ` in `ℝ³`: injective vertex positions and, for each
ordered adjacent pair, a simple polygonal arc on `[0, 1]` from `u` to `v`, the reverse arc for
`v` to `u`; arc interiors avoid all vertices and arcs of distinct edges meet only at vertices. -/
structure SpatialGraph {V : Type} (Γ : SimpleGraph V) where
  /-- Vertex positions. -/
  vertex : V → R3
  /-- The arc of the oriented edge `u → v`, parametrized on `[0, 1]`. -/
  arc : V → V → ℝ → R3
  vertex_injective : Function.Injective vertex
  arc_polygonal : ∀ u v, Γ.Adj u v → IsPolygonalPath (arc u v)
  arc_zero : ∀ u v, Γ.Adj u v → arc u v 0 = vertex u
  arc_one : ∀ u v, Γ.Adj u v → arc u v 1 = vertex v
  arc_symm : ∀ u v, Γ.Adj u v → ∀ s, arc v u s = arc u v (1 - s)
  arc_injOn : ∀ u v, Γ.Adj u v → Set.InjOn (arc u v) (Set.Icc 0 1)
  arc_avoids_vertices : ∀ u v, Γ.Adj u v → ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v s ≠ vertex w
  arc_disjoint : ∀ u v u' v', Γ.Adj u v → Γ.Adj u' v' → s(u, v) ≠ s(u', v') →
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1, arc u v s = arc u' v' s' →
      ∃ w, arc u v s = vertex w

namespace SpatialGraph

variable {V : Type} {Γ : SimpleGraph V}

/-- The image `f(Γ) ⊆ ℝ³`. -/
def image (f : SpatialGraph Γ) : Set R3 :=
  Set.range f.vertex ∪ ⋃ u, ⋃ v, ⋃ (_ : Γ.Adj u v), f.arc u v '' Set.Icc 0 1

end SpatialGraph

/-- The reflection `(x, y, z) ↦ (x, y, -z)`. -/
def reflectZ (x : R3) : R3 := fun i => if i = 2 then -x i else x i

/-- `h` is orientation-reversing: isotopic through homeomorphisms (jointly continuous with
inverses on `[0, 1] × ℝ³`) to `reflectZ`. Homeomorphisms of `ℝ³` form two isotopy classes, so
this agrees with local degree `-1`. -/
def IsOrientationReversing (h : R3 ≃ₜ R3) : Prop :=
  ∃ Φ : ℝ → R3 ≃ₜ R3,
    ContinuousOn (fun p : ℝ × R3 => Φ p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set R3)) ∧
    ContinuousOn (fun p : ℝ × R3 => (Φ p.1).symm p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set R3)) ∧
    (∀ x, Φ 0 x = h x) ∧ ∀ x, Φ 1 x = reflectZ x

/-- Topologically achiral with distinctly labeled vertices: some orientation-reversing
homeomorphism preserves `f(Γ)` and fixes every vertex. -/
def SpatialGraph.IsAchiralLabeled {V : Type} {Γ : SimpleGraph V} (f : SpatialGraph Γ) : Prop :=
  ∃ h : R3 ≃ₜ R3, IsOrientationReversing h ∧ h '' f.image = f.image ∧
    ∀ v, h (f.vertex v) = f.vertex v

/-- Triple product `det[a; b; c] = (a × b) · c`. -/
def tripleProduct (a b c : R3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- Euclidean norm. -/
noncomputable def eucNorm (x : R3) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- Gauss double integral of two oriented arcs on `[0, 1]`:
`(4π)⁻¹ ∫∫ det[α', β', α - β] / |α - β|³`. -/
noncomputable def gaussPair (α β : ℝ → R3) : ℝ :=
  (4 * Real.pi)⁻¹ * intervalIntegral (fun s => intervalIntegral (fun t =>
    tripleProduct (deriv α s) (deriv β t) (α s - β t) / eucNorm (α s - β t) ^ 3)
      0 1 MeasureTheory.volume) 0 1 MeasureTheory.volume

/-- Consecutive oriented edges of the cyclic vertex list `c`. -/
def cycleDarts {V : Type} (c : List V) : List (V × V) := c.zip (c.rotate 1)

/-- Gauss linking number of the images of two vertex-disjoint edge cycles. -/
noncomputable def SpatialGraph.cycleLinking {V : Type} {Γ : SimpleGraph V} (f : SpatialGraph Γ)
    (c d : List V) : ℝ :=
  ((cycleDarts c).map fun e =>
    ((cycleDarts d).map fun e' => gaussPair (f.arc e.1 e.2) (f.arc e'.1 e'.2)).sum).sum

/-- The image of an edge cycle. -/
def SpatialGraph.cycleImage {V : Type} {Γ : SimpleGraph V} (f : SpatialGraph Γ) (c : List V) :
    Set R3 :=
  ⋃ e ∈ cycleDarts c, f.arc e.1 e.2 '' Set.Icc 0 1

/-- The unit circle in the plane `z = 0`. -/
def unitCircleXY : Set R3 := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1}

/-- A closed curve is unknotted if a homeomorphism of `ℝ³` maps it onto the planar unit circle. -/
def IsUnknotted (C : Set R3) : Prop := ∃ h : R3 ≃ₜ R3, h '' C = unitCircleXY

end Domains.Chemistry.EnumerationTopology
