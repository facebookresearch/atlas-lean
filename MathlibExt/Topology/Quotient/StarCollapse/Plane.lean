/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.StarCollapse.Quotient
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-!
# Four planar collapses: segment, disk, square and finite star
-/

public noncomputable section
open Set Metric NormedSpace Function
open scoped Convex
namespace Topology.StarCollapse

-- The norm on the complex plane is Euclidean, not the product supremum norm.
@[expose]
def square : Set ℂ := Complex.equivRealProdCLM ⁻¹' ((Icc (0 : ℝ) 1) ×ˢ (Icc (0 : ℝ) 1))

lemma square_mem (z : ℂ) : z ∈ square ↔ z.re ∈ Icc 0 1 ∧ z.im ∈ Icc 0 1 := Iff.rfl

private lemma square_compact : IsCompact square :=
  Complex.equivRealProdCLM.toHomeomorph.isProperMap.isCompact_preimage
    (isCompact_Icc.prod isCompact_Icc)

private lemma square_convex : Convex ℝ square :=
  ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).linear_preimage
    Complex.equivRealProdCLM.toLinearEquiv.toLinearMap

private lemma compact_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a z : E) :
    IsCompact [a -[ℝ] z] := by
  rw [segment_eq_image']; exact isCompact_Icc.image (continuous_const.add
    (continuous_id.smul continuous_const))

local notation "planeQuot[" A "]" => Quot (fun x y : ℂ => x = y ∨ x ∈ A ∧ y ∈ A)

/-- **Four planar quotients that are homeomorphic to the plane.**
In the plane, collapse any one of the following to a point: a closed segment, the round closed
unit disk, the closed unit square, or the union of a finite nonempty family of segments with a
common endpoint. In every case the quotient, with no other identifications, is homeomorphic to
the plane.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.5(1–5), printed p. 120, for the segment $I=[0,1]$, the disk $D^2$, the square
$I^2$ and a union of several segments with a common endpoint. Arbitrary, possibly degenerate,
segments and tips are derived here. -/
theorem planar_models {ι : Type*} [Finite ι] [Nonempty ι] (a b : ℂ) (v : ι → ℂ) :
    Nonempty (planeQuot[segment ℝ a b] ≃ₜ ℂ) ∧
    Nonempty (planeQuot[closedBall (0 : ℂ) 1] ≃ₜ ℂ) ∧
    Nonempty (planeQuot[square] ≃ₜ ℂ) ∧
    Nonempty (planeQuot[⋃ i, segment ℝ a (v i)] ≃ₜ ℂ) := by
  have seg (z : ℂ) := (convex_segment a z (𝕜 := ℝ)).starConvex (left_mem_segment ..)
  have hd : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hq : (0 : ℂ) ∈ square := by simp [square_mem]
  have hstar := starConvex_iUnion (fun i => seg (v i))
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hm : a ∈ ⋃ i, segment ℝ a (v i) := mem_iUnion.mpr ⟨i, left_mem_segment ..⟩
  exact ⟨⟨quotientHomeomorph (seg b) (left_mem_segment ..) (compact_segment ..)
      _ (fun _ _ => Iff.rfl)⟩,
    ⟨quotientHomeomorph ((convex_closedBall ..).starConvex hd) hd (isCompact_closedBall ..)
      _ (fun _ _ => Iff.rfl)⟩,
    ⟨quotientHomeomorph (square_convex.starConvex hq) hq square_compact _ (fun _ _ => Iff.rfl)⟩,
    ⟨quotientHomeomorph hstar hm (isCompact_iUnion fun i => compact_segment a (v i))
      _ (fun _ _ => Iff.rfl)⟩⟩

end Topology.StarCollapse
