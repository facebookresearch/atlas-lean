/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.FiberBundle.GrassmannOrthogonalChart
public import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Tactic

/-! # Principal charts for the real frame-to-plane projection -/
noncomputable section
open Set Function Topology RealGrassmannian
open scoped Matrix

namespace GrassmannFrame
variable {k n : ℕ}
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "V" k:arg n:arg => {v : Fin k → E n // Orthonormal ℝ v}
local notation "O" k:arg => Matrix.orthogonalGroup (Fin k) ℝ
variable (u : V k n)

private lemma apply_restore (P : patch u) (U : O k) : chart u ⟨rotate (localFrame u P) U,
    show plane (rotate (localFrame u P) U) ∈ patch u by
      rw [rotate_plane, localFrame_plane]; exact P.property⟩ = (P, U) := by
  convert (chart u).apply_symm_apply (P, U) using 2
  exact Subtype.ext (chart_restore u P U).symm

/-- **Frame coordinates respect orthogonal multiplication on the right.**
Rotating a frame without changing its plane leaves the local base coordinate fixed and
multiplies its local orthogonal matrix on the right by the specified matrix.

Source: Derived here for the real frame bundle in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem equivariant (z : plane ⁻¹' patch u) (U : O k) :
    chart u ⟨rotate z.val U, show plane (rotate z.val U) ∈ patch u by
      rw [rotate_plane]; exact z.property⟩ =
      ((chart u z).1, (chart u z).2 * U) := by
  generalize h : chart u z = p; obtain ⟨P, W⟩ := p
  have hz := congrArg (fun w : (patch u) × O k ↦ ((chart u).symm w).val) h
  simp only [Homeomorph.symm_apply_apply, chart_restore] at hz
  convert apply_restore u P (W * U) using 2
  apply Subtype.ext; change rotate z.val U = _; rw [hz, rotate_mul]

/-- **The change between Grassmann frame charts multiplies on the left.**
At a plane belonging to two patches, take the matrix of the first local section in the
second local frame. Left multiplication by that matrix changes first-chart coordinates
to second-chart coordinates.

Source: Derived here for the real frame bundle in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem chart_change (w : V k n) (P : patch u) (h : P.val ∈ patch w) (U : O k) :
    let z := localFrame u P
    let source : plane ⁻¹' patch w :=
      ⟨z, show plane z ∈ patch w by simpa only [z, localFrame_plane] using h⟩
    let v := ((chart u).symm (P, U)).val
    let moved : plane ⁻¹' patch w :=
      ⟨v, show plane v ∈ patch w by
        change plane (((chart u).symm (P, U)).val) ∈ patch w
        rw [chart_restore, rotate_plane, localFrame_plane]; exact h⟩
    (chart w moved).2 = (chart w source).2 * U := by
  intro z source v moved
  have eq := congrArg Prod.snd (equivariant w source U)
  have same : moved = (⟨rotate source.val U, show plane (rotate source.val U) ∈ patch w by
    rw [rotate_plane]; exact source.property⟩ : plane ⁻¹' patch w) :=
      Subtype.ext (chart_restore u P U)
  rw [same]; exact eq

public def trivialization : Bundle.Trivialization (O k) (plane (k := k) (n := n)) := by
  classical
  let F (v : V k n) : RealGrassmannian k n × O k := if h : plane v ∈ patch u then
    (plane v, (chart u ⟨v, h⟩).2) else (plane v, 1)
  let B (p : RealGrassmannian k n × O k) : V k n := if h : p.1 ∈ patch u then
    ((chart u).symm (⟨p.1, h⟩, p.2)).val else u
  let S := plane ⁻¹' patch u
  let T := patch u ×ˢ (univ : Set (O k))
  have fr (v : S) : F v.val = ((chart u v).1.val, (chart u v).2) := by
    have h : plane v.val ∈ patch u := v.property
    simp [F, h, chart_fst]
  have br (p : T) : B p.val = ((chart u).symm (⟨p.val.1, p.property.1⟩, p.val.2)).val := by
    simp [B, p.property.1]
  refine { toFun := F, invFun := B, source := S, target := T,
           map_source' := ?_, map_target' := ?_, left_inv' := ?_, right_inv' := ?_,
           open_source :=
             (patch_open u).preimage continuous_plane, open_target :=
             (patch_open u).prod isOpen_univ,
           continuousOn_toFun := ?_, continuousOn_invFun := ?_, baseSet := patch u,
           open_baseSet := patch_open u, source_eq := rfl, target_eq := rfl, proj_toFun := ?_ }
  · intro v h; rw [fr ⟨v, h⟩]; exact ⟨(chart u ⟨v, h⟩).1.property, mem_univ _⟩
  · intro p h; rw [br ⟨p, h⟩]; exact ((chart u).symm (⟨p.1, h.1⟩, p.2)).property
  · intro v h; rw [fr ⟨v, h⟩]; simp [B, (chart u ⟨v, h⟩).1.property]
  · intro p h; rw [br ⟨p, h⟩, fr ((chart u).symm (⟨p.1, h.1⟩, p.2)), (chart u).apply_symm_apply]
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (((continuous_subtype_val.comp (chart u).continuous.fst).prodMk
      (chart u).continuous.snd)).congr (fun v ↦ (fr v).symm)
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp ((chart u).symm.continuous.comp
      (((continuous_fst.comp continuous_subtype_val).subtype_mk (fun p : T ↦ p.property.1)).prodMk
      (continuous_snd.comp continuous_subtype_val)))).congr (fun p ↦ (br p).symm)
  · intro v h; exact (congrArg Prod.fst (fr ⟨v, h⟩)).trans (chart_fst ..)

public theorem trivialization_base : (trivialization u).baseSet = patch u := by rfl

public theorem trivialization_apply (v : V k n) (h : plane v ∈ patch u) :
    trivialization u v = (plane v, (chart u ⟨v, h⟩).2) := by
  classical
  change (if h' : plane v ∈ patch u then _ else _) = _; rw [dite_eq_left h]

/-- **Every finite real plane has a local frame bundle chart.**
Every real $k$-plane in $n$ coordinates has a reference orthonormal frame and an open
local bundle trivialization with fiber the orthogonal group. Its local section returns
the reference frame over that plane.

Source: Follows A. Hatcher, *Algebraic Topology*, author's online edition, §4.2,
Example 4.53, pp. 381–382, for the finite real frame-to-plane bundle
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem principal (P : RealGrassmannian k n) : ∃ u : V k n,
    plane u = P ∧ ∃ h : P ∈ patch u, P ∈ (trivialization u).baseSet ∧ localFrame u ⟨P, h⟩ = u := by
  obtain ⟨u, rfl⟩ := plane_onto P
  refine ⟨u, rfl, patch_base u, ?_, localFrame_at_base u⟩
  rw [trivialization_base]; exact patch_base u

end GrassmannFrame
end
