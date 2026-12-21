/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ReciprocalScaling.Charts
public import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic

/-!
# Restricting the quotient to the nonfixed locus
-/

public noncomputable section
open Set Function Filter Topology
namespace Topology.ReciprocalScaling
open scoped Topology.ReciprocalScaling

/-- **Punctured plane.** The points $(x,y)$ whose orbit is not `tip`, that is, the points other
than the origin. -/
abbrev FreePlane := {p : ℝ × ℝ // label p.1 p.2 ≠ tip}

lemma free_plane_read (x y : ℝ) : label x y ≠ tip ↔ (x,y) ≠ (0,0) := by
  simp [tip,plane_orbits,Prod.mk.injEq]; tauto

/-- **Projection of the punctured plane.** A point of `FreePlane` goes to its orbit in
`Punctured`. -/
@[expose]
def freeProjection (p : FreePlane) : Punctured := ⟨label p.val.1 p.val.2,p.property⟩

lemma free_open_projection : IsOpenQuotientMap freeProjection :=
  project_open.restrictPreimage {tip}ᶜ

lemma free_relation (a b : FreePlane) : freeProjection a = freeProjection b ↔
    ∃ t : ℝˣ, t • b.val = a.val := by
  rw [Subtype.ext_iff]; exact Quotient.eq

/-- **Reciprocal scaling of the punctured plane has the two-origin chart space as quotient.**
Restrict the orbit relation to the plane minus the origin and use its inherited topology.
The quotient is canonically homeomorphic to the original orbit space with the fixed orbit
deleted. The projection is open, and the homeomorphism keeps the orbit of each point marked.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
def free_quotient :
    Quotient ((MulAction.orbitRel ℝˣ (ℝ × ℝ)).comap (Subtype.val : FreePlane → _)) ≃ₜ
      Punctured := by
  let f : C(FreePlane,Punctured) := ⟨freeProjection,free_open_projection.continuous⟩
  let e := Homeomorph.Quotient.congrRight (r := (MulAction.orbitRel ℝˣ (ℝ × ℝ)).comap
    (Subtype.val : FreePlane → _)) (r' := Setoid.ker f) (fun a b => (free_relation a b).symm)
  exact e.trans (free_open_projection.isQuotientMap : IsQuotientMap f).homeomorph

lemma free_quotient_read (a : FreePlane) : free_quotient (Quotient.mk _ a) = freeProjection a := by
  unfold free_quotient; rfl

lemma horizontal_specializes : horizontal 0 ⤳ tip :=
  specializes_iff_forall_open.mpr (fun _ op h => (zero_forces op h).1)
lemma vertical_specializes : vertical 0 ⤳ tip :=
  specializes_iff_forall_open.mpr (fun _ op h => (zero_forces op h).2)

lemma inseparate_axes : ¬ Disjoint (𝓝 (left 0)) (𝓝 (right 0)) := by
  have a := (left_open.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have b : Filter.Tendsto left (𝓝[≠] 0) (𝓝 (right 0)) := by
    apply ((right_open.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    exact ((doubled_line.2.2.2 u u).mpr ⟨rfl,hu⟩).symm
  intro dis; exact a.not_tendsto dis b

/-- **Deleting the fixed orbit changes the reciprocal quotient from non-T₁ to T₁, not Hausdorff.**
In the full plane quotient the origin orbit is in the closure of each punctured-axis orbit.
In the punctured quotient all singletons are closed, but the two distinct axis points cannot
be separated by disjoint open neighborhoods.

Source: Derived here in connection with the line action posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.5x, printed p. 158.
-/
theorem separation : ¬ T1Space Orbit ∧ T1Space Punctured ∧ ¬ T2Space Punctured := by
  refine ⟨fun _ => horizontal_tip 0 horizontal_specializes.eq,⟨fun q => ?_⟩,fun _ => ?_⟩
  · apply doubled_line.1.isQuotientMap.isClosed_preimage.mp
    apply isClosed_sum_iff.mpr
    refine ⟨Set.Subsingleton.isClosed ?_,Set.Subsingleton.isClosed ?_⟩
    · intro x hx y hy; exact left_open.injective (hx.trans hy.symm)
    · intro x hx y hy; exact right_open.injective (hx.trans hy.symm)
  · have n : left 0 ≠ right 0 := fun h => ((doubled_line.2.2.2 0 0).mp h).2 rfl
    exact inseparate_axes (t2Space_iff_disjoint_nhds.mp ‹_› n)

end Topology.ReciprocalScaling
