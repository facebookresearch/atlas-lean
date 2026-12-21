/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.PolygonalDetours.Shadow
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic

/-!
# One bend valid for a whole countable set of endpoints
-/

public noncomputable section
open Set Metric AffineSubspace Module
namespace Topology.PolygonalDetours

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Admissible common bends.** The points $z$ off every flat $F_i$ such that, for each $p\in P$
and each $i$, the closed segment from $p$ to $z$ misses $F_i$. -/
@[expose]
def bends (P : Set E) (F : ι → AffineSubspace ℝ E) : Set E :=
  (⋂ i, (F i : Set E)ᶜ) ∩ ⋂ k : P × ι, (shadow (F k.2 : Set E) k.1.val)ᶜ

/-- **Membership in `bends`.** A point $z$ is an admissible common bend exactly when it lies on no
flat $F_i$ and every segment $[p,z]$ with $p\in P$ is disjoint from every $F_i$. -/
lemma mem_bends {P : Set E} {F : ι → AffineSubspace ℝ E} {z : E} :
    z ∈ bends P F ↔ (∀ i, z ∉ F i) ∧ ∀ p ∈ P, ∀ i, Disjoint (segment ℝ p z) (F i : Set E) := by
  simp only [bends, mem_inter_iff, mem_iInter, mem_compl_iff, Prod.forall, Subtype.forall, shadow,
    mem_ofPred_eq, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
  rfl

private lemma flat_dense {F : AffineSubspace ℝ E} (ne : F ≠ ⊤) : Dense (F : Set E)ᶜ := by
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]; intro x hx
  have le := affineSpan_mono ℝ (interior_subset : interior (F : Set E) ⊆ F)
  rw [isOpen_interior.affineSpan_eq_top ⟨x, hx⟩, affineSpan_coe] at le
  exact ne (top_unique le)

/-- **A flat of codimension at least two is proper.** If
$\dim F.\mathrm{direction}+2\le\dim E$, then $F\ne E$. -/
lemma flat_proper (F : AffineSubspace ℝ E) (gap : finrank ℝ F.direction + 2 ≤ finrank ℝ E) :
    F ≠ ⊤ := by rintro rfl; rw [direction_top, finrank_top] at gap; omega

variable [FiniteDimensional ℝ E]

/-- **The admissible common bends for countably many endpoints form a dense G-delta.**
In a finite-dimensional real normed space remove countably many affine subspaces, each of
codimension at least two. Fix countably many endpoints in their complement. The set of bends
outside the obstacles for which every closed segment from a specified endpoint avoids every
obstacle is itself a dense $G_\delta$. The conclusion includes an empty set of endpoints.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problems 14.24x–14.25x, printed
p. 80. -/
theorem generic_bends (F : ι → AffineSubspace ℝ E) [Countable ι] {P : Set E} (small : P.Countable)
    (gap : ∀ i, finrank ℝ (F i).direction + 2 ≤ finrank ℝ E) (survive : ∀ x ∈ P, ∀ i, x ∉ F i) :
    Dense (bends P F) ∧ IsGδ (bends P F) := by
  let : Countable P := small.to_subtype
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let U (i : ι) := (F i : Set E)ᶜ
  let V (k : P × ι) := (shadow (F k.2 : Set E) k.1.val)ᶜ
  have ou (i) : IsOpen (U i) := (F i).isClosed_of_finiteDimensional.isOpen_compl
  have du (i) : Dense (U i) := flat_dense (flat_proper _ (gap i))
  have ov (k) : IsOpen (V k) :=
    (closed_shadow (F k.2).isClosed_of_finiteDimensional k.1.val).isOpen_compl
  have dv (k : P × ι) : Dense (V k) :=
    (flat_dense (proper_span (F k.2) k.1.val (gap k.2))).mono
      (compl_subset_compl.mpr (shadow_subset _ (survive _ k.1.property _)))
  have gu := IsGδ.iInter_of_isOpen ou; have gv := IsGδ.iInter_of_isOpen ov
  exact ⟨(dense_iInter_of_isOpen ou du).inter_of_Gδ gu gv (dense_iInter_of_isOpen ov dv),
    gu.inter gv⟩

end Topology.PolygonalDetours
