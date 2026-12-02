/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.VectorBundle.Constructions
public import MathlibExt.Geometry.Manifold.VectorBundle.SectionExtension

/-!
# Tests for extending smooth sections from closed sets

These examples use the trivial real line bundle over `ℝ`: a section through a nonzero vector,
extension from a closed interval with support in a larger open interval, extension from the empty
set (which gives a section supported in any open set), and a frame on a
neighborhood of a closed interval extending a constant section.
-/

@[expose] public section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace MathlibExtTest.Geometry.Manifold.VectorBundle.SectionExtension

/-- A section of the trivial line bundle over `ℝ` given by a smooth function is smooth. -/
private theorem contMDiff_trivial_section {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : ℝ ↦ TotalSpace.mk' ℝ (E := Trivial ℝ ℝ) x (f x)) := by
  intro x
  rw [(trivializationAt ℝ (Trivial ℝ ℝ) x).contMDiffAt_section_iff
    (FiberBundle.mem_baseSet_trivializationAt' x)]
  exact hf.contMDiff.contMDiffAt

-- The vector `2` over the point `5` is the value of a global smooth section.
example : ∃ s : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ); ℝ, Trivial ℝ ℝ⟯, s 5 = (2 : ℝ) :=
  exists_contMDiffSection_apply_eq (V := Trivial ℝ ℝ) (x := 5) (2 : ℝ)

-- The section through a vector can be supported in a prescribed neighborhood.
example : ∃ s : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ); ℝ, Trivial ℝ ℝ⟯,
    s 0 = (1 : ℝ) ∧ closure {y | s y ≠ 0} ⊆ Ioo (-1) 1 :=
  exists_contMDiffSection_apply_eq_of_mem_nhds (V := Trivial ℝ ℝ) (x := 0) (1 : ℝ)
    (Ioo_mem_nhds (by norm_num) (by norm_num))

-- Extending the constant section `1` from `[0, 1]` gives a smooth section equal to `1` on `[0, 1]`
-- and supported in `(-1, 2)`.
example : ∃ s : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ); ℝ, Trivial ℝ ℝ⟯,
    (∀ x ∈ Icc (0 : ℝ) 1, s x = (1 : ℝ)) ∧ closure {x | s x ≠ 0} ⊆ Ioo (-1) 2 :=
  exists_contMDiffSection_eqOn_of_isClosed isClosed_Icc isOpen_Ioo
    (Icc_subset_Ioo (by norm_num) (by norm_num)) (fun _ ↦ (1 : ℝ))
    fun _ _ ↦ ⟨univ, Filter.univ_mem, fun _ ↦ (1 : ℝ),
      (contMDiff_trivial_section contDiff_const).contMDiffOn, fun _ _ ↦ rfl⟩

-- Edge case: extending from the empty set into the empty open set gives a section with empty
-- support, i.e. the zero section.
example : ∃ s : Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ); ℝ, Trivial ℝ ℝ⟯, ∀ x, s x = (0 : ℝ) := by
  obtain ⟨s, -, hs⟩ := exists_contMDiffSection_eqOn_of_isClosed (I := 𝓘(ℝ)) (n := ⊤)
    (V := Trivial ℝ ℝ) (F := ℝ) isClosed_empty isOpen_empty (empty_subset _) (fun _ ↦ (0 : ℝ))
    (fun _ h ↦ h.elim)
  refine ⟨s, fun x ↦ ?_⟩
  by_contra hx
  exact hs (subset_closure hx)

-- The constant section `1` along `[0, 1]` extends to a smooth frame of the trivial line bundle on
-- an open neighborhood of `[0, 1]`.
example : ∃ W : Set ℝ, IsOpen W ∧ Icc 0 1 ⊆ W ∧ ∃ s : Fin 1 → Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ); ℝ, Trivial ℝ ℝ⟯,
    (∀ i, ∀ x ∈ Icc (0 : ℝ) 1, s i x = (1 : ℝ)) ∧
      IsLocalFrameOn 𝓘(ℝ) ℝ (⊤ : ℕ∞) (fun i x ↦ s i x) W :=
  exists_isLocalFrameOn_eqOn_of_isClosed (by simp) isClosed_Icc (fun _ _ ↦ (1 : ℝ))
    (fun _ _ ↦ linearIndependent_unique_iff.2 one_ne_zero)
    fun _ _ _ ↦ ⟨univ, Filter.univ_mem, fun _ ↦ (1 : ℝ),
      (contMDiff_trivial_section contDiff_const).contMDiffOn, fun _ _ ↦ rfl⟩

end MathlibExtTest.Geometry.Manifold.VectorBundle.SectionExtension
