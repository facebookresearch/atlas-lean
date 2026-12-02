/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.TabloidSpecht

/-! # Tests for the tabloid action, occupied fibers, and all-copy overlap -/

noncomputable section

namespace ProbabilityTheory.TabloidSpecht.Tests

private def hook : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

private def topLeft : Cell hook := ⟨(0, 0), by
  rw [YoungDiagram.mem_cells, hook, YoungDiagram.mem_ofRowLens]
  exact ⟨by decide, by decide⟩⟩

private def topRight : Cell hook := ⟨(0, 1), by
  rw [YoungDiagram.mem_cells, hook, YoungDiagram.mem_ofRowLens]
  exact ⟨by decide, by decide⟩⟩

private def lowerLeft : Cell hook := ⟨(1, 0), by
  rw [YoungDiagram.mem_cells, hook, YoungDiagram.mem_ofRowLens]
  exact ⟨by decide, by decide⟩⟩

-- Swapping two distinct labels in one row leaves their tabloid unchanged.
example : tabloidPerm (Equiv.swap topLeft topRight) (baseTabloid hook) = baseTabloid hook := by
  apply Subtype.ext
  funext x
  rw [tabloidPerm_apply]
  change rowIndex ((Equiv.swap topLeft topRight).symm x) = rowIndex x
  rw [Equiv.symm_swap]
  exact Equiv.apply_swap_eq_self (v := rowIndex) (by apply Fin.ext; rfl) x

-- Swapping labels in different rows does change the row assignment.
example : tabloidPerm (Equiv.swap topLeft lowerLeft) (baseTabloid hook) ≠ baseTabloid hook := by
  intro h
  have hv := congrArg (fun t : Tabloid hook ↦ (t.val topLeft).val) h
  rw [tabloidPerm_apply] at hv
  change (rowIndex ((Equiv.swap topLeft lowerLeft).symm topLeft)).val =
    (rowIndex topLeft).val at hv
  rw [Equiv.symm_swap, Equiv.swap_apply_left] at hv
  exact Nat.one_ne_zero hv

-- The two transpositions distinguish the diagram's column group from its row group.
example : Equiv.swap topLeft lowerLeft ∈ diagramColumnGroup hook ∧
    Equiv.swap topLeft topRight ∉ diagramColumnGroup hook := by
  constructor
  · rw [mem_diagramColumnGroup]
    exact Equiv.apply_swap_eq_self (v := fun x : Cell hook ↦ x.val.2) rfl
  · intro h
    have ht := (mem_diagramColumnGroup _).mp h topLeft
    rw [Equiv.swap_apply_left] at ht
    exact Nat.one_ne_zero ht

private theorem columnPerm_eq_one_of_fixes_base {μ : YoungDiagram}
    (p : Equiv.Perm (Cell μ)) (hp : p ∈ diagramColumnGroup μ)
    (h : tabloidPerm p (baseTabloid μ) = baseTabloid μ) : p = 1 := by
  have hcol := (mem_diagramColumnGroup _).mp (inv_mem hp)
  have hfix (x : Cell μ) : p⁻¹ x = x := by
    have hx := congrArg (fun t : Tabloid μ ↦ (t.val x).val) h
    have hrow : (p⁻¹ x).val.1 = x.val.1 := by
      simpa [baseTabloid, rowIndex] using hx
    exact Subtype.ext (Prod.ext hrow (hcol x))
  have hinv : p⁻¹ = 1 := Equiv.ext hfix
  simpa using congrArg (·⁻¹) hinv

-- Only the identity contributes at the base tabloid, so the coefficient is exactly one.
private theorem polytabloid_base_coefficient (μ : YoungDiagram) :
    inner ℂ (EuclideanSpace.single (baseTabloid μ) (1 : ℂ)) (polytabloid μ) = 1 := by
  classical
  rw [polytabloid, inner_sum, Finset.sum_eq_single (1 : diagramColumnGroup μ)]
  · simp
  · intro b _ hb
    have hne : tabloidPerm (b : Equiv.Perm (Cell μ)) (baseTabloid μ) ≠ baseTabloid μ :=
      fun hfix ↦ hb (Subtype.ext (columnPerm_eq_one_of_fixes_base _ b.2 hfix))
    simp [EuclideanSpace.inner_single_left, Ne.symm hne]
  · intro h
    exact absurd (Finset.mem_univ (1 : diagramColumnGroup μ)) h

-- In particular, the Specht span cannot collapse to the zero submodule.
example (μ : YoungDiagram) : Specht μ ≠ ⊥ := by
  intro h
  have hrange : polytabloid μ ∈
      Set.range (fun p ↦ tabloidRepresentation μ p (polytabloid μ)) := ⟨1, by simp⟩
  have hmem : polytabloid μ ∈ Specht μ := Submodule.subset_span hrange
  rw [h, Submodule.mem_bot] at hmem
  simpa [hmem] using polytabloid_base_coefficient μ

private def occupied : Finset (Board 2 2) := {(0, 0), (0, 1), (1, 0)}
private def leftSquare : occupied := ⟨(0, 0), by decide⟩
private def rightSquare : occupied := ⟨(0, 1), by decide⟩

-- The same transposition of occupied squares lies in one fiber subgroup but not the other.
example : Equiv.swap leftSquare rightSquare ∈ rowGroup occupied ∧
    Equiv.swap leftSquare rightSquare ∉ columnGroup occupied := by
  constructor
  · rw [mem_rowGroup]
    exact Equiv.apply_swap_eq_self (v := fun x : occupied ↦ x.val.1) rfl
  · intro h
    have ht := (mem_columnGroup occupied _).mp h leftSquare
    rw [Equiv.swap_apply_left] at ht
    exact (by decide : (1 : Fin 2) ≠ 0) ht

-- A copy overlapped with itself gives the identity, by the adjoint isometry law.
example (I : ℂ →ₗᵢ[ℂ] ℂ) : overlapOperator I I = ContinuousLinearMap.id ℂ ℂ :=
  I.adjoint_comp_self

-- Equivariance and orthogonality are vacuous for an empty family, but completeness is not.
example {G : Type*} [Group G] (ρ : Representation ℂ G ℂ) (I : Fin 0 → ℂ →ₗᵢ[ℂ] ℂ) :
    ¬ CompleteCopies ρ ρ I := by
  intro h
  let J := Representation.IntertwiningMap.id ρ
  have hone : (1 : ℂ) ∈ LinearMap.range J.toLinearMap := ⟨1, rfl⟩
  have hmem := h.complete J hone
  simp at hmem

-- The overlap sum itself is zero when there are no pairs.
example {v : ℕ} (I : Fin 0 → ℂ →ₗᵢ[ℂ] ℂ) (J : Fin v → ℂ →ₗᵢ[ℂ] ℂ) :
    allCopyOverlap I J = 0 := by
  simp [allCopyOverlap]

end ProbabilityTheory.TabloidSpecht.Tests
