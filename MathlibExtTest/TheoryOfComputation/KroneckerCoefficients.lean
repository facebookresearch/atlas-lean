/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.KroneckerCoefficients

/-! # Tests for Kronecker coefficients of the symmetric group -/

open scoped BigOperators Nat TensorProduct
open CharacterTheory CharacterTheory.KroneckerCoefficientsWanted Representation TabloidSpecht

namespace MathlibExtTest.TheoryOfComputation.KroneckerCoefficients

/-- The additive group structure on Schur modules used in the statement. -/
noncomputable local instance (V : Type*) [AddCommGroup V] [Module ℂ V] {N : ℕ} {α : YoungDiagram}
    (eα : Fin N ≃ Cell α) : AddCommGroup (SchurSpace V eα) :=
  Module.addCommMonoidToAddCommGroup ℂ

section Generic

variable {N : ℕ} {α μ ν : YoungDiagram}
  (eα : Fin N ≃ Cell α) (eμ : Fin N ≃ Cell μ) (eν : Fin N ≃ Cell ν)

/-- Schur's lemma for the first Specht representation: its self-intertwiners are scalars. -/
example : Module.finrank ℂ ((relabel α eα).IntertwiningMap (relabel α eα)) = 1 := by
  have := (kronecker_coefficients eα eμ eν).1
  exact IsIrreducible.finrank_intertwiningMap_self _

/-- Schur's lemma for the second Specht representation. -/
example : Module.finrank ℂ ((relabel μ eμ).IntertwiningMap (relabel μ eμ)) = 1 := by
  have := (kronecker_coefficients eα eμ eν).2.1
  exact IsIrreducible.finrank_intertwiningMap_self _

/-- Schur's lemma for the third Specht representation. -/
example : Module.finrank ℂ ((relabel ν eν).IntertwiningMap (relabel ν eν)) = 1 := by
  obtain ⟨hν, -⟩ := (kronecker_coefficients eα eμ eν).2.2
  exact IsIrreducible.finrank_intertwiningMap_self _

/-- The multiplicity of `[ν]` in `[α] ⊗ [μ]` equals its multiplicity in `[μ] ⊗ [α]`. -/
example : ∃ hν : (relabel ν eν).IsIrreducible,
    letI := hν
    irrepMultiplicity (relabel ν eν) ((relabel α eα).tprod (relabel μ eμ)) =
      irrepMultiplicity (relabel ν eν) ((relabel μ eμ).tprod (relabel α eα)) := by
  obtain ⟨hν, h₁, -, -⟩ := (kronecker_coefficients eα eμ eν).2.2
  obtain ⟨hν', h₂, -, -⟩ := (kronecker_coefficients eμ eα eν).2.2
  refine ⟨hν, ?_⟩
  rw [← h₁, kroneckerCoefficient_swap_left, h₂]

/-- The character average of three Specht characters is the cast of a natural number. -/
example : ∃ n : ℕ, (n : ℂ) = ((N ! : ℕ) : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin N),
    (relabel α eα).character p * (relabel μ eμ).character p * (relabel ν eν).character p := by
  obtain ⟨-, -, h, -⟩ := (kronecker_coefficients eα eμ eν).2.2
  exact ⟨_, h⟩

/-- When the heights fit, the external tensor product of the two Schur modules is nonzero. -/
example (a b : ℕ) (ha : α.colLen 0 ≤ a) (hb : μ.colLen 0 ≤ b) (hν : ν.colLen 0 ≤ a * b) :
    Nontrivial (SchurSpace (Fin a → ℂ) eα ⊗[ℂ] SchurSpace (Fin b → ℂ) eμ) := by
  obtain ⟨-, -, -, hGL⟩ := (kronecker_coefficients eα eμ eν).2.2
  obtain ⟨hirr, -⟩ := hGL a b ha hb hν
  obtain ⟨x, y, hxy⟩ := hirr.exists_pair_ne
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact hxy (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

/-- The general linear multiplicity is given by the symmetric group character average. -/
example (a b : ℕ) (ha : α.colLen 0 ≤ a) (hb : μ.colLen 0 ≤ b) (hν : ν.colLen 0 ≤ a * b) :
    ∃ hαμ : (schurProduct (Fin a → ℂ) (Fin b → ℂ) eα eμ).IsIrreducible,
      letI := hαμ
      (irrepMultiplicity (schurProduct (Fin a → ℂ) (Fin b → ℂ) eα eμ)
          (schurRestriction (Fin a → ℂ) (Fin b → ℂ) eν) : ℂ) =
        ((N ! : ℕ) : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin N),
          (relabel α eα).character p * (relabel μ eμ).character p *
            (relabel ν eν).character p := by
  obtain ⟨-, -, hchar, hGL⟩ := (kronecker_coefficients eα eμ eν).2.2
  obtain ⟨hαμ, hmult⟩ := hGL a b ha hb hν
  exact ⟨hαμ, by rw [← hmult, hchar]⟩

end Generic

section Row

/-- The one-row diagram with two cells. -/
private def row2 : YoungDiagram := YoungDiagram.ofRowLens [2] (by simp [List.sortedGE_nil])

private theorem mem_row2 {c : ℕ × ℕ} : c ∈ row2 ↔ c.1 = 0 ∧ c.2 < 2 := by
  rw [row2, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h0 : c.1 = 0 := by simpa using h₁
    simp only [h0, List.getElem_cons_zero] at h₂
    exact ⟨h0, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simp [h₁], by simpa [h₁] using h₂⟩

/-- Label the two cells of the row from left to right. -/
private def rowLabels : Fin 2 ≃ Cell row2 where
  toFun i := ⟨(0, i), mem_row2.mpr ⟨rfl, i.isLt⟩⟩
  invFun x := ⟨x.val.2, (mem_row2.mp x.property).2⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (mem_row2.mp x.property).1.symm rfl)

private theorem row2_height : row2.colLen 0 ≤ 1 := by
  by_contra h
  have h1 : (1, 0) ∈ row2 := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  simp [mem_row2] at h1

/-- Two-cell rows: the Specht representation of `S₂` is irreducible. -/
example : (relabel row2 rowLabels).IsIrreducible :=
  (kronecker_coefficients rowLabels rowLabels rowLabels).1

/-- Two-cell rows with `GL₂ × GL₃`: the Schur modules give an irreducible external product, and
the Kronecker coefficient is its multiplicity in the restriction from `GL₆`. -/
example : ∃ h : (schurProduct (Fin 2 → ℂ) (Fin 3 → ℂ) rowLabels rowLabels).IsIrreducible,
    letI := h
    kroneckerCoefficient rowLabels rowLabels rowLabels =
      irrepMultiplicity (schurProduct (Fin 2 → ℂ) (Fin 3 → ℂ) rowLabels rowLabels)
        (schurRestriction (Fin 2 → ℂ) (Fin 3 → ℂ) rowLabels) := by
  obtain ⟨-, -, -, -, -, hGL⟩ := kronecker_coefficients rowLabels rowLabels rowLabels
  exact hGL 2 3 (row2_height.trans (by norm_num)) (row2_height.trans (by norm_num))
    (row2_height.trans (by norm_num))

end Row

end MathlibExtTest.TheoryOfComputation.KroneckerCoefficients
