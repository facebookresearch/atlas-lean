/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ProposerOptimal

import Mathlib.Tactic
import MathlibExt.GameTheory.Matching.StableMechanism

open MathlibExt.GameTheory.Matching.RuralHospitals
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder)

/-- Rank on `Option α`: `r` on partners, `k` for remaining single. -/
abbrev optRank {α : Type} (r : α → ℕ) (k : ℕ) : Option α → ℕ
  | none => k
  | some a => r a

/-- Men: `m₀ : w₀ ≻ w₁ ≻ single ≻ w₂`, `m₁ : w₁ ≻ w₀ ≻ single ≻ w₂`. -/
abbrev mp : MPrefsSingle (Fin 2) (Fin 3) := fun m =>
  rankOrder (optRank (![![0, 1, 3], ![1, 0, 3]] m) 2) (by revert m; decide)

/-- Women: `w₀ : m₁ ≻ m₀ ≻ single`, `w₁ : m₀ ≻ m₁ ≻ single`, `w₂ : m₀ ≻ m₁ ≻ single`. -/
abbrev wp : WPrefsSingle (Fin 2) (Fin 3) := fun w =>
  rankOrder (optRank (![![1, 0], ![0, 1], ![0, 1]] w) 2) (by revert w; decide)

/-- The men-preferred matching `(m₀, w₀), (m₁, w₁)`, with `w₂` single. -/
abbrev μ : Fin 2 ≃. Fin 3 :=
  ⟨![some 0, some 1], ![some 0, some 1, none], by decide⟩

/-- The women-preferred matching `(m₀, w₁), (m₁, w₀)`, with `w₂` single. -/
abbrev ν : Fin 2 ≃. Fin 3 :=
  ⟨![some 1, some 0], ![some 1, some 0, none], by decide⟩

theorem hμ : IsStableSingle mp wp μ := by unfold IsStableSingle; decide

theorem hν : IsStableSingle mp wp ν := by unfold IsStableSingle; decide

/-- The proposal matching is stable on this market. -/
example : IsStableSingle mp wp (proposalMatching mp wp) :=
  isStableSingle_proposalMatching mp wp

/-- The proposal matching is exactly the men-preferred matching `μ`: proposer optimality
against `μ` itself forces each man's partner, since `μ` already gives each man his top
choice. -/
example : proposalMatching mp wp = μ := by
  have h0 := proposalMatching_proposer_optimal (mp := mp) (wp := wp) hμ 0
  have h1 := proposalMatching_proposer_optimal (mp := mp) (wp := wp) hμ 1
  apply PEquiv.ext
  intro m
  fin_cases m
  · show proposalMatching mp wp 0 = μ 0
    rcases h : proposalMatching mp wp 0 with - | w
    · exact absurd h0 (by rw [h]; decide)
    · fin_cases w
      · rfl
      · exact absurd h0 (by rw [h]; decide)
      · exact absurd h0 (by rw [h]; decide)
  · show proposalMatching mp wp 1 = μ 1
    rcases h : proposalMatching mp wp 1 with - | w
    · exact absurd h1 (by rw [h]; decide)
    · fin_cases w
      · exact absurd h1 (by rw [h]; decide)
      · rfl
      · exact absurd h1 (by rw [h]; decide)

/-- Against the women-preferred stable matching, no man prefers his `ν` partner, and no
woman prefers her proposal-matching partner to her `ν` partner (receiver pessimality). -/
example : (∀ m, ¬ (mp m).lt (ν m) (proposalMatching mp wp m)) ∧
    (∀ w, ¬ (wp w).lt ((proposalMatching mp wp).symm w) (ν.symm w)) :=
  ⟨fun m => proposalMatching_proposer_optimal hν m,
    fun w => proposalMatching_receiver_pessimal hν w⟩

/-- The men-optimal stable matching exists and is unique on this market. -/
example : ∃! μ, IsManOptimalStableSingle mp wp μ :=
  ⟨proposalMatching mp wp, isManOptimalStableSingle_proposalMatching mp wp,
    fun _ h => h.eq (isManOptimalStableSingle_proposalMatching mp wp)⟩

/-- The women-proposing matching is exactly the women-preferred matching `ν`: women-proposing
optimality against `ν` itself forces each woman's partner, since `ν` already gives each woman
her top choice (and `w₂` must propose and be rejected everywhere, ending single). -/
example : proposalMatching wp mp = ν.symm := by
  have hst : IsStableSingle wp mp ν.symm := (isStableSingle_symm_iff mp wp ν).mpr hν
  have hw : ∀ w, ¬ (wp w).lt (ν.symm w) (proposalMatching wp mp w) :=
    fun w => proposalMatching_proposer_optimal hst w
  have e0 : proposalMatching wp mp 0 = some 1 := by
    have h := hw 0
    rcases hh : proposalMatching wp mp 0 with - | m
    · exact absurd h (by rw [hh]; decide)
    · fin_cases m
      · exact absurd h (by rw [hh]; decide)
      · rfl
  have e1 : proposalMatching wp mp 1 = some 0 := by
    have h := hw 1
    rcases hh : proposalMatching wp mp 1 with - | m
    · exact absurd h (by rw [hh]; decide)
    · fin_cases m
      · rfl
      · exact absurd h (by rw [hh]; decide)
  have e2 : proposalMatching wp mp 2 = none := by
    have hstab := isStableSingle_proposalMatching wp mp
    rcases hh : proposalMatching wp mp 2 with - | m
    · rfl
    · have hsymm : (proposalMatching wp mp).symm m = some 2 := by
        rw [PEquiv.symm_apply_eq]
        exact hh.symm
      have hir := hstab.2.1 m
      rw [hsymm] at hir
      fin_cases m <;> exact absurd hir (by decide)
  apply PEquiv.ext
  intro w
  fin_cases w
  · exact e0
  · exact e1
  · exact e2

/-- When the women propose instead, no woman prefers her `ν` partner to her partner in the
women-proposing matching. -/
example (w : Fin 3) : ¬ (wp w).lt (ν.symm w) (proposalMatching wp mp w) :=
  proposalMatching_swap_woman_optimal hν w

#print axioms exists_proposalMatching
#print axioms proposalMatching_eq_some_iff
#print axioms isStableSingle_proposalMatching
#print axioms not_lt_of_mem_proposals
#print axioms not_rejects_of_isStableSingle
#print axioms proposalMatching_proposer_optimal
#print axioms not_lt_symm_of_forall_not_lt
#print axioms proposalMatching_receiver_pessimal
#print axioms proposalMatching_swap_woman_optimal
#print axioms isManOptimalStableSingle_proposalMatching
#print axioms IsManOptimalStableSingle.eq
#print axioms exists_isManOptimalStableSingle
