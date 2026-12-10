/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.AlmostMultilinear
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.NormNum

open Matroid

-- A loop has rank zero on every subset, including the entire nonempty ground set.
example : IsAlmostMultilinearOver ℚ (loopyOn ({false} : Set Bool)) := by
  intro ε hε
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance, 2, by decide, fun _ ↦ ⊥, ?_⟩
  intro S
  have h : (⨆ _ : S, (⊥ : Submodule ℚ ℚ)) = ⊥ := le_antisymm (iSup_le fun _ ↦ le_rfl) bot_le
  have hd := congrArg (fun U : Submodule ℚ ℚ ↦ Module.finrank ℚ U) h
  change |(((loopyOn ({false} : Set Bool)).eRk (Subtype.val '' S)).toNat : ℝ) -
    (Module.finrank ℚ (⨆ _ : S, ⊥ : Submodule ℚ ℚ) : ℝ) / (2 : ℕ)| < ε
  simpa only [hd, finrank_bot, eRk_loopyOn, ENat.toNat_zero, Nat.cast_zero, zero_div, sub_zero,
    abs_zero] using hε

-- One approximation must fit both prescribed subsets with the same spaces and scale.
example {α : Type} {M : Matroid α} [M.Finite] (h : IsAlmostMultilinearOver ℚ M)
    (S T : Set M.E) (ε : ℝ) (hε : 0 < ε) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Module.Finite ℚ V)
      (c : ℕ) (_ : 0 < c) (W : M.E → Submodule ℚ V),
      ∀ U ∈ ({S, T} : Set (Set M.E)),
        |((M.eRk (Subtype.val '' U)).toNat : ℝ) -
          (Module.finrank ℚ (⨆ e : U, W e.1 : Submodule ℚ V) : ℝ) / c| < ε := by
  obtain ⟨V, addV, modV, finV, c, hc, W, hW⟩ := h ε hε
  exact ⟨V, addV, modV, finV, c, hc, W, fun U _ ↦ hW U⟩

-- A two-dimensional subspace at scale three approximates rank one within 1/2, but not 1/3.
example :
    let M := freeOn ({true} : Set Bool)
    let d := Module.finrank ℚ (⊤ : Submodule ℚ (Fin 2 → ℚ))
    |((M.eRk {true}).toNat : ℝ) - (d : ℝ) / 3| < 1 / 2 ∧
      ¬ |((M.eRk {true}).toNat : ℝ) - (d : ℝ) / 3| < 1 / 3 := by
  have he : (freeOn ({true} : Set Bool)).IsNonloop true := freeOn_isNonloop_iff.mpr (by simp)
  dsimp only
  rw [he.eRk_eq, finrank_top, Module.finrank_pi]
  norm_num

namespace AlmostMultilinearTests

-- An exact rank-one representation over `ℚ` (a nonloop represented by a plane at scale two)
-- gives almost multilinearity over the same field through the exact-to-almost theorem.
private abbrev FreePoint := freeOn ({true} : Set Bool)

private theorem point_nonloop : FreePoint.IsNonloop true :=
  freeOn_isNonloop_iff.mpr (by simp)

private def planeRep : MultilinearRepresentation ℚ FreePoint where
  V := Fin 2 → ℚ
  scale := 2
  scale_pos := by decide
  space := fun _ ↦ ⊤
  finrank_eq := by
    intro S
    obtain hS | ⟨e, he⟩ := S.eq_empty_or_nonempty
    · subst S
      have hs : (⨆ _ : (∅ : Set FreePoint.E), (⊤ : Submodule ℚ (Fin 2 → ℚ))) = ⊥ := by
        refine le_antisymm (iSup_le fun i ↦ ?_) bot_le
        exact (Set.notMem_empty i.1 i.2).elim
      have hd := congrArg (fun W : Submodule ℚ (Fin 2 → ℚ) ↦ Module.finrank ℚ W) hs
      simp only [hd, finrank_bot, Set.image_empty, eRk_empty, ENat.toNat_zero, Nat.mul_zero]
    · have hsum : (⨆ _ : S, (⊤ : Submodule ℚ (Fin 2 → ℚ))) = ⊤ := by
        exact top_le_iff.mp (le_iSup (fun _ : S ↦ ⊤) ⟨e, he⟩)
      have heq (i : FreePoint.E) : i.1 = true := by
        simpa only [freeOn_ground, Set.mem_singleton_iff] using i.2
      have himage : Subtype.val '' S = {true} := by
        ext x
        constructor
        · rintro ⟨i, _, rfl⟩
          exact Set.mem_singleton_iff.mpr (heq i)
        · intro hx
          exact ⟨e, he, (heq e).trans (Set.mem_singleton_iff.mp hx).symm⟩
      have hd := congrArg (fun W : Submodule ℚ (Fin 2 → ℚ) ↦ Module.finrank ℚ W) hsum
      rw [hd, himage, point_nonloop.eRk_eq, finrank_top, Module.finrank_pi]
      rfl

example : IsAlmostMultilinearOver ℚ FreePoint :=
  IsMultilinearOver.isAlmostMultilinearOver ⟨planeRep⟩

end AlmostMultilinearTests
