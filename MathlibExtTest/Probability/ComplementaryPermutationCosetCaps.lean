/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.ComplementaryPermutationCosetCaps
import Mathlib.Tactic

/-! # A two-block partition with a nonnormal block subgroup -/

open Equiv MulAction Set
open MathlibExt.Probability.ComplementaryPermutationCosetCapsWanted

namespace MathlibExtTest.Probability.ComplementaryPermutationCosetCaps

private abbrev G := Perm (Fin 3)
private def blocks (i : Fin 2) : Set (Fin 3) := if i = 0 then {2}ᶜ else {2}

private noncomputable def setup : CosetCapSetup.{0, 0} blocks :=
  complementaryPermutationCosetCaps 2 (by decide) blocks
    (by intro i; fin_cases i
        · exact ⟨0, by simp [blocks]⟩
        · exact ⟨2, by simp [blocks]⟩)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [blocks])
    (by ext x; by_cases hx : x = 2
        · exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨1, by simp [blocks, hx]⟩⟩
        · exact ⟨fun _ => trivial, fun _ => mem_iUnion.mpr ⟨0, by simp [blocks, hx]⟩⟩)

private abbrev H := blockSubgroup (blocks 0)
private lemma stabilizer_eq : H = stabilizer G (2 : Fin 3) := by
  ext p
  simp [blockSubgroup, blocks, mem_fixingSubgroup_iff, mem_stabilizer_iff]

private lemma index_eq : H.index = 3 := by
  rw [stabilizer_eq, index_stabilizer_of_transitive, Nat.card_fin]

private def weight (p : G) : ℝ := if p 2 = 0 then 2 else -1

-- Fixing the last letter on the right of g fixes g(2) throughout its left coset.
-- Hence one left coset has weight four and the others have weight minus two.
example (B : ℝ) : setup.caps 0 weight B ↔ 12 ≤ B := by
  classical
  have card : Fintype.card H = 2 := by
    have h := H.card_mul_index
    rw [index_eq, Nat.card_perm, Nat.card_fin, Nat.card_eq_fintype_card] at h
    norm_num [Nat.factorial] at h
    omega
  have total (g : G) : (∑ h : H, weight (g * h.val)) = 2 * weight g := by
    have fix (h : H) : h.val 2 = 2 := by
      exact (mem_fixingSubgroup_iff G).mp h.property 2 (by simp [blocks])
    simp only [weight, Perm.mul_apply, fix, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
    norm_num
  rw [setup.caps_spec, index_eq]
  constructor
  · intro h
    have p := h (swap 0 2)
    rw [total] at p
    norm_num [weight] at p; linarith
  · intro h g
    rw [total]; unfold weight; split_ifs <;> norm_num <;> linarith

-- Swapping the order of the factors changes the weight for an element of the block subgroup.
example : ∃ h : H, weight (swap 0 2 * h.val) = 2 ∧ weight (h.val * swap 0 2) = -1 := by
  refine ⟨⟨swap 0 1, stabilizer_eq ▸ ?_⟩, ?_, ?_⟩
  · exact mem_stabilizer_iff.mpr (by decide)
  · norm_num [weight, Perm.mul_apply, swap_apply_def]
  · norm_num [weight, Perm.mul_apply, swap_apply_def]

-- Unnormalized signed weights are legal. Six copies of minus one give mass minus six;
-- the Fourier operator at the trivial representation acts by that same number.
example : setup.mass (fun _ => -1) = -6 := by
  rw [setup.mass_spec]; norm_num [Fintype.card_perm, Nat.factorial]

example : let ρ := Representation.trivial ℂ G ℂ
    let U := (⟨ρ, by intro g v w; rfl⟩ : {r : Representation ℂ G ℂ //
      ∀ g v w, inner ℂ (r g v) (r g w) = inner ℂ v w})
    setup.fourier ℂ U (fun _ => -1) 1 = -6 := by
  dsimp only
  rw [setup.fourier_spec]
  simp [LinearMap.sum_apply, Fintype.card_perm, Nat.factorial, Representation.trivial_apply]

-- A different simple witness of the same isotypic component gives the same degree.
example (n : ℕ) (lam : IrreducibleIndex n)
    (T : Submodule (MonoidAlgebra ℂ (Perm (Fin n))) (regularModule n))
    [IsSimpleModule (MonoidAlgebra ℂ (Perm (Fin n))) T]
    (hT : lam.val = isotypicComponent _ (regularModule n) T) :
    setup.d n lam = Module.finrank ℂ T := by
  obtain ⟨U, hU, hcomp, dim⟩ := setup.d_spec n lam
  let := hU
  have incl := T.le_isotypicComponent
  rw [← hT, hcomp] at incl
  obtain ⟨e⟩ := isIsotypicOfType_submodule_iff.mp
    (IsIsotypicOfType.isotypicComponent _ (regularModule n) U) T incl
  exact dim.trans (e.restrictScalars ℂ).finrank_eq.symm

end MathlibExtTest.Probability.ComplementaryPermutationCosetCaps
