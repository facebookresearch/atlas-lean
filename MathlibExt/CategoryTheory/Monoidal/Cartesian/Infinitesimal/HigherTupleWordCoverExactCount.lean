/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWordCoverFiniteSupport
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Fintype.BigOperators

/-!
# Equality in the finite higher-tuple word-cover bound

For blocks with equally large selector images, the bound is tight exactly when every
ambient support of size `k + 1` is in exactly one indexed block. Repeating a local
selector value does not increase an image, whereas repeating a whole block at two
indices counts twice whenever that block contains a support of the required size.
-/

public section

namespace CategoryTheory.higherInfinitesimalsTuple

/-- For uniform selector image size `r`, the word-cover bound is an equality exactly when
there is a unique containing block index for every ambient support of size `k + 1`.
If there is no such support, the uniqueness condition is vacuous. -/
theorem choose_eq_card_mul_choose_iff_of_coversWords {I : Type*} [Fintype I]
    {arity : I → ℕ} {n k r : ℕ} (label : ∀ i, Fin (arity i) → Fin n)
    (cover : CoversWords k label) (size : ∀ i, (Finset.univ.image (label i)).card = r) :
    n.choose (k + 1) = Fintype.card I * r.choose (k + 1) ↔
      ∀ s : Finset (Fin n), s.card = k + 1 → ∃! i, s ⊆ Finset.univ.image (label i) := by
  classical
  let supports := (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
  let localSupports (i : I) := (Finset.univ.image (label i)).powersetCard (k + 1)
  let forget : (Σ i, (localSupports i : Type)) → (supports : Type) := fun ⟨i, s⟩ ↦
    ⟨s.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp s.property).2⟩⟩
  have hit (s : Finset (Fin n)) (hs : s.card = k + 1) :
      ∃ i, s ⊆ Finset.univ.image (label i) := by
    have hn : s.Nonempty := Finset.card_pos.mp (hs ▸ Nat.zero_lt_succ k)
    obtain ⟨i, hi⟩ := (coversWords_iff_finset_support label).mp cover s hn hs.le
    exact ⟨i, fun j hj ↦ by
      obtain ⟨a, ha⟩ := hi hj
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩⟩
  let incidence (s : Finset (Fin n)) (hs : s.card = k + 1) (i : I)
      (hi : s ⊆ Finset.univ.image (label i)) : Σ i, (localSupports i : Type) :=
    ⟨i, ⟨s, Finset.mem_powersetCard.mpr ⟨hi, hs⟩⟩⟩
  have onto : Function.Surjective forget := by
    intro s
    have hs := (Finset.mem_powersetCard.mp s.property).2
    obtain ⟨i, hi⟩ := hit s.val hs
    exact ⟨incidence s.val hs i hi, Subtype.ext rfl⟩
  have cardSupports : Fintype.card (supports : Type) = n.choose (k + 1) := by
    rw [Fintype.card_coe]
    simp [supports]
  have cardIncidences : Fintype.card (Σ i, (localSupports i : Type)) =
      Fintype.card I * r.choose (k + 1) := by
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _i : I, r.choose (k + 1) := Finset.sum_congr rfl fun i _ ↦ by
        rw [Fintype.card_coe]
        change ((Finset.univ.image (label i)).powersetCard (k + 1)).card = _
        rw [Finset.card_powersetCard, size i]
      _ = _ := by simp
  constructor
  · intro h s hs
    have inj := ((Fintype.bijective_iff_surjective_and_card forget).2
      ⟨onto, cardIncidences.trans (h.symm.trans cardSupports.symm)⟩).injective
    obtain ⟨i, hi⟩ := hit s hs
    refine ⟨i, hi, fun j hj ↦ ?_⟩
    have he : incidence s hs j hj = incidence s hs i hi := inj (Subtype.ext rfl)
    exact congrArg Sigma.fst he
  · intro unique
    have inj : Function.Injective forget := by
      rintro ⟨i, s⟩ ⟨j, t⟩ h
      have hst : s.val = t.val := congrArg Subtype.val h
      obtain ⟨hi, hs⟩ := Finset.mem_powersetCard.mp s.property
      have hj := (Finset.mem_powersetCard.mp t.property).1
      obtain ⟨b, _, hb⟩ := unique s.val hs
      have hij : i = j := (hb i hi).trans (hb j (hst.symm ▸ hj)).symm
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hst)
    have hc := Fintype.card_of_bijective (f := forget) ⟨inj, onto⟩
    exact cardSupports.symm.trans (hc.symm.trans cardIncidences)

end CategoryTheory.higherInfinitesimalsTuple
