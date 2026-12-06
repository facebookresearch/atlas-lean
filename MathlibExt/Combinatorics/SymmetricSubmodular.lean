/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric submodular functions are connectivity functions

Let `λ` be a symmetric (`λ X = λ Xᶜ`), submodular set function on a finite type with `λ ∅ = 0`.
Then `r X = (λ X + ∑ x ∈ X, λ {x}) / 2` is a normalised, monotone, submodular function with
`λ X = r X + r Xᶜ - r univ`, so `λ` is the connectivity function of `r`. Moreover `r` has no
coloops (`r (univ \ {e}) = r univ`) and satisfies `r X = r Xᶜ + ∑ x ∈ X, r {x} - r univ`.

## Main results

* `Finset.exists_monotone_submodular_connectivity_eq`: the representation.
-/

@[expose] public section

namespace Finset

/-- A normalised symmetric submodular set function `lf` on a finite type is the connectivity
function `X ↦ r X + r Xᶜ - r univ` of a normalised monotone submodular `r`; this `r` also satisfies
`r (univ \ {e}) = r univ` and `r Xᶜ + ∑ x ∈ X, r {x} - r univ = r X`. -/
theorem exists_monotone_submodular_connectivity_eq {α : Type*} [DecidableEq α] [Fintype α]
    (lf : Finset α → ℝ) (h_norm : lf ∅ = 0) (h_symm : ∀ X : Finset α, lf X = lf Xᶜ)
    (h_submod : ∀ X Y : Finset α, lf (X ∩ Y) + lf (X ∪ Y) ≤ lf X + lf Y) :
    ∃ r : Finset α → ℝ,
      r ∅ = 0 ∧
      (∀ X Y : Finset α, X ⊆ Y → r X ≤ r Y) ∧
      (∀ X Y : Finset α, r (X ∩ Y) + r (X ∪ Y) ≤ r X + r Y) ∧
      (∀ X : Finset α, r X + r Xᶜ - r Finset.univ = lf X) ∧
      (∀ e : α, r (Finset.univ \ {e}) = r Finset.univ) ∧
      (∀ X : Finset α, r Xᶜ + (∑ x ∈ X, r {x}) - r Finset.univ = r X) := by
  have h_univ : lf Finset.univ = 0 := by
    have h1 := h_symm ∅
    rw [Finset.compl_empty] at h1
    linarith
  have sum_ident : ∀ X Y : Finset α,
      ∑ x ∈ X ∩ Y, lf {x} + ∑ x ∈ X ∪ Y, lf {x} =
      ∑ x ∈ X, lf {x} + ∑ x ∈ Y, lf {x} := by
    intro X Y
    have h1 : (∑ x ∈ X ∪ Y, lf {x}) + ∑ x ∈ X ∩ Y, lf {x} =
              (∑ x ∈ X, lf {x}) + ∑ x ∈ Y, lf {x} :=
      Finset.sum_union_inter
    linarith
  have growth : ∀ (A S : Finset α), Disjoint A S →
      lf (A ∪ S) ≤ lf A + ∑ x ∈ S, lf {x} := by
    intro A S hd
    revert A
    induction S using Finset.induction_on with
    | empty => intro A _; simp
    | @insert a S' ha ih =>
      intro A hd
      have hd1 : Disjoint A S' :=
        hd.mono_right (Finset.subset_insert a S')
      have haA : a ∉ A :=
        Finset.disjoint_right.mp hd (Finset.mem_insert_self a S')
      have haAS' : a ∉ A ∪ S' := by
        simp only [Finset.mem_union, not_or]
        exact ⟨haA, ha⟩
      have hunion : A ∪ insert a S' = (A ∪ S') ∪ {a} := by
        ext x; simp [Finset.mem_insert]
      rw [hunion]
      have step : lf ((A ∪ S') ∪ {a}) ≤ lf (A ∪ S') + lf {a} := by
        have hsub := h_submod (A ∪ S') {a}
        have hint : (A ∪ S') ∩ {a} = ∅ := by
          have : Disjoint (A ∪ S') {a} := by
            rw [Finset.disjoint_singleton_right]
            exact haAS'
          exact Finset.disjoint_iff_inter_eq_empty.mp this
        rw [hint, h_norm] at hsub
        linarith
      have ih_applied := ih A hd1
      have hsum : ∑ x ∈ insert a S', lf {x} = lf {a} + ∑ x ∈ S', lf {x} :=
        Finset.sum_insert ha
      linarith
  have mono_helper : ∀ (X Y : Finset α), X ⊆ Y →
      lf X ≤ lf Y + ∑ x ∈ Y \ X, lf {x} := by
    intro X Y hXY
    have hXc : Yᶜ ⊆ Xᶜ := Finset.compl_subset_compl.mpr hXY
    have hdisj : Disjoint Yᶜ (Xᶜ \ Yᶜ) := disjoint_sdiff_self_right
    have key := growth Yᶜ (Xᶜ \ Yᶜ) hdisj
    have hunion : Yᶜ ∪ (Xᶜ \ Yᶜ) = Xᶜ := Finset.union_sdiff_of_subset hXc
    rw [hunion] at key
    have hsymX := h_symm X
    have hsymY := h_symm Y
    have hdiff : Xᶜ \ Yᶜ = Y \ X := by
      ext x
      simp [Finset.mem_sdiff, Finset.mem_compl]
      tauto
    rw [hdiff] at key
    linarith
  have r_singleton : ∀ x : α, (lf {x} + ∑ y ∈ ({x} : Finset α), lf {y}) / 2 = lf {x} := by
    intro x; simp
  refine ⟨fun X => (lf X + ∑ x ∈ X, lf {x}) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h_norm]
  · intro X Y hXY
    have h1 := mono_helper X Y hXY
    have h2 : (∑ x ∈ Y \ X, lf {x}) + ∑ x ∈ X, lf {x} = ∑ x ∈ Y, lf {x} :=
      Finset.sum_sdiff hXY
    linarith
  · intro X Y
    have hs := h_submod X Y
    have hi := sum_ident X Y
    linarith
  · intro X
    have hsX := h_symm X
    have hsum : (∑ x ∈ X, lf {x}) + ∑ x ∈ Xᶜ, lf {x} = ∑ x ∈ Finset.univ, lf {x} := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    linarith
  · intro e
    have hsym_e : lf ({e} : Finset α)ᶜ = lf {e} := (h_symm {e}).symm
    have hcomp : Finset.univ \ {e} = ({e} : Finset α)ᶜ := by
      ext x; simp [Finset.mem_compl]
    rw [hcomp]
    have hsum_split : ∑ x ∈ ({e} : Finset α)ᶜ, lf {x} + lf {e} = ∑ x ∈ Finset.univ, lf {x} := by
      have : (∑ x ∈ {e}, lf {x}) + ∑ x ∈ ({e} : Finset α)ᶜ, lf {x} = ∑ x ∈ Finset.univ, lf {x} := by
        rw [← Finset.sum_union disjoint_compl_right]
        congr 1
        exact Finset.union_compl {e}
      simp at this
      linarith
    simp only []
    ring_nf
    linarith
  · intro X
    simp only []
    have hsX := h_symm X
    have hsum_split : (∑ x ∈ X, lf {x}) + ∑ x ∈ Xᶜ, lf {x} = ∑ x ∈ Finset.univ, lf {x} := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hsum_r : ∑ x ∈ X, (lf {x} + ∑ y ∈ ({x} : Finset α), lf {y}) / 2 =
        ∑ x ∈ X, lf {x} := by
      congr 1; ext x; exact r_singleton x
    rw [hsum_r]
    ring_nf
    linarith

end Finset
