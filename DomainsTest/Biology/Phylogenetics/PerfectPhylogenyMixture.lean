/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.PerfectPhylogenyMixture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for perfect phylogeny mixtures

An explicit chain mixture tests the forward implication. A branching tree tests
both the converse and factorization for a supplied tree. Opposing sample
frequencies test that ancestry compatibility alone does not imply the sum condition.

## References

* P. Sashittal, V. Chen, A. Pasarkar, B. J. Raphael, "Joint inference of cell
  lineage and mitochondrial evolution from single-cell sequencing data",
  Bioinformatics (2024), Sections 2-3,
  <https://doi.org/10.1093/bioinformatics/btae231>.
-/

@[expose] public section

namespace DomainsTest.Biology.PerfectPhylogenyMixture

open WantedExt.Biology.PerfectPhylogenyMixtureWanted
open scoped BigOperators

private def chain (a b : Fin 3) : Prop := a.val + 1 = b.val

private def star (a b : Fin 3) : Prop := a = 0 ∧ b ≠ 0

private def frequencies (x y : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j => if j = 0 then x else y

private theorem chain_reach (a b : Fin 3) :
    Relation.ReflTransGen chain a b ↔ a.val ≤ b.val := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => simp only [chain] at h; omega
  · intro h
    fin_cases a <;> fin_cases b
    · exact .refl
    · exact .single (show chain 0 1 from rfl)
    · exact (Relation.ReflTransGen.single (show chain 0 1 from rfl)).tail
        (show chain 1 2 from rfl)
    · norm_num at h
    · exact .refl
    · exact .single (show chain 1 2 from rfl)
    · norm_num at h
    · norm_num at h
    · exact .refl

private theorem chain_tree : ({ Adj := chain } : Digraph (Fin 3)).IsRootedTree 0 := by
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    change a.val + 1 = 0 at ha
    omega
  · intro b hb
    fin_cases b
    · exact (hb rfl).elim
    · exact ⟨0, rfl, fun a ha => Fin.ext (by change a.val + 1 = 1 at ha; omega)⟩
    · exact ⟨1, rfl, fun a ha => Fin.ext (by change a.val + 1 = 2 at ha; omega)⟩
  · intro b
    exact (chain_reach 0 b).mpr (Nat.zero_le _)

private theorem star_tree : ({ Adj := star } : Digraph (Fin 3)).IsRootedTree 0 := by
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨fun _ h => h.2 rfl, ?_, ?_⟩
  · intro b hb
    exact ⟨0, ⟨rfl, hb⟩, fun a ha => ha.1⟩
  · intro b
    by_cases hb : b = 0
    · subst b
      exact .refl
    · exact .single ⟨rfl, hb⟩

private theorem frequency_bounds (x y : ℝ) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) : ∀ i j, 0 ≤ frequencies x y i j ∧ frequencies x y i j ≤ 1 := by
  intro i j
  fin_cases j
  · simpa [frequencies] using hx
  · simpa [frequencies] using hy

private noncomputable def chainMixture : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of fun _ j => if j = 0 then 1 / 4 else if j = 1 then 1 / 2 else 1 / 4

private theorem chain_factor : frequencies (3 / 4) (1 / 4) =
    chainMixture * cloneMatrix chain := by
  classical
  ext i j
  simp only [Matrix.mul_apply, cloneMatrix]
  dsimp [frequencies, chainMixture]
  simp_rw [chain_reach]
  fin_cases i
  fin_cases j <;>
    norm_num [Fin.sum_univ_succ]

example : ∃ H, ({ Adj := H } : Digraph (Fin 3)).IsRootedTree 0 ∧
    (∀ a b, H a b → AncestryGraph (frequencies (3 / 4) (1 / 4)) a b) ∧
    SumCondition (frequencies (3 / 4) (1 / 4)) H := by
  apply (perfectPhylogenyMixture_iff_sumCondition _
    (frequency_bounds _ _ (by norm_num) (by norm_num))).1.mp
  refine ⟨chainMixture, chain, ⟨?_, ?_⟩, chain_tree, chain_factor⟩
  · intro i j
    fin_cases j <;> norm_num [chainMixture]
  · intro i
    norm_num [chainMixture, Fin.sum_univ_succ]

private theorem extFreq_concrete (x y : ℝ) (i : Fin 1) :
    extFreq (frequencies x y) i 0 = 1 ∧
    extFreq (frequencies x y) i 1 = x ∧ extFreq (frequencies x y) i 2 = y := by
  change 1 = 1 ∧ (if (0 : Fin 2) = 0 then x else y) = x ∧
    (if (1 : Fin 2) = 0 then x else y) = y
  simp

private theorem star_ancestry (x y : ℝ) :
    ∀ a b, star a b → AncestryGraph (frequencies x y) a b := by
  intro a b h
  exact Or.inl h.1

private theorem star_sum : SumCondition (frequencies (2 / 5) (1 / 3)) star := by
  classical
  intro i j
  fin_cases j <;>
    norm_num [children, star, Fin.sum_univ_succ, Finset.sum_filter,
      (extFreq_concrete _ _ i).1, (extFreq_concrete _ _ i).2.1,
      (extFreq_concrete _ _ i).2.2]

example : AdmitsPPMSolution (frequencies (2 / 5) (1 / 3)) := by
  exact (perfectPhylogenyMixture_iff_sumCondition _
    (frequency_bounds _ _ (by norm_num) (by norm_num))).1.mpr
      ⟨star, star_tree, star_ancestry _ _, star_sum⟩

example : ∃ U, IsMixtureMatrix U ∧
    frequencies (2 / 5) (1 / 3) = U * cloneMatrix star := by
  exact (perfectPhylogenyMixture_iff_sumCondition _
    (frequency_bounds _ _ (by norm_num) (by norm_num))).2
      star star_tree (star_ancestry _ _) star_sum

private noncomputable def opposing : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = j then 3 / 4 else 1 / 2

private theorem opposing_bounds : ∀ i j, 0 ≤ opposing i j ∧ opposing i j ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [opposing]

example : ¬ AdmitsPPMSolution opposing := by
  classical
  rw [(perfectPhylogenyMixture_iff_sumCondition opposing opposing_bounds).1]
  rintro ⟨H, hH, ha, hs⟩
  have h12 : ¬ H 1 2 := by
    intro h
    have h' := ha 1 2 h
    rcases h' with h' | h'
    · norm_num at h'
    · have := h' 1
      change (3 / 4 : ℝ) ≤ 1 / 2 at this
      norm_num at this
  have h21 : ¬ H 2 1 := by
    intro h
    have h' := ha 2 1 h
    rcases h' with h' | h'
    · norm_num at h'
    · have := h' 0
      change (3 / 4 : ℝ) ≤ 1 / 2 at this
      norm_num at this
  obtain ⟨p, hp, _⟩ := hH.2.2.1 1 (by decide)
  have h01 : H 0 1 := by
    fin_cases p
    · exact hp
    · exact (hH.1.irrefl 1 hp).elim
    · exact (h21 hp).elim
  obtain ⟨p, hp, _⟩ := hH.2.2.1 2 (by decide)
  have h02 : H 0 2 := by
    fin_cases p
    · exact hp
    · exact (h12 hp).elim
    · exact (hH.1.irrefl 2 hp).elim
  have h00 : ¬ H 0 0 := hH.2.1 0
  have h := hs 0 0
  have he0 : extFreq opposing 0 0 = 1 := rfl
  have he1 : extFreq opposing 0 1 = 3 / 4 := rfl
  have he2 : extFreq opposing 0 2 = 1 / 2 := rfl
  norm_num [children, Finset.sum_filter, Fin.sum_univ_succ,
    h00, h01, h02, he0, he1, he2] at h

end DomainsTest.Biology.PerfectPhylogenyMixture
