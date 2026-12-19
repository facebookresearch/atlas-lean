/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Robustness of the exact-count predecessor check -/

@[expose] public section
namespace FrontierOmit

/-- **Collect the targets whose required predecessor set a proposed report misses.**
A row for a target may include the target itself, as in a reach-within-radius update.
Only the vertices actually listed in the report can prevent that target being omitted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.4.2, Theorem 4.18 proof, p. 87,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The proof uses a complete list of the
preceding reachable frontier. -/
def omitted {V T : Type*} [DecidableEq V] (targets : Finset T) (row : T → Finset V)
    (report : Finset V) := targets.filter (fun y => Disjoint report (row y))

/-- **Each positive target has an exact omission count and the maximum safe undercount is sharp.**
Suppose each target has at least one reaching predecessor among the actual vertices $R$.
If only $k$ distinct members of $R$ are required, the total number of erroneous omissions,
counted with target multiplicity across all reports, sums a binomial coefficient per
target. Universal safety holds exactly when $k$ exceeds every target's number of harmless
vertices. This counts lists by their vertex sets, not by the number of auxiliary path proofs.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.4.2, Theorem 4.18 proof, p. 87,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source's soundness uses the correct
cardinality. The undercount threshold and the complete error census are derived here for one
stage of that argument. -/
theorem census {V T : Type*} [DecidableEq V] [DecidableEq T] (R : Finset V) (ys : Finset T)
    (row : T → Finset V) (k : Nat) (positive : ∀ y ∈ ys, (R ∩ row y).Nonempty) :
    (∀ y ∈ ys, ((R.powersetCard k).filter (fun s => y ∈ omitted ys row s)).card=
      (R \ row y).card.choose k) ∧
    (∑ s ∈ R.powersetCard k, (omitted ys row s).card)=(∑ y ∈ ys, (R \ row y).card.choose k) ∧
    ((∀ s ∈ R.powersetCard k, omitted ys row s=∅) ↔ ∀ y ∈ ys, (R \ row y).card<k) ∧
    (∀ s ∈ R.powersetCard R.card, omitted ys row s=∅) := by
  classical
  have inv (y : T) (hy : y ∈ ys) : (R.powersetCard k).filter (fun s => y ∈ omitted ys row s)=
      (R \ row y).powersetCard k := by
    ext s; simp only [Finset.mem_filter,Finset.mem_powersetCard,omitted,hy,true_and]
    rw [Finset.disjoint_left]; simp only [Finset.subset_iff,Finset.mem_sdiff]; grind
  have cnt (y : T) (hy : y ∈ ys) := congrArg Finset.card (inv y hy)
  have size (y : T) (hy : y ∈ ys) : _ := (cnt y hy).trans (Finset.card_powersetCard ..)
  refine ⟨size,?_,?_,?_⟩
  · have rowSum (s : Finset V) :
        (omitted ys row s).card=∑ y ∈ ys, if y ∈ omitted ys row s then 1 else 0 := by
      simp only [Finset.sum_boole]; congr 1; ext v; simp [omitted]
    simp_rw [rowSum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl ?_; intro y hy
    simpa using size y hy
  · constructor
    · intro safe y hy; by_contra! le
      obtain ⟨s,sub,sz⟩ := Finset.exists_subset_card_eq le
      have h := Finset.mem_powersetCard.mpr ⟨sub,sz⟩
      rw [←inv y hy] at h; obtain ⟨hr,hmiss⟩ := Finset.mem_filter.mp h
      simp [safe s hr] at hmiss
    · intro bound s hs; apply Finset.eq_empty_iff_forall_notMem.mpr; intro y hy
      have mem := (Finset.mem_filter.mp hy).1
      have h : s ∈ (R.powersetCard k).filter (fun u => y ∈ omitted ys row u) :=
        Finset.mem_filter.mpr ⟨hs,hy⟩
      rw [inv y mem] at h
      have le := Finset.card_le_card (Finset.mem_powersetCard.mp h).1
      have len := (Finset.mem_powersetCard.mp h).2; have := bound y mem; omega
  · intro s hs; have e : s=R := Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.mp hs).1
      (Finset.mem_powersetCard.mp hs).2.ge
    subst s; apply Finset.eq_empty_iff_forall_notMem.mpr; intro y hy
    obtain ⟨mem,dis⟩ := Finset.mem_filter.mp hy; obtain ⟨v,hv⟩ := positive y mem
    exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

end FrontierOmit
