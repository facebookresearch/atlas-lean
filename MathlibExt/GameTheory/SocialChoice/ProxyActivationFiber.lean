/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! # Which direct votes explain a resolved proxy profile? -/

@[expose] public section
namespace MathlibExt.GameTheory.ProxyActivationFiber
open Finset

/-- **Resolved ballot in a rooted delegation forest.** Each voter has a fixed direct
ballot and a designated proxy. Roots designate themselves and vote directly. A nonroot
may vote directly when activated; otherwise its ballot follows its proxy, including any
further delegation. The level decreases on every nontrivial parent step, so every ballot
terminates. For bookkeeping an admissible direct-voter set must explicitly include roots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, uses a profile as
input to a voting rule. The resolution of a rooted delegation profile is defined here. -/
def ballot {I C : Type*} [DecidableEq I] (parent : I → I) (level : I → ℕ)
    (down : ∀ i, parent i ≠ i → level (parent i) < level i)
    (direct : I → C) (A : Finset I) (i : I) : C :=
  if _root : parent i=i then direct i else if i ∈ A then direct i else
    ballot parent level down direct A (parent i)
termination_by level i
decreasing_by exact down i _root

/-- **All direct-voter sets consistent with an observed proxy profile.** Every root and
every voter whose observed ballot differs from the parent's observed ballot must be active.
Only voters whose own direct ballot agrees with their observed ballot may be active. If
one mandatory voter is ineligible, no configuration realizes the observations. Otherwise
every set between the mandatory and eligible sets works. Hence there are exactly $2^k$
configurations, where $k$ counts eligible nonmandatory voters. Each of those voters can
independently cast directly or delegate without changing any resolved vote. The statement
allows multiple roots, arbitrary branching and more than two ballot choices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting on
profiles. The inverse characterization and count of proxy configurations are proved here. -/
theorem fiber {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (parent : I → I) (level : I → ℕ) (down : ∀ i, parent i ≠ i → level (parent i) < level i)
    (direct seen : I → C) :
    let must := univ.filter fun i => parent i=i ∨ seen i ≠ seen (parent i)
    let may := univ.filter fun i => direct i=seen i
    let ok := fun A : Finset I => (∀ i, parent i=i → i ∈ A) ∧ ballot parent level down direct A=seen
    (∀ A, ok A ↔ must ⊆ A ∧ A ⊆ may) ∧
      (univ.filter ok).card=(if must ⊆ may then 2 ^ (may.card - must.card) else 0) := by
  classical
  intro must may ok
  have law A : ok A ↔ must ⊆ A ∧ A ⊆ may := by
    constructor
    · rintro ⟨roots, eq⟩; constructor
      · intro i mem; rcases (mem_filter.mp mem).2 with root|diff
        · exact roots i root
        · by_contra absent; have nr : parent i ≠ i := by intro r; exact absent (roots i r)
          have e := congrFun eq i; rw [ballot, dite_eq_right nr, ite_eq_right absent] at e
          exact diff (e.symm.trans (congrFun eq _))
      · intro i mem; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
        have e := congrFun eq i; rw [ballot] at e; split_ifs at e <;> grind
    · rintro ⟨low, high⟩; refine ⟨fun i root => low (mem_filter.mpr ⟨mem_univ _, Or.inl root⟩), ?_⟩
      funext i
      suffices allV : ∀ k j, level j=k → ballot parent level down direct A j=seen j by
        exact allV _ i rfl
      intro k; induction k using Nat.strong_induction_on with
      | ind k ih =>
        rintro j rfl; rw [ballot]; split_ifs with root active
        · exact (mem_filter.mp (high (low (mem_filter.mpr ⟨mem_univ _, Or.inl root⟩)))).2
        · exact (mem_filter.mp (high active)).2
        · have same : seen j=seen (parent j) := by
            by_contra diff; exact active (low (mem_filter.mpr ⟨mem_univ _, Or.inr diff⟩))
          exact (ih _ (down j root) _ rfl).trans same.symm
  refine ⟨law, ?_⟩; have e : univ.filter ok=Icc must may := by ext A; simp [law]
  rw [e]; split_ifs with good
  · exact card_Icc_finset good
  · have empty : Icc must may=∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro A mem
      exact good ((mem_Icc.mp mem).1.trans (mem_Icc.mp mem).2)
    rw [empty, card_empty]

end MathlibExt.GameTheory.ProxyActivationFiber
