/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Pricing a cross-district approval score table in ballots -/

@[expose] public section
namespace MathlibExt.GameTheory.CrossDistrictApprovalPrice
open Finset

/-- **Twice the harmonic approval score of a cross-district pair.** Each voter
approves either a single candidate or one candidate from each of the two districts.
A committee selects one candidate per district. Twice a voter's contribution is
zero, two or three according as zero, one or both approved candidates are selected.
The pair's score is therefore twice the sum of its two individual approval counts
minus the number of ballots naming both. All entries count actual whole ballots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes choosing
an outcome from preferences. The two-seat approval score is specified here. -/
def score (left right both : ℕ) : ℤ := 2 * ((left:ℤ) + right) - both

/-- **The least electorate realizing all cross-district score deficits is unique by ballot type.**
Each district has the same positive number of candidates. Prescribe a nonnegative
integer deficit for every pair, including at least one zero. Require equal individual
approval counts across both districts and score differences exactly equal to the
prescribed deficits below a common best score. Let $D$ be the greatest row or column
sum of deficits. In the smallest electorate, pair-ballot counts are precisely the
deficits, each candidate has $D$ approvals, and single ballots supply the missing
approvals. Its size is twice the district size times $D$, less the sum of all deficits.
Every minimum electorate has these same counts, allowing the order of voters to vary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
outcomes. The inverse score design and minimum ballot count are obtained here. -/
theorem least (n : ℕ) (d : Fin (n + 1) → Fin (n + 1) → ℕ) (a b : Fin (n + 1))
    (zero : d a b = 0) (D : ℕ) (bound : (∀ i, (∑ j, d i j) ≤ D) ∧ ∀ j, (∑ i, d i j) ≤ D)
    (tight : (∃ i, (∑ j, d i j) = D) ∨ ∃ j, (∑ i, d i j) = D) :
    let pop := fun (x y : Fin (n + 1) → ℕ) (z : Fin (n + 1) → Fin (n + 1) → ℕ) =>
      (∑ i, x i) + (∑ j, y j)+∑ i,∑ j, z i j
    let fits := fun x y z k => (∀ i, x i + (∑ j, z i j)=k) ∧ (∀ j, y j + (∑ i, z i j)=k) ∧
      ∀ i j, score k k (z a b) - score k k (z i j)=(d i j:ℤ)
    let L := fun i => D - (∑ j, d i j); let R := fun j => D - (∑ i, d i j)
    fits L R d D ∧ pop L R d + (∑ i,∑ j, d i j)=2 * (n + 1) * D ∧
      ∀ x y z k, fits x y z k → pop L R d ≤ pop x y z ∧
        (pop L R d=pop x y z ↔ x=L ∧ y=R ∧ z=d ∧ k=D) := by
  classical
  intro pop fits L R
  have fit : fits L R d D := by
    refine ⟨fun i => Nat.sub_add_cancel (bound.1 i), fun j => Nat.sub_add_cancel (bound.2 j), ?_⟩
    intro i j; dsimp [score]; rw [zero]; push_cast; ring
  have acct x y z k (hf : fits x y z k) : pop x y z + (∑ i,∑ j, z i j)=2 * (n + 1) * k := by
    have e := sum_congr rfl (fun i (_ : i ∈ univ) => hf.1 i)
    have f := sum_congr rfl (fun j (_ : j ∈ univ) => hf.2.1 j)
    rw [sum_add_distrib] at e f; rw [sum_comm (f := fun j i => z i j)] at f
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at e f
    dsimp [pop]; nlinarith only [e, f]
  refine ⟨fit, acct _ _ _ _ fit, ?_⟩; intro x y z k hf
  let c := z a b; have tab i j : z i j=d i j + c := by
    have v := hf.2.2 i j; dsimp [score] at v; dsimp [c]; omega
  have rr i : (∑ j, z i j)=(∑ j, d i j) + (n + 1) * c := by simp [tab, sum_add_distrib]
  have cc j : (∑ i, z i j)=(∑ i, d i j) + (n + 1) * c := by simp [tab, sum_add_distrib]
  have low : D + (n + 1) * c ≤ k := by
    rcases tight with ⟨i, v⟩|⟨j, v⟩
    · have h := hf.1 i; rw [rr, v] at h; omega
    · have h := hf.2.1 j; rw [cc, v] at h; omega
  have mass : (∑ i,∑ j, z i j)=(∑ i,∑ j, d i j) + (n + 1) * ((n + 1) * c) := by
    simp [rr, sum_add_distrib]
  have h0 := acct _ _ _ _ fit; have h1 := acct _ _ _ _ hf; rw [mass] at h1
  have scaled := Nat.mul_le_mul_left (2 * (n + 1)) low
  have floor : pop L R d + (n + 1) * ((n + 1) * c) ≤ pop x y z := by nlinarith only [scaled, h0, h1]
  refine ⟨by omega, ?_, ?_⟩
  · intro eq; have cz : c=0 := by
      by_contra no
      have h : 0<(n + 1) * ((n + 1) * c) := by positivity
      omega
    have zz : z=d := by funext i j; simpa [cz] using tab i j
    have kk : k=D := by
      rw [← eq, cz] at h1; simp only [Nat.mul_zero, Nat.add_zero] at h1
      have e : 2 * (n + 1) * k=2 * (n + 1) * D := h1.symm.trans h0
      exact Nat.eq_of_mul_eq_mul_left (by positivity) e
    subst k; subst z; refine ⟨?_, ?_, rfl, rfl⟩ <;> funext i
    · dsimp [L]; have h := hf.1 i; omega
    · dsimp [R]; have h := hf.2.1 i; omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

end MathlibExt.GameTheory.CrossDistrictApprovalPrice
