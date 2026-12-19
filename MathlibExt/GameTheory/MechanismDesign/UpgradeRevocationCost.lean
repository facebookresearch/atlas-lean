/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Joint implementation of early awards and later exclusions -/

@[expose] public section
namespace MathlibExt.GameTheory.UpgradeRevocationCost
open Finset

/-- **Revocations charged to one person when the allocation expands.** Equally
weighted tickets first name one recipient. At the later allocation everyone except
one named person is admitted. The two lists of ticket labels are known but their
pairing is not fixed. A revocation occurs exactly when the early winner becomes the
excluded person. Count such events for the specified person under a ticket bijection.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares allocations.
The coupled early award and later exclusion are specified here. -/
def revoked {I A : Type*} [Fintype I] [DecidableEq A] (f g : I → A) (e : Equiv.Perm I) (a : A) :=
  ∑ i, if f i=a ∧ g (e i)=a then 1 else 0

/-- **One ticket pairing minimizes every recipient's revocations simultaneously.**
Take any two fixed lists on the same finite ticket set, with arbitrary labels in a
finite set of people. A person's unavoidable revocation count is the positive part
of its early-award count plus its later-exclusion count less the ticket population.
Every pairing obeys all these lower bounds. One pairing attains them all together,
and so minimizes the compensation bill simultaneously for every nonnegative schedule
of individual whole-unit penalties. A complete coupling with no revocations exists
exactly when no person's two counts sum to more than the ticket population. Neither
independence nor divisibility of individual tickets is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares individual
and joint allocations. The simultaneous minimum over actual ticket pairings is derived here. -/
theorem pairing {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A] (f g : I → A) :
    let count := fun (v : I → A) a => ∑ i, if v i=a then 1 else 0
    let forced := fun a => count f a + count g a - Fintype.card I
    (∀ e a, forced a≤revoked f g e a) ∧ ∃ e : Equiv.Perm I,
      (∀ a, revoked f g e a=forced a) ∧
      (∀ fee : A → ℕ,∀ u : Equiv.Perm I, (∑ a, fee a * revoked f g e a)≤
        ∑ a, fee a * revoked f g u a) ∧
      ((∀ a, revoked f g e a=0) ↔ ∀ a, count f a + count g a≤Fintype.card I) := by
  classical
  intro count forced
  let hit := fun (e : Equiv.Perm I) i => if f i=g (e i) then 1 else 0
  let bad := fun e => ∑ i, hit e i
  have balance (e : Equiv.Perm I) a : count f a + count g a=
      ∑ i, ((if f i=a then 1 else 0) + (if g (e i)=a then 1 else 0)) := by
    dsimp [count]; rw [sum_add_distrib]; congr 1
    exact (Equiv.sum_comp e (fun i => if g i=a then (1 : ℕ) else 0)).symm
  have lower e a : forced a≤revoked f g e a := by
    dsimp [forced, revoked]; rw [balance e a]; apply Nat.sub_le_of_le_add
    rw [show Fintype.card I=∑ _i : I, (1 : ℕ) by simp]; rw [← sum_add_distrib]
    apply sum_le_sum; intro i _
    by_cases u : f i=a <;> by_cases v : g (e i)=a <;> simp [u, v]
  obtain ⟨e, _, best⟩ := exists_min_image (univ : Finset (Equiv.Perm I)) bad univ_nonempty
  have prevent x y a (hx : f x=a ∧ g (e x)=a) (hy : f y≠a ∧ g (e y)≠a) : False := by
    have ne : y≠x := fun z => hy.1 (z ▸ hx.1); let u := (Equiv.swap x y).trans e
    have good : hit u x=0 ∧ hit u y=0 := by
      dsimp [hit, u]; simp [hx.1, hx.2, hy.1, Ne.symm hy.2]
    have orig : hit e x=1 := by simp [hit, hx.1, hx.2]
    have mem : y ∈ univ.erase x := mem_erase.mpr ⟨ne, mem_univ y⟩
    have cost v : bad v=(∑ i ∈ (univ.erase x).erase y, hit v i) + hit v y + hit v x := by
      rw [sum_erase_add _ _ mem, sum_erase_add _ _ (mem_univ x)]
    have rest : (∑ i ∈ (univ.erase x).erase y, hit u i)=∑ i ∈ (univ.erase x).erase y, hit e i := by
      apply sum_congr rfl; intro i hi; have k := mem_erase.mp hi
      simp [hit, u, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp k.2).1 k.1]
    have lim := best u (mem_univ u); rw [cost u, cost e, good.1, good.2, orig, rest] at lim; omega
  have attained a : revoked f g e a=forced a := by
    by_cases has : ∃ i, f i=a ∧ g (e i)=a
    · obtain ⟨x, hx⟩ := has
      have id i : ((if f i=a then 1 else 0) + (if g (e i)=a then 1 else 0))=
          (1 : ℕ) + (if f i=a ∧ g (e i)=a then 1 else 0) := by
        have h := prevent x i a hx; split_ifs <;> simp_all
      have eq : count f a + count g a=Fintype.card I + revoked f g e a := by
        rw [balance e a]; calc _ = ∑ i, ((1 : ℕ) + (if f i=a ∧ g (e i)=a then 1 else 0)) :=
                             sum_congr rfl fun i _ => id i
                           _ = _ := by rw [sum_add_distrib]; simp [revoked]
      dsimp [forced]; omega
    · have empty : revoked f g e a=0 := by
        apply sum_eq_zero; intro i _
        simp only [show ¬(f i=a ∧ g (e i)=a) from fun v => has ⟨i, v⟩,↓reduceIte]
      have h := lower e a; omega
  refine ⟨lower, e, attained, ?_, ?_⟩
  · intro fee u; apply sum_le_sum; intro a _; rw [attained]; exact Nat.mul_le_mul_left _ (lower u a)
  · simp only [attained, forced, Nat.sub_eq_zero_iff_le]

end MathlibExt.GameTheory.UpgradeRevocationCost
