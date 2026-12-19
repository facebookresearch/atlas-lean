/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Exact graph-constrained hash counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan applies a union
bound for a collision-free static dictionary. The exact formula for a prescribed conflict graph
and its component count are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.HashConflictSubsetExpansion
open Finset
variable {V E : Type*} [Fintype V]

/-- **Components of selected equality edges.** Identify the endpoints of each edge in a
finite selected set. The quotient also identifies endpoints along paths in either direction
and leaves isolated keys in separate components. Repeated edge indices cause no trouble.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. The book considers
colliding pairs of stored keys. The quotient for a selected family of constraints is defined
here. -/
abbrev Components (a b : E → V) (T : Finset E) := Quot (fun x y ↦ ∃ e ∈ T, a e=x ∧ b e=y)

open Classical in
/-- **Count tables satisfying selected collisions.** For finite keys and finite buckets,
a table taking equal values at every selected endpoint pair is exactly a free assignment of
one bucket to each component. In particular isolated keys still supply a factor of the full
bucket count. Empty types follow the usual convention for the zeroth power.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan computes pair
collision probabilities for a single pair. The full conjunction count for shared keys is derived
here. -/
theorem equalities (a b : E → V) (T : Finset E) (B : Type*) [Fintype B] :
    #{h : V → B | ∀ e ∈ T, h (a e)=h (b e)} = (Fintype.card B)^Nat.card (Components a b T) := by
  classical
  let _ := Fintype.ofFinite (Components a b T)
  let S := univ.filter (fun h : V → B ↦ ∀ e ∈ T,h (a e)=h (b e))
  let e : S ≃ (Components a b T → B) := {
    toFun := fun h ↦ Quot.lift h.val (by
      rintro _ _ ⟨i,hi,rfl,rfl⟩; exact (mem_filter.mp h.property).2 i hi)
    invFun := fun f ↦ ⟨fun x ↦ f (Quot.mk _ x),mem_filter.mpr ⟨mem_univ _,fun i hi ↦
      congrArg f (Quot.sound ⟨i,hi,rfl,rfl⟩)⟩⟩
    left_inv := fun h ↦ rfl
    right_inv := fun f ↦ by funext q; induction q using Quot.inductionOn; rfl }
  simpa only [Fintype.card_coe,Fintype.card_fun,Nat.card_eq_fintype_card] using Fintype.card_congr e

open Classical in
/-- **Conflict-free count by component inclusion–exclusion.** For completely random shared
hashing into a finite bucket alphabet, the number of assignments avoiding every forbidden
pair is the alternating sum over all subsets of constraints. Each selected subset contributes
the bucket count raised to its component count. Divide by the number of all tables for a
probability when that count is nonzero. This exact law need not hold for pairwise independent
families; loops are impossible constraints and parallel copies are redundant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan bounds the
probability of at least one collision by adding the pair bounds. This exact intersection
expansion for a specified graph is derived here. -/
theorem avoid (a b : E → V) (G : Finset E) (B : Type*) [Fintype B] :
    (#{h : V → B | ∀ e ∈ G,h (a e) ≠ h (b e)} : ℤ) =
      ∑ T ∈ G.powerset, (-1:ℤ)^T.card*(Fintype.card B)^Nat.card (Components a b T) := by
  classical
  let v := fun (h : V → B) e ↦ if h (a e)=h (b e) then (-1:ℤ) else 0
  have good (h : V → B) : ∏ e ∈ G,(1+v h e) = if ∀ e ∈ G,h (a e) ≠ h (b e) then 1 else 0 := by
    split_ifs with ok
    · apply prod_eq_one; intro i hi; simp [v,ok i hi]
    · push Not at ok; obtain ⟨i,hi,eq⟩ := ok; apply prod_eq_zero hi; simp [v,eq]
  have bad (T : Finset E) (h : V → B) : ∏ e ∈ T,v h e =
      if ∀ e ∈ T,h (a e)=h (b e) then (-1:ℤ)^T.card else 0 := by
    split_ifs with all
    · rw [prod_congr rfl (fun i hi ↦ show v h i = -1 by simp [v,all i hi]),prod_const]
    · push Not at all; obtain ⟨i,hi,ne⟩ := all; exact prod_eq_zero hi (by simp [v,ne])
  have col (T : Finset E) : (∑ h : V → B, ∏ e ∈ T,v h e) =
      (-1:ℤ)^T.card*(Fintype.card B)^Nat.card (Components a b T) := by
    simp_rw [bad,← sum_filter,sum_const,nsmul_eq_mul,equalities]; push_cast; ring
  have row : (#{h : V → B | ∀ e ∈ G,h (a e) ≠ h (b e)} : ℤ) = ∑ h : V → B, ∏ e ∈ G,(1+v h e) := by
    simp_rw [good,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [row]; simp_rw [prod_one_add]; rw [sum_comm]; exact sum_congr rfl fun T _ ↦ col T

end MathlibExt.Probability.HashConflictSubsetExpansion
