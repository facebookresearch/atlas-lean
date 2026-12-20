/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Optimal order for successful chained lookups

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan analyzes a
dictionary requiring no collisions on stored keys. The ordered chaining model and its exact
inversion cost are derived here rather than attributed to that example.
-/

@[expose] public section
namespace MathlibExt.Probability.OrderedHashChainProbeCost
open Finset
variable {I R B : Type*} [Fintype I] [LinearOrder I] [Fintype R] [DecidableEq B]

/-- **Successful comparison count.** The stored keys have distinct traversal ranks, and a
lookup scans only keys in its hash bucket. Count the query's own comparison and all earlier
keys colliding with it. A global order restricts to an order in each bucket.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. Vadhan stores one key
per bucket if there are no collisions. This chaining cost for successful queries is local. -/
def probes (rank : Equiv.Perm I) (h : I → B) (i : I) :=
  1 + #{j | rank j < rank i ∧ h j=h i}

/-- **Weighted search work.** For arbitrary real seed weights `p`, hash functions `H r`,
real key weights `w` and a traversal order `rank`, this is the sum over seeds `r` of `p r` times
the sum over keys `i` of `w i` times the comparison count `probes rank (H r) i`. When `p` is a
probability law on the seeds and `w` is nonnegative, it is the expected weighted comparison
count of successful lookups.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. The source gives an
upper bound for collision-free hashing. This workload charges search along collision chains. -/
noncomputable def work (p : R → ℝ) (H : R → I → B) (w : I → ℝ) (rank : Equiv.Perm I) :=
  ∑ r, p r*∑ i, w i*probes rank (H r) i

/-- **Exact inversion penalty.** For finitely many ordered keys, assume real key weights `w`
that are nonincreasing in the key order (they may be negative). Under any nonnegative seed
weights summing to one, the original order minimizes `work` over all permutations. Every inverted
pair contributes exactly its collision probability times its weight difference to the
excess. The two works are equal exactly when every inverted pair with positive collision
probability has equal weights. The proof requires no independence
between collisions of different pairs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, p. 67. The source asks for
few pair collisions in a dictionary. The exact comparison-cost identity for arbitrary known pair
laws is derived here. -/
theorem optimal (p : R → ℝ) (H : R → I → B) (hp : ∀ r, 0 ≤ p r) (unit : ∑ r, p r = 1)
    (w : I → ℝ) (sorted : Antitone w) (σ : Equiv.Perm I) :
    let C := fun i j ↦ ∑ r, if H r i=H r j then p r else 0
    let inv := fun i j ↦ i<j ∧ σ j<σ i
    let D := fun i j ↦ if inv i j then C i j*(w i-w j) else 0
    work p H w σ - work p H w (Equiv.refl _) = (∑ i, ∑ j,D i j) ∧
      work p H w (Equiv.refl _) ≤ work p H w σ ∧
      (work p H w σ = work p H w (Equiv.refl _) ↔ ∀ i j, inv i j → 0 < C i j → w i=w j) := by
  classical
  intro C inv D
  have sym i j : C i j=C j i := by simp [C,eq_comm]
  let charge := fun (τ : Equiv.Perm I) i j ↦ if τ i<τ j then C i j*w j else 0
  have formula (τ : Equiv.Perm I) : work p H w τ = (∑ i, w i) + ∑ i, ∑ j,charge τ i j := by
    unfold work; have ex r i : w i*probes τ (H r) i = w i + ∑ j,
        if τ j<τ i ∧ H r j=H r i then w i else 0 := by
      simp only [probes,Nat.cast_add,Nat.cast_one,mul_add,mul_one,← sum_filter,sum_const,
        nsmul_eq_mul,mul_comm]
    simp_rw [ex,sum_add_distrib,mul_add]; rw [sum_add_distrib,← sum_mul,unit,one_mul]; congr 1
    simp_rw [mul_sum]
    rw [sum_comm]; conv_lhs => enter [2,i]; rw [sum_comm]
    rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    dsimp [charge,C]; by_cases e : τ i<τ j
    · simp [e,mul_ite,ite_mul,sum_mul]
    · simp [e]
  have pair i j : (charge σ i j-charge (Equiv.refl _) i j) +
      (charge σ j i-charge (Equiv.refl _) j i) = D i j+D j i := by
    dsimp [charge,D,inv]; rcases lt_trichotomy i j with h|rfl|h
    · have ne := σ.injective.ne h.ne; rcases lt_or_gt_of_ne ne with l|l <;>
        simp [h,h.not_gt,l,l.not_gt,sym j i]; ring
    · simp
    · have ne := σ.injective.ne h.ne; rcases lt_or_gt_of_ne ne with l|l <;>
        simp [h,h.not_gt,l,l.not_gt,sym j i]; ring
  have twice (g : I → I → ℝ) : 2*(∑ i, ∑ j,g i j) = ∑ i, ∑ j,(g i j+g j i) := by
    simp_rw [sum_add_distrib]; conv_rhs => rhs; rw [sum_comm]
    ring
  have e : work p H w σ - work p H w (Equiv.refl _) = ∑ i, ∑ j,D i j := by
    have z := twice (fun i j ↦ charge σ i j-charge (Equiv.refl _) i j)
    simp_rw [pair] at z; rw [← twice D] at z; simp_rw [sum_sub_distrib] at z
    rw [formula,formula]; linarith
  have nn i j : 0 ≤ D i j := by
    dsimp [D]; split_ifs with h
    · exact mul_nonneg (sum_nonneg fun r _ ↦ by split_ifs <;> simp [hp])
        (sub_nonneg.mpr (sorted h.1.le))
    · rfl
  refine ⟨e,sub_nonneg.mp (e ▸ sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ nn i j),?_⟩
  rw [← sub_eq_zero,e,sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg fun j _ ↦ nn i j)]
  simp only [mem_univ,true_implies]
  constructor
  · intro h i j inverted pos
    have q := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn i j)).mp (h i) j (mem_univ _)
    dsimp [D] at q; rw [ite_eq_left inverted] at q
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left pos.ne')
  · intro h i; apply sum_eq_zero; intro j _; by_cases g : inv i j
    · have cn : 0 ≤ C i j := sum_nonneg fun r _ ↦ by split_ifs <;> simp [hp]
      by_cases z : C i j=0
      · simp [D,g,z]
      · simp [D,g,h i j g (cn.lt_of_ne (Ne.symm z))]
    · simp [D,g]

end MathlibExt.Probability.OrderedHashChainProbeCost
