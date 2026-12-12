/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Splitting one public project across two matching accounts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SplitProjectMatch
open Finset Real

/-- **Quadratic matching entitlement net of the donors' own money.** For nonnegative
square-root gifts $u_i$, count the square of their sum toward project funding, less
the actual gifts $\sum_i u_i^2$. A fixed external pot shared with other projects in
proportion to match entitlements instead pays a fraction of the pot. Donor identities
are held fixed when comparing a unified project with two separate accounts.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, considers public projects.
The quadratic net match and account convention are defined here. -/
def entitlement {I : Type*} [Fintype I] (u : I → ℝ) := (∑ i, u i) ^ 2-∑ i, (u i) ^ 2

/-- **Account splitting preserves the match exactly at a common donation ratio.** Each
donor gives $u_i^2$ and $v_i^2$ to two accounts for the same project, with $u_i,v_i≥0$.
A unified account has entitlement $M$ and the split accounts together have $S$. Then
$S≤M$, with equality exactly when $u_i v_j=v_i u_j$ for every pair of donors, including
zero gifts. The entitlement loss is the sum over ordered pairs of the product of the
donors' combined root gifts minus their root-gift dot product. With competing match
weight $B>0$ and external pot $P>0$, the cash loss is exactly
$PB(M-S)/((B+M)(B+S))$, and it vanishes under precisely the same ratio condition.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, concerns project funding.
The split-account deficit and its equality conditions are proved here. -/
theorem split {I : Type*} [Fintype I] (u v : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (B P : ℝ) (other : 0 < B) (pot : 0 < P) :
    let h := fun i => sqrt ((u i) ^ 2 + (v i) ^ 2); let M := entitlement h
    let S := entitlement u + entitlement v; let cash := fun w : ℝ => P * w / (B + w)
    let same := ∀ i j, u i * v j=v i * u j
    M - S=(∑ i,∑ j, (h i * h j - (u i * u j + v i * v j))) ∧ 0 ≤ S ∧ S ≤ M ∧
      (M=S ↔ same) ∧ cash M - cash S=P * B * (M - S) / ((B + M) * (B + S)) ∧
      (cash M=cash S ↔ same) := by
  classical
  intro h M S cash same
  have sq i : (h i) ^ 2=(u i) ^ 2 + (v i) ^ 2 := sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn i : 0 ≤ h i := sqrt_nonneg _
  let gap := fun i j => h i * h j - (u i * u j + v i * v j)
  have dot i j : 0 ≤ u i * u j + v i * v j :=
    add_nonneg (mul_nonneg (hu i) (hu j)) (mul_nonneg (hv i) (hv j))
  have diff i j : (h i * h j) ^ 2 - (u i * u j + v i * v j) ^ 2=(u i * v j - v i * u j) ^ 2 := by
    rw [mul_pow, sq, sq]; ring
  have pos i j : 0 ≤ gap i j := by
    apply sub_nonneg.mpr; apply (sq_le_sq₀ (dot i j) (mul_nonneg (hn i) (hn j))).1
    linarith only [diff i j, sq_nonneg (u i * v j - v i * u j)]
  have zero i j : gap i j=0 ↔ u i * v j=v i * u j := by
    change h i * h j - (u i * u j + v i * v j)=0 ↔ _; rw [sub_eq_zero]
    rw [← sq_eq_sq₀ (mul_nonneg (hn i) (hn j)) (dot i j)]
    have d := diff i j; constructor
    · intro eq; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [d, eq]))
    · intro eq; rw [eq, sub_self] at d; linarith only [d]
  have expand (f : I → ℝ) : (∑ i, f i) ^ 2=∑ i,∑ j, f i * f j := by rw [pow_two, Finset.sum_mul_sum]
  have identity : M - S=∑ i,∑ j, gap i j := by
    dsimp [M, S, entitlement]; simp_rw [sq]; rw [sum_add_distrib]; simp_rw [expand]; dsimp [gap]
    simp_rw [sum_sub_distrib, sum_add_distrib]; ring
  have en (f : I → ℝ) (nf : ∀ i, 0 ≤ f i) : 0 ≤ entitlement f := by
    apply sub_nonneg.mpr; rw [expand]; apply sum_le_sum; intro i _; rw [pow_two]
    exact single_le_sum (fun j _ => mul_nonneg (nf i) (nf j)) (mem_univ i)
  have sn : 0 ≤ S := add_nonneg (en u hu) (en v hv)
  have p i := sum_nonneg (fun j (_ : j ∈ univ) => pos i j)
  have le : S ≤ M := by linarith only [identity, sum_nonneg (fun i (_ : i ∈ univ) => p i)]
  have eqv : M=S ↔ same := by
    rw [← sub_eq_zero, identity, sum_eq_zero_iff_of_nonneg (fun i _ => p i)]
    constructor
    · intro z i j; have e := z i (mem_univ i); exact (zero i j).1
        ((sum_eq_zero_iff_of_nonneg (fun j _ => pos i j)).1 e j (mem_univ j))
    · intro e i _; exact sum_eq_zero (fun j _ => (zero i j).2 (e i j))
  have d1 := add_pos_of_pos_of_nonneg other (sn.trans le)
  have d2 := add_pos_of_pos_of_nonneg other sn
  have cashGap : cash M - cash S=P * B * (M - S) / ((B + M) * (B + S)) := by
    dsimp [cash]; field_simp [d1.ne', d2.ne']; ring
  refine ⟨identity, sn, le, eqv, cashGap, ?_⟩
  rw [← eqv,← sub_eq_zero, cashGap, div_eq_zero_iff, or_iff_left (mul_pos d1 d2).ne', mul_eq_zero,
    or_iff_right (mul_pos pot other).ne', sub_eq_zero]

end MathlibExt.GameTheory.SplitProjectMatch
