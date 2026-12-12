/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Delete-one dispersion of pair averages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan treats averages of sampled values. The finite delete-one identities for scores of
observation pairs are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.DeleteOnePairScoreLedger
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Ordered-pair score remaining after a deletion.** Remove every ordered pair
incident to one index. For a symmetric zero-diagonal score this is twice the surviving
unordered-pair total. No independence of scores sharing an index is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan studies averages of finite observations. The delete-one pair statistic is defined here. -/
noncomputable def remaining (w : I → I → ℝ) (i : I) :=
  ∑ j,∑ k,if j=i ∨ k=i then 0 else w j k

/-- **Delete-one dispersion of a symmetric pair average.** For at least three
indices, let $T$ average the scores over distinct ordered pairs. The leave-one-out
averages themselves average to $T$. The pseudo-value at $i$ is $nT-(n-1)T_{-i}$.
Its excess over $T$ equals twice the centered row total divided by $n-2$. The jackknife
variance is the sum of squared pseudo-value deviations divided by $n(n-1)$, and is zero
exactly when every row has the same total. Individual pair scores need not be equal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, second moments, pp. 68–69.
Vadhan discusses second moments of sample averages. These finite delete-one identities are proved
here. -/
theorem deleteOne (w : I → I → ℝ) (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0)
    (size : 3 ≤ Fintype.card I) :
    let n : ℝ := Fintype.card I; let row := fun i ↦ ∑ j,w i j; let W := ∑ i,row i
    let T := W/(n*(n-1)); let L := fun i ↦ remaining w i/((n-1)*(n-2))
    let P := fun i ↦ n*T-(n-1)*L i; let V := (∑ i,(P i-T)^2)/(n*(n-1))
    (∀ i,remaining w i=W-2*row i) ∧ (∑ i,L i)/n=T ∧
      (∀ i,P i-T=2*(row i-W/n)/(n-2)) ∧
      V=4*(∑ i,(row i-W/n)^2)/(n*(n-1)*(n-2)^2) ∧ (V=0 ↔ ∀ i,row i=W/n) := by
  classical
  intro n row W T L P V
  have three : (3:ℝ) ≤ n := by dsimp [n]; exact_mod_cast size
  have np : n ≠ 0 := by linarith
  have n1 : n-1 ≠ 0 := by linarith
  have n2 : n-2 ≠ 0 := by linarith
  have rem i : remaining w i=W-2*row i := by
    have cell j k : (if j=i ∨ k=i then 0 else w j k)=
        w j k-(if j=i then w i k else 0)-(if k=i then w j i else 0) := by
      by_cases a : j=i <;> by_cases b : k=i <;> simp_all
    dsimp [remaining]; simp_rw [cell,sum_sub_distrib]
    have r j : (∑ k,if j=i then w i k else 0)=if j=i then row i else 0 := by
      by_cases eq : j=i <;> simp [eq,row]
    simp_rw [r]; simp only [sum_ite_eq',mem_univ,ite_true]; have col : (∑ j,w j i)=row i := by
      dsimp [row]; apply sum_congr rfl; intro j _; exact sym j i
    change W-row i-(∑ j,w j i)=_; rw [col]; ring
  have pseudo i : P i-T=2*(row i-W/n)/(n-2) := by dsimp only [P,L,T]; rw [rem]; field_simp; ring
  have avg : (∑ i,L i)/n=T := by
    dsimp only [L,T]
    simp_rw [rem,← sum_div,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    change ((n*W-2*W)/_)/n=_; field_simp
  have variance : V=4*(∑ i,(row i-W/n)^2)/(n*(n-1)*(n-2)^2) := by
    dsimp only [V]; simp_rw [pseudo,div_pow,mul_pow,← sum_div,← mul_sum]
    generalize (∑ i,(row i-W/n)^2)=s; field_simp; ring
  refine ⟨rem,avg,pseudo,variance,⟨?_,?_⟩⟩
  · intro zero i; rw [variance] at zero
    have den : n*(n-1)*(n-2)^2 ≠ 0 := by positivity
    have prod := (div_eq_zero_iff.mp zero).resolve_right den
    have eq := (mul_eq_zero.mp prod).resolve_left (by norm_num)
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (row j-W/n))).mp eq i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
  · intro same; rw [variance]; simp_rw [same,sub_self]; simp

end MathlibExt.Probability.DeleteOnePairScoreLedger
