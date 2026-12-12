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
# Moments of translated word agreement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §3.5.4, second-moment expansion, pp. 68–69. Vadhan defines Hamming
distance at aligned coordinates. Here the correspondence is a random translation; the
product-of-lags formula is not an optimization over arbitrary permutations.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ShiftedWordAgreementMoments
open Finset
variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- **Signed agreement under a common translation.** Multiply the first word by a
translated copy of the second and sum over the finite index group. For sign encodings of
binary words this is the group size minus twice the number of unequal aligned symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §3.5.4, second-moment expansion, pp. 68–69. Vadhan measures
disagreement in fixed positions. Translating the second word introduces a common alignment
offset, not independent shuffles at each position. -/
noncomputable def score (x y : G → ℝ) (t : G) := ∑ i,x i*y (i+t)

/-- **Translation score moments are products of lag statistics.** For two real score
words on a finite abelian group, sum their agreement over all shifts. The first sum is
the product of the two symbol sums. The sum of squared agreements is the dot product of
their two autocorrelation tables by lag. The upper expression for this second moment
meets the constant-score lower bound exactly when every shift has the same score. In
the binary sign case this is equivalent to having the same Hamming distance at every shift.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §3.5.4, second-moment expansion, pp. 68–69. The Hamming distance
in the source counts mismatches at aligned positions. The lag pairing and equality
characterization here concern random translations rather than maximum agreement over arbitrary
permutations. -/
theorem moments (x y : G → ℝ) :
    let N : ℝ := Fintype.card G; let S := (∑ i,x i)*(∑ i,y i)
    let K := ∑ h,score x x h*score y y h
    (∑ t,score x y t)=S ∧ (∑ t,(score x y t)^2)=K ∧ S^2 ≤ N*K ∧
      (S^2=N*K ↔ ∀ t,score x y t=S/N) := by
  classical
  intro N S K
  have shift (a : G) (f : G → ℝ) : (∑ t,f (a+t))=∑ u,f u := Equiv.sum_comp (Equiv.addLeft a) f
  have first : (∑ t,score x y t)=S := by
    unfold score; rw [sum_comm]; simp_rw [← mul_sum,shift,← sum_mul]; rfl
  have inner (i j : G) : (∑ t,y (i+t)*y (j+t))=score y y (j-i) := by
    have e := shift i (fun t ↦ y t*y (t+(j-i)))
    simpa only [score,show ∀ t : G,i+t+(j-i)=j+t by intro t; abel] using e
  have second : (∑ t,(score x y t)^2)=K := by
    have pt t : (score x y t)^2=∑ i,∑ j,(x i*x j)*(y (i+t)*y (j+t)) := by
      rw [score,sq,sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl
      intro j _; ring
    have rearr : K=∑ i,∑ h,x i*x (i+h)*score y y h := by
      have expand h : score x x h=(∑ i,x i*x (i+h)) := rfl
      dsimp only [K]; simp_rw [expand,sum_mul]; exact sum_comm
    rw [rearr]; simp_rw [pt]; rw [sum_comm]
    apply sum_congr rfl; intro i _; rw [sum_comm]; simp_rw [← mul_sum,inner]
    have e := shift i (fun j ↦ x i*x j*score y y (j-i))
    simpa only [add_sub_cancel_left] using e.symm
  have np : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos (α := G)
  have gap : (∑ t,(N*score x y t-S)^2)=N*(N*K-S^2) := by
    have pt t : (N*score x y t-S)^2=N^2*(score x y t)^2-2*N*S*score x y t+S^2 := by ring
    simp_rw [pt,sum_add_distrib,sum_sub_distrib,← mul_sum,first,second,sum_const,card_univ,
      nsmul_eq_mul]
    change _+N*S^2=_; ring
  have nn : 0 ≤ ∑ t,(N*score x y t-S)^2 := sum_nonneg fun t _ ↦ sq_nonneg _
  refine ⟨first,second,by nlinarith [nonneg_of_mul_nonneg_right (gap ▸ nn) np],⟨?_,?_⟩⟩
  · intro eq t; have z : (∑ t,(N*score x y t-S)^2)=0 := by rw [gap,eq,sub_self,mul_zero]
    have e := (sum_eq_zero_iff_of_nonneg (fun t _ ↦ sq_nonneg (N*score x y t-S))).mp z t
      (mem_univ _)
    apply (eq_div_iff np.ne').mpr; nlinarith [sq_eq_zero_iff.mp e]
  · intro flat; have e t : N*score x y t-S=0 := by rw [flat t]; field_simp; ring
    simp_rw [e,zero_pow (by decide : 2≠0),sum_const_zero] at gap
    linarith [(mul_eq_zero.mp gap.symm).resolve_left np.ne']

/-- **Signed alignment counts Hamming mismatches on a binary word.** For two bit
words on a finite abelian group, each disagreement changes a contribution from one to
minus one. Thus constancy of their signed score is exactly constancy of mismatch counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2, p. 133; §3.5.4, second-moment expansion, pp. 68–69. Vadhan defines
relative Hamming distance; the identity here uses the unnormalized number of mismatches and a
translated second word. -/
theorem bits (x y : G → Bool) (t : G) :
    score (fun i ↦ if x i then 1 else -1) (fun i ↦ if y i then 1 else -1) t=
      (Fintype.card G:ℝ)-2*(#{i | x i ≠ y (i+t)}:ℕ) := by
  have pt i : ((if x i then 1 else -1):ℝ)*(if y (i+t) then 1 else -1)=
      1-2*(if x i ≠ y (i+t) then 1 else 0) := by cases x i <;> cases y (i+t) <;> norm_num
  simp only [score,pt,sum_sub_distrib,← mul_sum,card_filter,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  push_cast; rfl

end MathlibExt.InformationTheory.ShiftedWordAgreementMoments
