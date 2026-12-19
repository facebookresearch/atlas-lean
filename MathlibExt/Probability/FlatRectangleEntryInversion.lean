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
# Inverting two flat-source averages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources and Lemma 6.10, pp. 173–174; §8.2.4, two independent sources, p. 302. Vadhan
describes flat sources and two independent source blocks. The sharp inverse inequality is for
arbitrary real score tables and is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FlatRectangleEntryInversion
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

private theorem singleSide {A : Type*} [Fintype A] (f : A → ℝ) (k : ℕ)
    (pos : 0 < k) (room : k < Fintype.card A) (ε : ℝ)
    (bound : ∀ T : Finset A,T.card=k → |∑ j ∈ T,f j| ≤ (k:ℝ)*ε) (i : A) :
    |f i| ≤ (2*(k:ℝ)-1)*ε := by
  classical
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq (s := univ.erase i)
    (show k≤(univ.erase i).card by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  have no : i ∉ T := fun h ↦ (mem_erase.mp (sub h)).1 rfl
  let s := ∑ j ∈ T,f j
  let z := fun j ↦ ∑ u ∈ insert i (T.erase j),f u
  have cell j (hj : j ∈ T) : z j=f i+s-f j := by
    dsimp [z]; rw [sum_insert (fun h ↦ no (mem_of_mem_erase h))]; have eq := sum_erase_add T f hj
    dsimp only [s]; linarith
  have id : (∑ j ∈ T,z j)=k*f i+((k:ℝ)-1)*s := by
    rw [sum_congr rfl cell,sum_sub_distrib,sum_const,nsmul_eq_mul,size]; change _-s=_; ring
  have modz j (hj : j ∈ T) : |z j| ≤ (k:ℝ)*ε := bound _ (by
    rw [card_insert_of_notMem (fun h ↦ no (mem_of_mem_erase h)),card_erase_add_one hj,size])
  have sumBound := (abs_sum_le_sum_abs _ T).trans (sum_le_sum modz)
  rw [sum_const,nsmul_eq_mul,size] at sumBound
  have kpos : (0:ℝ)<k := by exact_mod_cast pos
  have k1 : 0≤(k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤k from pos))
  have absS : |s|≤(k:ℝ)*ε := bound _ size
  have tri := abs_sub (∑ j ∈ T,z j) (((k:ℝ)-1)*s)
  have eq : (∑ j ∈ T,z j)-((k:ℝ)-1)*s=k*f i := by rw [id]; ring
  rw [eq,abs_mul,abs_of_pos kpos,abs_mul,abs_of_nonneg k1] at tri
  have sc := mul_le_mul_of_nonneg_left absS k1
  apply le_of_mul_le_mul_left (a := (k:ℝ)) _ kpos; nlinarith

private def spike {K : Type*} [DecidableEq K] (u : K) (k : ℕ) (x : K) : ℝ :=
  (if x=u then 2*(k:ℝ) else 0)-1

private theorem mag {K : Type*} [DecidableEq K] (u : K) (T : Finset K) (m : ℕ) (h : T.card = m) :
    |∑ x ∈ T,spike u m x|=m := by
  dsimp [spike]; rw [sum_sub_distrib]; simp only [sum_ite_eq',sum_const,nsmul_eq_mul,h,mul_one]
  have nn : 0≤(m:ℝ) := Nat.cast_nonneg _
  by_cases yes : u ∈ T
  · rw [ite_eq_left yes,show 2*(m:ℝ)-m=m by ring,abs_of_nonneg nn]
  · rw [ite_eq_right yes,zero_sub,abs_neg,abs_of_nonneg nn]

/-- **Sum on a rectangle of prescribed support sizes.** Sum a real score over the
product of a row support and a column support. Division by the product of their sizes
would give its expectation under independent laws uniform on those supports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources and Lemma 6.10, pp. 173–174; §8.2.4, two independent sources, p. 302. Vadhan
discusses independent sources and flat laws. Here the score table may be real-valued. -/
noncomputable def rectangle (f : I → J → ℝ) (S : Finset I) (T : Finset J) := ∑ i ∈ S,∑ j ∈ T,f i j

/-- **Sharp entry bound from all flat rectangle means.** Let the row and column
support sizes be positive and strictly smaller than their ambient alphabet sizes. If
every such rectangle mean has absolute value at most $e$, each entry has magnitude at
most $(2k-1)(2l-1)e$. On the same alphabets a real rank-one score table achieves this
factor at any chosen entry while all fixed-size rectangle means have magnitude one.
This inverse statement is for real scores, not a construction of a Boolean extractor.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources and Lemma 6.10, pp. 173–174; §8.2.4, two independent sources, p. 302. Vadhan
describes two independent weak sources and uniform laws on subsets. The sharp inverse bound for
real rectangle scores is proved here. -/
theorem sharp (k l : ℕ) (pk : 0 < k) (pl : 0 < l) (rk : k < Fintype.card I)
    (rl : l < Fintype.card J)
    (i : I) (j : J) :
    let A := 2*(k:ℝ)-1; let B := 2*(l:ℝ)-1
    (∀ (f : I → J → ℝ) (e : ℝ),(∀ S T,S.card=k → T.card=l → |rectangle f S T| ≤ k*(l:ℝ)*e) →
      |f i j| ≤ A*B*e) ∧ ∃ f : I → J → ℝ,f i j=A*B ∧
        ∀ S T,S.card=k → T.card=l → |rectangle f S T|=k*(l:ℝ) := by
  classical
  intro A B; constructor
  · intro f e all
    have row T (hl : T.card=l) : |∑ y ∈ T,f i y|≤(l:ℝ)*(A*e) := by
      have res := singleSide (fun x ↦ ∑ y ∈ T,f x y) k pk rk ((l:ℝ)*e)
        (fun S hk ↦ by simpa only [mul_assoc,rectangle] using all S T hk hl) i
      dsimp only [A]; nlinarith
    have res := singleSide (f i) l pl rl (A*e) row j; dsimp only [B]; nlinarith
  · refine ⟨fun x y ↦ spike i k x*spike j l y,by simp [spike,A,B],?_⟩
    intro S T hk hl; dsimp [rectangle]
    simp_rw [← mul_sum,← sum_mul,abs_mul,mag _ _ _ hk,mag _ _ _ hl]

end MathlibExt.Probability.FlatRectangleEntryInversion
