/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Fixed-weight Hamming consensus

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan defines Hamming distance and studies decoding
radius. This sum-of-distances consensus problem imposes a cardinality constraint instead and is
derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ConstantWeightConsensusRegret
open Finset
variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R]

/-- **Total weighted mismatch count.** Specify the output word by the finite set of its one
positions. Each observed word incurs its Hamming distance to that word, multiplied by its
own frequency. This is an aggregate loss, not a decoding radius.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan defines normalized distance for individual
words. This weighted sum uses mismatch counts without normalization. -/
noncomputable def loss (w : R → ℝ) (x : R → I → Bool) (S : Finset I) :=
  ∑ i, ∑ r, if x r i=decide (i ∈ S) then 0 else w r

/-- **Advantage of a one.** At one coordinate, add the weight of observations voting one
and subtract the weight of observations voting zero. Changing the consensus from zero to
one saves exactly this much mismatch cost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. The book studies distances between codewords. This
coordinate advantage for aggregate consensus is local. -/
noncomputable def gain (w : R → ℝ) (x : R → I → Bool) (i : I) := ∑ r, if x r i then w r else -w r

/-- **Regret and optimality at fixed weight.** For a finite coordinate set and finite
weighted binary observations, any chosen consensus minimizes weighted mismatch loss among
all words of its own weight iff every selected coordinate has at least the advantage of
every unselected coordinate. The regret against any alternative is exactly the difference
of the two exchanged advantage sums. Real weights are allowed; nonnegative weights have the
usual frequency interpretation. Strict inequality is not required across a tie.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4, pp. 133–134. Vadhan studies ordinary Hamming decoding. This
prescribed-weight median certificate and exact comparison are derived here. -/
theorem exchange (w : R → ℝ) (x : R → I → Bool) (S : Finset I) :
    (∀ T : Finset I, loss w x S-loss w x T =
      (∑ i ∈ T \ S,gain w x i)-(∑ i ∈ S \ T,gain w x i)) ∧
    ((∀ T : Finset I, T.card=S.card → loss w x S ≤ loss w x T) ↔
      ∀ i ∈ S, ∀ j ∉ S, gain w x j ≤ gain w x i) := by
  classical
  have formula (T : Finset I) : loss w x T = loss w x ∅ - ∑ i ∈ T,gain w x i := by
    have e : (∑ i, if i ∈ T then gain w x i else 0) = ∑ i ∈ T,gain w x i := by simp
    rw [← e]; unfold loss; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    by_cases m : i ∈ T
    · simp only [m,decide_true,notMem_empty,decide_false,ite_true,gain,← sum_sub_distrib]
      apply sum_congr rfl; intro r _; cases x r i <;> simp
    · simp [m]
  have ex (T : Finset I) : loss w x S-loss w x T =
        (∑ i ∈ T \ S,gain w x i)-(∑ i ∈ S \ T,gain w x i) := by
    rw [formula S,formula T]; have p := sum_sdiff (f := gain w x) (inter_subset_left : S ∩ T ⊆ S)
    have q := sum_sdiff (f := gain w x) (inter_subset_right : S ∩ T ⊆ T)
    simp only [sdiff_inter_self_left,sdiff_inter_self_right] at p q; linarith
  refine ⟨ex,?_⟩; constructor
  · intro h i hi j hj
    let T := insert j (S.erase i); have ne : j ∉ S.erase i := fun m ↦ hj (mem_of_mem_erase m)
    have card : T.card=S.card := by
      rw [show T=insert j (S.erase i) by rfl,card_insert_of_notMem ne,card_erase_of_mem hi]
      have := card_pos.mpr ⟨_,hi⟩; omega
    have p := h T card; rw [formula S,formula T] at p; dsimp [T] at p; rw [sum_insert ne] at p
    have z := sum_erase_add S (gain w x) hi; linarith
  · intro h T eq
    let U := T \ S; let V := S \ T
    have sz : U.card=V.card := card_sdiff_comm eq
    have cmp : (∑ j ∈ U,gain w x j) ≤ ∑ i ∈ V,gain w x i := by
      by_cases ne : V.Nonempty
      · obtain ⟨i,vi,lo⟩ := V.exists_min_image (gain w x) ne
        have p := sum_le_sum (s := U) (fun j hj ↦ h i (mem_sdiff.mp vi).1 j (mem_sdiff.mp hj).2)
        have q := sum_le_sum (s := V) (fun j hj ↦ lo j hj)
        simp only [sum_const,nsmul_eq_mul,sz] at p q; exact p.trans q
      · have a : V=∅ := not_nonempty_iff_eq_empty.mp ne
        have b : U=∅ := card_eq_zero.mp (by rw [sz,a,card_empty]); simp [a,b]
    have z := ex T; change (∑ j ∈ T \ S, gain w x j) ≤ ∑ i ∈ S \ T,gain w x i at cmp; linarith

end MathlibExt.InformationTheory.ConstantWeightConsensusRegret
