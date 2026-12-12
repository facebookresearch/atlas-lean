/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identifiability from the first missing sample label

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan studies repeated independent samples. The
least-absent readout and its exact depth of identifiability are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.LeastAbsentLabelSamplingDepth
open Finset

/-- **Coverage of the earlier labels and one additional label after fixed sampling.**
Record each draw of an earlier label, using a blank for any other draw. If there are $b$
blanks, the mass of their assignments with at least one new label is $r^b-(r-z)^b$, where
$r$ is total mass outside the earlier labels and $z$ the new mass. Only records containing
every earlier label can cover the prefix. This is the tail of the least-absent-label report.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan samples independently from a finite
domain. The partially labeled records and the prefix coverage readout are defined here. -/
noncomputable def cover (k j : ℕ) (p : Fin j → ℝ) (r z : ℝ) :=
  ∑ f : Fin k → Option (Fin j),let b := (univ.filter (fun t ↦ f t=none)).card
    if ∀ i,∃ t,f t=some i then (∏ t,(f t).elim (1:ℝ) p)*(r^b-(r-z)^b) else 0

/-- **Fixed sample depth cuts off exact recovery at the same prefix length.**
All labels whose masses are being recovered have strictly positive mass and every prefix
under consideration leaves enough probability for its next label. With $k$ iid draws,
coverage of $j+1$ consecutive initial labels strictly increases with the last mass, holding
the previous $j$ fixed, when $j<k$. For $j\ge k$ coverage is zero. Hence equality of all
least-absent tails is exactly equality of the first $k$ masses, even with additional labels.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent finite sampling, pp. 24–25. Vadhan uses independent finite trials. The
triangular inverse for the least missing label and its sharp sample-depth cutoff are proved here.
-/
theorem identify (k : ℕ) (p q : ℕ → ℝ) (pos : ∀ i, i < k → 0 < p i ∧ 0 < q i) :
    let rem := fun (v : ℕ → ℝ) j ↦ 1-∑ i : Fin j,v i.val
    let obs := fun (v : ℕ → ℝ) j ↦ cover k j (fun i ↦ v i.val) (rem v j) (v j)
    (∀ j,j < k → p j ≤ rem p j ∧ q j ≤ rem q j) →
    (∀ j,j < k → ∀ a : Fin j → ℝ,(∀ i,0 < a i) → ∀ r z u : ℝ,
      z < u → u ≤ r → cover k j a r z < cover k j a r u) ∧
      (∀ j,k ≤ j → obs p j=0) ∧ ((∀ j,obs p j=obs q j) ↔ ∀ i,i < k → p i=q i) := by
  classical
  intro rem obs valid
  have cutoff j (le : k ≤ j) (a : Fin j → ℝ) r z : cover k j a r z=0 := by
    apply sum_eq_zero; intro f _; dsimp only; split_ifs with all; swap; · rfl
    have empty : (univ.filter (fun t ↦ f t=none))=∅ := by
      by_contra h; obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr h
      have surj : Function.Surjective f := by rintro (_|i); exacts [⟨t,(mem_filter.mp ht).2⟩,all i]
      have bad := Fintype.card_le_of_surjective f surj
      simp only [Fintype.card_option,Fintype.card_fin] at bad; omega
    simp [empty]
  have inc j (small : j < k) (a : Fin j → ℝ) (pa : ∀ i,0 < a i) r z u (zu : z < u) (ur : u ≤ r) :
      cover k j a r z < cover k j a r u := by
    let blanks := fun (f : Fin k → Option (Fin j)) ↦ (univ.filter (fun t ↦ f t=none)).card
    let mass := fun (f : Fin k → Option (Fin j)) ↦ ∏ t,(f t).elim (1:ℝ) a
    have weight f : 0 < mass f := by apply prod_pos; intro t _; cases h : f t <;> simp [pa]
    have step f : (r-u)^(blanks f) ≤ (r-z)^(blanks f) :=
      pow_le_pow_left₀ (sub_nonneg.mpr ur) (by linarith) _
    apply sum_lt_sum
    · intro f _; dsimp only; split_ifs
      · exact mul_le_mul_of_nonneg_left (by linarith only [step f]) (weight f).le
      rfl
    · let f := fun t : Fin k ↦ if h : t.val < j then some (⟨t.val,h⟩ : Fin j) else none
      have seen (i : Fin j) : ∃ t,f t=some i := ⟨⟨i.val,lt_trans i.isLt small⟩,by simp [f,i.isLt]⟩
      have nonzero : blanks f ≠ 0 := by
        apply Nat.ne_of_gt; apply card_pos.mpr
        refine ⟨⟨j,small⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩; simp [f]
      have strict := pow_lt_pow_left₀ (show r-u < r-z by linarith) (sub_nonneg.mpr ur) nonzero
      refine ⟨f,mem_univ _,?_⟩; dsimp only; rw [ite_eq_left seen,ite_eq_left seen]
      exact mul_lt_mul_of_pos_left (by linarith only [strict]) (weight f)
  have earlierEq j (earlier : ∀ i,i < j → p i=q i) :
      (fun i : Fin j ↦ p i.val)=(fun i ↦ q i.val) ∧ rem p j=rem q j := by
    have h i := earlier (i : Fin j).val i.isLt
    exact ⟨funext h,by dsimp [rem]; simp_rw [h]⟩
  refine ⟨inc,fun j le ↦ cutoff j le _ _ _,⟨?_,?_⟩⟩
  · intro same i; induction i using Nat.strong_induction_on with
    | ind j ih =>
      intro jk; obtain ⟨pre,rest⟩ := earlierEq j (fun i ij ↦ ih i ij (ij.trans jk))
      have e := same j; dsimp [obs] at e; rw [pre,rest] at e
      have mono := inc j jk (fun i ↦ q i.val) (fun i ↦ (pos i.val (i.isLt.trans jk)).2) (rem q j)
      rcases lt_trichotomy (p j) (q j) with l|l|l
      · exact ((mono _ _ l (valid j jk).2).ne e).elim
      · exact l
      · exact ((mono _ _ l (rest ▸ (valid j jk).1)).ne e.symm).elim
  · intro same j; by_cases le : k ≤ j
    · exact (cutoff j le _ _ _).trans (cutoff j le _ _ _).symm
    · have lt := lt_of_not_ge le; obtain ⟨pre,rest⟩ := earlierEq j (fun i ij ↦ same i (ij.trans lt))
      dsimp [obs]; rw [pre,rest,same j lt]

end MathlibExt.Probability.LeastAbsentLabelSamplingDepth
