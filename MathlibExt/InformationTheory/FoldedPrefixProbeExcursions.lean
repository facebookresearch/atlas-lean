/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic

/-!
# Folded agreement profiles along prefix flips

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and relative Hamming agreement, pp. 132–134. Vadhan measures the fraction
of coordinates where words disagree. The prefix-flip sequence, loss of orientation and
characterization by signed lifts are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FoldedPrefixProbeExcursions
open Finset

/-- **Signed height of a prefix-complement agreement probe.** A binary word has
relative signs $x_i$ of magnitude one. Each prefix flip decreases the height by its sign.
The initial height $a$ is half the total sign sum for a genuine even-length probe family;
then this height is half the signed agreement, which changes sign under complementation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and relative Hamming agreement, pp. 132–134. Vadhan measures agreement by
coordinate. This signed-height representation of prefix probes is defined here. -/
def height (a : ℤ) (x : ℕ → ℤ) (k : ℕ) := a-∑ i ∈ range k,x i

/-- **The folded probe profile is feasible exactly for a closed unit walk visiting zero.**
Index cuts from zero through $n$ and report nonnegative integer heights. A sign word with
twice its initial height equal to its total sign sum exists iff the reported endpoints agree,
consecutive reports differ by one in absolute value and some report is zero. Every signed
lift taking unit steps and ending opposite its start gives its word by consecutive differences.
Where consecutive folded heights are positive a signed lift cannot change sign in one step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and relative Hamming agreement, pp. 132–134. Vadhan compares finite words by
Hamming agreement. The orientation-free prefix profile criterion and lift reconstruction are
proved here. -/
theorem realize (n : ℕ) (H : ℕ → ℤ) (nn : ∀ i, i ≤ n → 0 ≤ H i) :
    let feasible := H n=H 0 ∧ (∀ i,i<n → |H (i+1)-H i|=1) ∧ ∃ j,j ≤ n ∧ H j=0
    ((∃ (a : ℤ) (x : ℕ → ℤ),(∀ i,i<n → |x i|=1) ∧ (∑ i ∈ range n,x i)=2*a ∧
      ∀ i,i ≤ n → |height a x i|=H i) ↔ feasible) ∧
      (∀ v : ℕ → ℤ,v n= -v 0 → (∀ i,i<n → |v (i+1)-v i|=1) →
        let x := fun i ↦ v i-v (i+1)
        (∑ i ∈ range n,x i)=2*v 0 ∧ (∀ i,i ≤ n → height (v 0) x i=v i) ∧
          ∀ i,i<n → v i≠0 → v (i+1)≠0 → (0 < v i ↔ 0 < v (i+1))) := by
  intro feasible
  have lift (v : ℕ → ℤ) (endpt : v n= -v 0) : let x := fun i ↦ v i-v (i+1)
      (∑ i ∈ range n,x i)=2*v 0 ∧ ∀ i,height (v 0) x i=v i := by
    intro x; constructor
    · change (∑ i ∈ range n,(v i-v (i+1)))=_; rw [sum_range_sub',endpt]; ring
    · intro i; dsimp [height,x]; rw [sum_range_sub']; ring
  have unit (a b : ℤ) (h : |a-b|=1) : a=b+1 ∨ b=a+1 := by
    rw [abs_eq_max_neg,max_def] at h; split_ifs at h <;> omega
  have fold (a b : ℤ) (h : |a-b|=1) : |(abs a)-(abs b)|=1 := by
    have v := unit a b h; simp only [abs_eq_max_neg,max_def]; split_ifs <;> omega
  constructor
  · constructor
    · rintro ⟨a,x,sign,sz,profile⟩; let v := height a x
      have first : v 0=a := by simp [v,height]
      have last : v n= -a := by dsimp [v,height]; rw [sz]; ring
      have step i (lt : i<n) : |v (i+1)-v i|=1 := by
        dsimp [v,height]; rw [sum_range_succ]
        rw [show a-(_+x i)-(a-_)= -x i by ring,abs_neg,sign i lt]
      refine ⟨?_,?_,?_⟩
      · rw [← profile n le_rfl,← profile 0 (by omega)]
        change |v n|=|v 0|; rw [last,first,abs_neg]
      · intro i lt; rw [← profile i lt.le,← profile (i+1) (by omega)]
        exact fold _ _ (step i lt)
      · by_contra! no
        have non i (lt : i ≤ n) : v i≠0 := by
          intro e; apply no i lt; rw [← profile i lt]; change |v i|=0; simp [e]
        have side i (le : i ≤ n) : (0 < v i ↔ 0 < v 0) := by
          induction i with
          | zero => rfl
          | succ i ih =>
            have st := unit _ _ (step i (by omega)); have nz := non i (by omega)
            have nz' := non (i+1) le
            exact (show 0 < v (i+1) ↔ 0 < v i by omega).trans (ih (by omega))
        have h := side n le_rfl; have nz := non 0 (by omega)
        rw [last,first] at h; rw [first] at nz; omega
    · rintro ⟨endpt,step,⟨j,jn,zero⟩⟩; let v := fun i ↦ if i ≤ j then H i else -H i
      have fin : v n= -v 0 := by
        dsimp [v]; by_cases h : n ≤ j
        · have jn' : j=n := by omega
          rw [jn',endpt] at zero; simp [h,endpt,zero]
        · simp [h,endpt]
      have unit i (lt : i<n) : |v (i+1)-v i|=1 := by
        have h := step i lt; by_cases ij : i<j
        · simp [v,show i+1 ≤ j by omega,ij.le,h]
        · by_cases same : i=j
          · subst i; simp [v,zero] at h ⊢; omega
          · have a : ¬i+1 ≤ j := by omega
            have b : ¬i ≤ j := by omega
            simp only [v,ite_eq_right a,ite_eq_right b]; rw [neg_sub_neg,abs_sub_comm]; exact h
      obtain ⟨tot,all⟩ := lift v fin
      refine ⟨v 0,fun i ↦ v i-v (i+1),?_,tot,?_⟩
      · intro i lt; simpa [abs_sub_comm] using unit i lt
      · intro i le; rw [all i]; dsimp [v]; split_ifs <;> simp [abs_of_nonneg (nn i le)]
  · intro v fin st x; obtain ⟨a,b⟩ := lift v fin
    refine ⟨a,fun i _ ↦ b i,?_⟩; intro i lt nz nz'; have u := unit _ _ (st i lt); omega

end MathlibExt.InformationTheory.FoldedPrefixProbeExcursions
