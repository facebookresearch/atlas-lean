/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Recovery of a word from two window widths

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and comparisons at coordinates, pp. 132–134. Vadhan defines indexed codewords
and relative Hamming distance. The window observation and its exact invisible core are proved
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.AdjacentWidthWindowCore
open Finset

/-- **Total in a consecutive window.** The position immediately before the first
letter is numbered zero; the start index $i$ denotes the letter at position $i$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and comparisons at coordinates, pp. 132–134. Vadhan indexes finite words by
their coordinates. This integer window readout is defined here. -/
def win (x : ℕ → ℤ) (i k : ℕ) := ∑ j ∈ range k,x (i+j)

private theorem right (x : ℕ → ℤ) i k : win x i (k+1)=win x i k+x (i+k) := sum_range_succ ..
private theorem left (x : ℕ → ℤ) i k : win x i (k+1)=x i+win x (i+1) k := by
  dsimp [win]; rw [sum_range_succ',Nat.add_zero,add_comm]; congr 1
  apply sum_congr rfl; intro j _; congr 1; omega

/-- **Adjacent widths reveal the outer letters and one central total.** Take
all valid windows of lengths $k$ and $k+1$ in a word of length $n$, with $k$ positive
and no greater than $n$. For two words to agree on every reading, it is necessary and
sufficient to agree on the first width-$k$ total and on the letters before $n-k$ and
from $k$ onwards. Thus only the intersection of the first and last windows can be
ambiguous. It is completely identified if it has at most one site; two sites there
permit exchanging a zero and a one without altering any reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and comparisons at coordinates, pp. 132–134. Vadhan compares words by indexed
symbols. The two-width observation and its exact recovery threshold are proved here. -/
theorem core (k n : ℕ) (pos : 0 < k) (fit : k ≤ n) :
    let same := fun x y : ℕ → ℤ ↦ ∀ i w,i+w ≤ n → (w=k ∨ w=k+1) → win x i w=win y i w
    (∀ x y,same x y ↔ win x 0 k=win y 0 k ∧
      ∀ j,j < n → (j < n-k ∨ k ≤ j) → x j=y j) ∧
      ((∀ x y,same x y → ∀ j,j < n → x j=y j) ↔ 2*k ≤ n+1) := by
  intro same
  have iff' (x y : ℕ → ℤ) : same x y ↔ win x 0 k=win y 0 k ∧
      ∀ j,j < n → (j < n-k ∨ k ≤ j) → x j=y j := by
    constructor
    · intro h; refine ⟨h 0 k (by omega) (Or.inl rfl),?_⟩
      intro j cap which; rcases which with a|b
      · have e := h j (k+1) (by omega) (Or.inr rfl); rw [left,left] at e
        have f := h (j+1) k (by omega) (Or.inl rfl); omega
      · let i := j-k; have idx : i+k=j := Nat.sub_add_cancel b
        have e := h i (k+1) (by omega) (Or.inr rfl); rw [right,right,idx] at e
        have f := h i k (by omega) (Or.inl rfl); omega
    · rintro ⟨zero,outer⟩
      have short i (cap : i+k ≤ n) : win x i k=win y i k := by
        induction i with
        | zero => exact zero
        | succ i ih =>
          have e := ih (by omega); have l := outer i (by omega) (Or.inl (by omega))
          have r := outer (i+k) (by omega) (Or.inr (by omega))
          have a := (right x i k).symm.trans (left x i k)
          have b := (right y i k).symm.trans (left y i k); omega
      intro i w cap wid; rcases wid with rfl|rfl
      · exact short i cap
      · rw [right,right,short i (by omega),outer (i+k) (by omega) (Or.inr (by omega))]
  refine ⟨iff',⟨?_,?_⟩⟩
  · intro id; by_contra bad; let a := n-k; let b := a+1
    have A : a < k := by dsimp [a]; omega
    have B : b < k := by dsimp [b,a]; omega
    let f := fun (r j : ℕ) ↦ if j=r then (1:ℤ) else 0
    have obs : same (f a) (f b) := (iff' _ _).mpr ⟨by simp [win,f,A,B],by
      intro j _ w; have ja : j ≠ a := by dsimp [a] at *; omega
      have jb : j ≠ b := by dsimp [b,a] at *; omega
      simp [f,ja,jb]⟩
    have h := id _ _ obs a (by omega); simp [f,b] at h
  · intro lim x y h j cap; obtain ⟨e,o⟩ := (iff' x y).mp h
    by_cases easy : j < n-k ∨ k ≤ j; · exact o j cap easy
    have mem : j∈range k := mem_range.mpr (by omega)
    have rest : ∀ i∈(range k).erase j,x i=y i := by
      intro i hi; have v := mem_erase.mp hi; have z := mem_range.mp v.2; apply o i (by omega); omega
    simp only [win,zero_add] at e
    rw [← sum_erase_add _ x mem,← sum_erase_add _ y mem] at e
    have sums : (∑ i ∈ (range k).erase j,x i)=∑ i ∈ (range k).erase j,y i := sum_congr rfl rest
    rw [sums] at e; exact add_left_cancel e

end MathlibExt.InformationTheory.AdjacentWidthWindowCore
