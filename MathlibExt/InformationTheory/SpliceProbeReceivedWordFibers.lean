/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Received-word recovery with ordered splice probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinatewise agreement and relative Hamming distance, pp. 132–134. Vadhan compares
received words with candidate words by coordinate. The integer distance profile, inverse and
feasibility criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SpliceProbeReceivedWordFibers
open Finset

/-- **Integer distance from a binary word to an ordered prefix-splice probe.**
At cut $k$ the probe uses the first reference strictly before $k$ and the second thereafter.
Only the first $n$ sites are read. This counts differing coordinates without normalizing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinatewise agreement and relative Hamming distance, pp. 132–134. Vadhan defines
relative Hamming distance by coordinate disagreement. The ordered probe family here uses an
integer count. -/
def distance (n k : ℕ) (a b r : ℕ → Bool) : ℤ :=
  ∑ i ∈ range n,if r i=(if i<k then a i else b i) then 0 else 1

/-- **A distance profile leaves one fixed-size choice on common sites.**
For known binary reference words, query every cut from zero through the common length.
A difference of minus one at a disagreement site means the received letter equals the
first reference there; plus one means the second. Common sites must have zero difference.
After deducting the forced errors at cut zero, the remaining initial distance must be an
integer between zero and the number of common sites. This is sufficient, and every subset
of common sites of that size is allowed independently of the forced letters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, coordinatewise agreement and relative Hamming distance, pp. 132–134. Vadhan compares
received and candidate words. This profile feasibility criterion and complete description of all
preimages are proved here. -/
theorem fibers (n : ℕ) (a b : ℕ → Bool) (D : ℕ → ℤ) :
    let step := fun i ↦ D (i+1)-D i
    let C := (range n).filter (fun i ↦ a i=b i)
    let F := (range n).filter (fun i ↦ a i≠b i ∧ step i= -1)
    let err := D 0-F.card
    let ok := ∀ i,i<n → (if a i=b i then step i=0 else step i= -1 ∨ step i=1)
    ((∃ r,∀ k,k ≤ n → distance n k a b r=D k) ↔ ok ∧ 0 ≤ err ∧ err ≤ C.card) ∧
      (∀ E : Finset ℕ,E⊆C → (E.card:ℤ)=err → ok →
        let r := fun i ↦ if i∈E then !(b i) else if i∈F then a i else b i
        ∀ k,k ≤ n → distance n k a b r=D k) ∧
      ∀ r,(∀ k,k ≤ n → distance n k a b r=D k) →
        (∀ i,i<n → a i≠b i → (r i=a i ↔ step i= -1)) ∧
        (((C.filter (fun i ↦ r i≠b i)).card:ℤ)=err) := by
  classical
  intro step C F err ok
  have inc r i (lt : i<n) : distance n (i+1) a b r-distance n i a b r=
      (if r i=a i then 0 else 1)-(if r i=b i then 0 else 1) := by
    dsimp only [distance]; rw [← sum_sub_distrib,sum_eq_single i]
    · simp
    · intro j _ ne; have h : (j < i+1) ↔ j < i := by omega
      simp only [h,sub_self]
    · exact fun h ↦ (h (mem_range.mpr lt)).elim
  have initial r : distance n 0 a b r=((range n).filter (fun i ↦ r i≠b i)).card := by
    change (∑ i ∈ range n, (if r i=(if i<0 then a i else b i) then (0:ℤ) else 1))=_
    rw [← sum_boole]; apply sum_congr rfl; intro i _; by_cases h : r i=b i <;> simp [h]
  have analyze r (fit : ∀ k,k ≤ n → distance n k a b r=D k) :
      ok ∧ (∀ i,i<n → a i≠b i → (r i=a i ↔ step i= -1)) ∧
      ((C.filter (fun i ↦ r i≠b i)).card:ℤ)=err := by
    have delta i (h : i<n) := inc r i h
    have form i (h : i<n) : step i=(if r i=a i then 0 else 1)-(if r i=b i then 0 else 1) := by
      dsimp [step]; rw [← fit _ (by omega),← fit _ (by omega),delta i h]
    have local' i (h : i<n) := form i h
    have valid : ok := by
      intro i h; have f := local' i h
      cases ea : a i <;> cases eb : b i <;> cases er : r i <;> simp_all
    have neg i (h : i<n) (diff : a i≠b i) : r i=a i ↔ step i= -1 := by
      have f := local' i h
      cases ea : a i <;> cases eb : b i <;> cases er : r i <;> simp_all
    have sets : (range n).filter (fun i ↦ r i≠b i)=(C.filter (fun i ↦ r i≠b i))∪F := by
      ext i; by_cases h : i<n; swap; · simp [C,F,h]
      by_cases d : a i=b i
      · simp [C,F,h,d]
      · have z := neg i h d; cases ea : a i <;> cases eb : b i <;> cases er : r i <;> simp_all [C,F]
    have dis : Disjoint (C.filter (fun i ↦ r i≠b i)) F := by
      apply disjoint_left.mpr; intro i hi hf
      exact (mem_filter.mp hf).2.1 (mem_filter.mp (mem_filter.mp hi).1).2
    have z := initial r; rw [fit 0 (by omega),sets,card_union_of_disjoint dis,Nat.cast_add] at z
    exact ⟨valid,neg,by dsimp [err]; linarith only [z]⟩
  have build (E : Finset ℕ) (sub : E⊆C) (num : (E.card:ℤ)=err) (valid : ok) :
      let r := fun i ↦ if i∈E then !(b i) else if i∈F then a i else b i
      ∀ k,k ≤ n → distance n k a b r=D k := by
    intro r
    have split i (hi : i∈E) := (mem_filter.mp (sub hi)).2
    have dis : Disjoint E F := disjoint_left.mpr (fun i he hf ↦ (mem_filter.mp hf).2.1 (split i he))
    have init : distance n 0 a b r=D 0 := by
      rw [initial]; have s : (range n).filter (fun i ↦ r i≠b i)=E∪F := by
        ext i; by_cases he : i∈E
        · have h := (mem_filter.mp (sub he)).1; simp [r,he,h]
        · by_cases hf : i∈F
          · obtain ⟨h,d,_⟩ := mem_filter.mp hf; simp [r,he,hf,h,d]
          · simp [r,he,hf]
      rw [s,card_union_of_disjoint dis,Nat.cast_add]; dsimp [err] at num; omega
    intro k hk; induction k with
    | zero => exact init
    | succ i ih =>
      have hi : i<n := by omega
      have eq := inc r i hi; rw [ih (by omega)] at eq; have v := valid i hi
      have local' : step i=(if r i=a i then 0 else 1)-(if r i=b i then 0 else 1) := by
        by_cases same : a i=b i
        · simpa [same] using v
        · have outside : i∉E := fun he ↦ same (split i he); simp only [ite_eq_right same] at v
          rcases v with hn|hp
          · simp [r,F,hi,same,outside,hn]
          · simp [r,F,hi,same,Ne.symm same,outside,hp]
      dsimp [step] at local'; omega
  refine ⟨⟨?_,?_⟩,build,fun r f ↦ (analyze r f).2⟩
  · rintro ⟨r,f⟩; obtain ⟨valid,_,eq⟩ := analyze r f
    rw [← eq]; exact ⟨valid,by positivity,by exact_mod_cast card_filter_le C _⟩
  · rintro ⟨v,lo,hi⟩; have size : err.toNat ≤ C.card := by omega
    obtain ⟨E,sub,num⟩ := exists_subset_card_eq size; exact ⟨_,build E sub (by omega) v⟩

end MathlibExt.InformationTheory.SpliceProbeReceivedWordFibers
