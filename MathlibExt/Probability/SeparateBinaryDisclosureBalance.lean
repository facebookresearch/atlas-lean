/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Exact fairness against separate binary disclosures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan compares joint
laws to a public reference marginal times uniform. This ticket problem imposes two separate
independence constraints, not independence from the pair of labels.
-/

@[expose] public section
namespace MathlibExt.Probability.SeparateBinaryDisclosureBalance
open Finset

/-- **Number of accepted tickets in one joint disclosure cell.** The $n_{ij}$ original
tickets in each binary-label pair are indexed locally. The output bit is any deterministic
function on these indices, so counting ones in a cell determines its contribution to each
of the two separate public marginals.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. The book studies
outputs paired with a public seed. Here the two public marginals are tested separately. -/
def ones (n : Bool → Bool → ℕ) (bit : (i j : Bool) → Fin (n i j) → Bool) (i j : Bool) :=
  #{t | bit i j t=true}

/-- **Separate fairness constraints.** Twice the number of one-output tickets must equal
the number of all tickets in each row and in each column of the disclosure table. Zero
rows and columns satisfy these equalities without conditioning on an impossible event.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178. Vadhan compares a
joint output with a uniform independent one. These four equalities apply that notion to two
individual binary labels. -/
def fair (n k : Bool → Bool → ℕ) :=
  (∀ i,2*(k i false+k i true)=n i false+n i true) ∧
  (∀ j,2*(k false j+k true j)=n false j+n true j)

/-- **Checkerboard classification of all feasible cell counts.** For uniform tickets
with two binary labels, a proposed table of one-output counts is realized by a deterministic
bit fair against each label iff it fits inside the four capacities and all signed imbalances
$2k_{ij}-n_{ij}$ alternate as $d,-d,-d,d$. Thus separate fairness permits a nonzero joint
cell bias. This equivalence includes empty cells and needs no positivity assumptions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178.
These definitions bound by $ε$ the statistical distance between the law of an output paired with
one public variable and a comparison law in which the output is uniform and independent; the
actual output need not be uniform. This theorem takes the zero-error comparison and applies it
separately to the two label marginals, which need not be uniform. The
checkerboard classification is derived here. -/
theorem classify (n k : Bool → Bool → ℕ) :
    (∃ b : (i j : Bool) → Fin (n i j) → Bool,ones n b=k ∧ fair n k) ↔
    (∀ i j,k i j ≤ n i j) ∧ ∃ d : ℤ,∀ i j,2*(k i j:ℤ)-n i j=if i=j then d else -d := by
  classical
  have realize (h : ∀ i j,k i j ≤ n i j) : ∃ b,ones n b=k := by
    let b := fun (i j : Bool) (t : Fin (n i j)) ↦ decide (t.val < k i j)
    refine ⟨b,?_⟩; funext i j; unfold ones
    apply (card_bij (t := range (k i j)) (fun t _ ↦ t.val) ?_ ?_ ?_).trans (card_range _)
    · intro t ht; apply mem_range.mpr; simpa [b] using (mem_filter.mp ht).2
    · intro x _ y _ e; exact Fin.ext e
    · intro z hz; have lt := mem_range.mp hz
      exact ⟨⟨z,lt.trans_le (h i j)⟩,mem_filter.mpr ⟨mem_univ _,by simpa [b] using lt⟩,rfl⟩
  constructor
  · rintro ⟨b,rfl,h⟩; refine ⟨fun i j ↦ ?_,2*(ones n b false false:ℤ)-n false false,?_⟩
    · simpa [ones] using card_le_univ (univ.filter (fun t ↦ b i j t=true))
    · intro i j; have r := h.1 false; have s := h.1 true; have t := h.2 false; have u := h.2 true
      cases i <;> cases j <;> simp <;> omega
  · rintro ⟨fit,d,eq⟩; obtain ⟨b,hb⟩ := realize fit; refine ⟨b,hb,?_,?_⟩
    · intro i; have l := eq i false; have r := eq i true; cases i <;> simp at l r <;> omega
    · intro j; have l := eq false j; have r := eq true j; cases j <;> simp at l r <;> omega

/-- **Existence exactly at even row and column totals.** Every separate public fiber
must have even size. Conversely those parity conditions suffice: round half counts down
on the diagonal and up off the diagonal. This is feasible even if all four cells have odd
size, in which case a deterministic bit cannot be fair given the pair of labels jointly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definitions 6.1–6.2, pp. 168–169; §6.2.1, Definition 6.16, p. 178.
These definitions bound by $ε$ the statistical distance between the law of an output paired with
one public variable and a comparison law in which the output is uniform and independent; the
actual output need not be uniform. This theorem takes the zero-error comparison and applies it
separately to the two label marginals, which need not be uniform. The
parity criterion and its construction are derived here. -/
theorem existsFair (n : Bool → Bool → ℕ) :
    (∃ b : (i j : Bool) → Fin (n i j) → Bool,fair n (ones n b)) ↔
      (∀ i,(n i false+n i true)%2=0) ∧ (∀ j,(n false j+n true j)%2=0) := by
  constructor
  · rintro ⟨b,h⟩; exact ⟨fun i ↦ by have z := h.1 i; omega,fun j ↦ by have z := h.2 j; omega⟩
  · rintro ⟨rows,cols⟩
    let k := fun i j ↦ if i=j then n i j/2 else (n i j+1)/2
    have fit : ∀ i j,k i j ≤ n i j := by intro i j; dsimp [k]; split_ifs <;> omega
    have d : ∀ i j,2*(k i j:ℤ)-n i j=
        if i=j then -((n false false%2:ℕ):ℤ) else -(-((n false false%2:ℕ):ℤ)) := by
      have a := rows false; have b := rows true; have c := cols false; have e := cols true
      intro i j; cases i <;> cases j <;> simp [k] <;> omega
    obtain ⟨bit,hb,good⟩ := (classify n k).mpr ⟨fit,_,d⟩; exact ⟨bit,hb.symm ▸ good⟩

end MathlibExt.Probability.SeparateBinaryDisclosureBalance
