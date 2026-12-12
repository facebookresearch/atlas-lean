/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Recovery from erased and corrupted edge parities

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, pp. 31–32; §5.1, substitution errors and decoding ambiguity, pp. 132–134.
Vadhan defines cuts and relates ordinary substitution ambiguity to distance. The parity-report
criterion with fixed erased labels is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.EdgeParityReadoutRadius
open Finset
variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- **Labelled edge-parity report.** The bit on an edge says whether its endpoint
labels differ. Loops always return false and parallel edges contribute different reports.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, pp. 31–32; §5.1, substitution errors and decoding ambiguity, pp.
132–134. Vadhan defines cuts by differences of endpoint sides. These comparisons are the observed
symbols here. -/
def parity (u v : E → V) (x : V → Bool) (e : E) := decide (x (u e) ≠ x (v e))

/-- **Exact surviving-cut test for robust bit recovery.** Only reports in $K$
survive erasure. At most $b$ further reports may be changed arbitrarily. Vertex labels
are uniquely determined modulo global complement for every received table exactly when
each nonempty proper vertex set has more than $2b$ surviving edges to its complement.
More generally two candidates with distinct substitution budgets have a common received
table precisely when the surviving cut on the positions where they disagree has size at
most the sum of those budgets. No connectedness, simplicity or minimum-degree assumption
is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37, pp. 31–32; §5.1, substitution errors and decoding ambiguity, pp.
132–134. Vadhan defines graph cuts and Hamming-ball ambiguity. The robust cut threshold for
partially observed graph parities is proved here. -/
theorem recover (u v : E → V) (K : Finset E) (b : ℕ) :
    let cut := fun (S : Finset V) ↦ K.filter (fun e ↦ ¬(u e ∈ S ↔ v e ∈ S))
    let fits := fun (x : V → Bool) (r : E → Bool) t ↦ (K.filter (fun e ↦ parity u v x e≠r e)).card≤t
    let D := fun (x y : V → Bool) ↦ univ.filter (fun i ↦ x i≠y i)
    (∀ x y t s,(∃ r,fits x r t ∧ fits y r s) ↔ (cut (D x y)).card≤t+s) ∧
      ((∀ x y r,fits x r b → fits y r b → x=y ∨ ∀ i,x i≠y i) ↔
        ∀ S : Finset V,S.Nonempty → S≠univ → 2*b<(cut S).card) := by
  classical
  intro cut fits D
  have edge (x y : V → Bool) e : ¬(u e ∈ D x y ↔ v e ∈ D x y) ↔ parity u v x e≠parity u v y e := by
    dsimp [D,parity]; simp only [mem_filter,mem_univ,true_and]
    cases x (u e) <;> cases y (u e) <;> cases x (v e) <;> cases y (v e) <;> decide
  have cutD x y : cut (D x y)=K.filter (fun e ↦ parity u v x e≠parity u v y e) := by
    ext e; simp only [cut,mem_filter,edge]
  have share x y t s : (∃ r,fits x r t ∧ fits y r s) ↔ (cut (D x y)).card≤t+s := by
    let A := cut (D x y); rw [show cut (D x y)=A by rfl]
    have mem e : e ∈ A ↔ e ∈ K ∧ parity u v x e≠parity u v y e := by dsimp [A]; rw [cutD,mem_filter]
    constructor
    · rintro ⟨r,l,h⟩; let X := K.filter (fun e ↦ parity u v x e≠r e)
      let Y := K.filter (fun e ↦ parity u v y e≠r e)
      have sub : A ⊆ X ∪ Y := by
        intro e he; obtain ⟨k,ne⟩ := (mem e).mp he; by_cases z : parity u v x e=r e
        · exact mem_union_right _ (mem_filter.mpr ⟨k,fun bad ↦ ne (z.trans bad.symm)⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨k,z⟩)
      have bound := (card_le_card sub).trans (card_union_le ..)
      change X.card≤t at l; change Y.card≤s at h; omega
    · intro small; obtain ⟨W,sub,sz⟩ := exists_subset_card_eq (s := A) (min_le_left A.card t)
      let r := fun e ↦ if e ∈ W then parity u v y e else parity u v x e
      have left : K.filter (fun e ↦ parity u v x e≠r e) ⊆ W := by
        intro e he; by_contra z; exact (mem_filter.mp he).2 (by simp [r,z])
      have right : K.filter (fun e ↦ parity u v y e≠r e) ⊆ A \ W := by
        intro e he; obtain ⟨k,ne⟩ := mem_filter.mp he
        have z : e ∉ W := fun w ↦ ne (by simp [r,w])
        exact mem_sdiff.mpr ⟨(mem e).mpr ⟨k,fun bad ↦ ne (by simp [r,z,bad])⟩,z⟩
      refine ⟨r,(card_le_card left).trans (sz.trans_le (min_le_right ..)),
        (card_le_card right).trans ?_⟩
      rw [card_sdiff_of_subset sub,sz]; omega
  refine ⟨share,⟨?_,?_⟩⟩
  · intro dec S ne proper; by_contra! small
    let x : V → Bool := fun _ ↦ false; let y : V → Bool := fun i ↦ decide (i ∈ S)
    have exactD : D x y=S := by ext i; simp [D,x,y]
    have small' : (cut (D x y)).card≤b+b := by rw [exactD]; omega
    obtain ⟨r,l,h⟩ := (share x y b b).mpr small'
    rcases dec x y r l h with eq|all
    · obtain ⟨i,hi⟩ := ne; have z := congrFun eq i; simp [x,y,hi] at z
    · apply proper; ext i; have z := all i; simpa [x,y] using z
  · intro test x y r l h; have lo := (share x y b b).mp ⟨r,l,h⟩
    by_cases z : (D x y).Nonempty
    · by_cases full : D x y=univ
      · right; intro i; have m : i ∈ D x y := full ▸ mem_univ i; exact (mem_filter.mp m).2
      · have hi := test _ z full; omega
    · left; funext i; by_contra neq; exact z ⟨i,mem_filter.mpr ⟨mem_univ _,neq⟩⟩

end MathlibExt.InformationTheory.EdgeParityReadoutRadius
