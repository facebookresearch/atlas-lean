/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Size-layer ambiguity of priority scan comparisons

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF witnesses, pp. 29–30. Vadhan designates a first witnessing clause in his
union-counting argument. The all-order comparison problem for expected unit scan costs is proved
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PriorityScanLayerAmbiguity
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Mean unit probe bill with the priority list written in reverse scan order.**
Each probe is charged the mass of inputs not hit by any already-tested witness. On
prepending a final probe its predecessors are thus precisely the tail set. The empty
scan is free. The input profile may be any real-valued set function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF witnesses, pp. 29–30. Vadhan uses the first satisfied clause to select an owner. This
scan bill for comparing arbitrary witness priorities is defined here. -/
def bill (w : Finset I → ℝ) : List I → ℝ
  | [] => 0
  | _::L => w L.toFinset+bill w L

private theorem layers (z : Finset I → ℝ)
    (exchange : ∀ S i j, i ∉ S → j ∉ S → z (insert i S) = z (insert j S))
    (A B : Finset I) (eq : A.card = B.card) : z A = z B := by
  classical
  suffices step : ∀ k (S : Finset I),(S\B).card=k → S.card=B.card → z S=z B by
    exact step _ A rfl eq
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S sz same; by_cases e : S=B; · rw [e]
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr (fun h ↦ e ((subset_iff_eq_of_card_le same.ge).mp h))
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr (fun h ↦ e ((subset_iff_eq_of_card_le same.le).mp h).symm)
    obtain ⟨is,ib⟩ := mem_sdiff.mp hi; obtain ⟨jb,js⟩ := mem_sdiff.mp hj
    let T := insert j (S.erase i); have je : j∉S.erase i := fun h ↦ js (mem_erase.mp h).2
    have swap := exchange (S.erase i) i j (by simp) je; rw [insert_erase is] at swap
    have dec : T\B=(S\B).erase i := by ext x; simp [T,mem_sdiff,mem_erase]; grind
    have sc : T.card=S.card := by
      dsimp [T]; rw [card_insert_of_notMem je,card_erase_of_mem is]
      have := card_pos.mpr ⟨i,is⟩; omega
    have lt : (T\B).card<k := by rw [dec,← sz]; exact card_lt_card (erase_ssubset hi)
    exact swap.trans (ih _ lt T rfl (sc.trans same))

/-- **Size-layer offsets are the entire ambiguity in first-hit order contrasts.**
For any two real miss profiles and each duplicate-free subbank, compare the differences
of expected probe bills between all orders of that subbank. All such contrasts agree
if and only if the difference of the miss profiles takes the same value at any two sets
of equal size. Absolute costs need not agree. No independence, positivity or even a
finite ambient universe is needed for the identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, DNF witnesses, pp. 29–30. Vadhan chooses a first witness in an ordered family.
Identifying the invisible layers of the scan profile from order contrasts is proved here. -/
theorem fibers (u v : Finset I → ℝ) :
    (∀ (L M : List I),L.Nodup → L.Perm M → bill u L-bill u M=bill v L-bill v M) ↔
      ∀ A B : Finset I,A.card=B.card → u A-v A=u B-v B := by
  classical
  let z := fun T ↦ u T-v T
  have diff (L : List I) : bill z L=bill u L-bill v L := by
    induction L with | nil => simp [bill] | cons i L ih => simp only [bill,ih,z]; ring
  constructor
  · intro equal; apply layers z; intro S i j hi hj; by_cases same : i=j; · rw [same]
    let L := S.toList; have nd : (i::j::L).Nodup := by
      simp [L,List.nodup_cons,hi,hj,same,S.nodup_toList]
    have h := equal (i::j::L) (j::i::L) nd (List.Perm.swap ..)
    simp only [bill,List.toFinset_cons,L,toList_toFinset] at h; dsimp [z]; linarith only [h]
  · intro layer L M nd perm; have eq (A B : List I) (na : A.Nodup) (nb : B.Nodup)
        (len : A.length=B.length) : bill z A=bill z B := by
      induction A generalizing B with
      | nil => have : B=[] := List.length_eq_zero_iff.mp len.symm; subst B; rfl
      | cons a A ih =>
        cases B with
        | nil => simp at len
        | cons b B =>
          have tl : A.length=B.length := by simpa using len
          have sizes : A.toFinset.card=B.toFinset.card := by
            rw [List.toFinset_card_of_nodup (show A.Nodup from na.tail),
              List.toFinset_card_of_nodup (show B.Nodup from nb.tail)]; exact tl
          change z A.toFinset+bill z A=z B.toFinset+bill z B
          rw [show z A.toFinset=z B.toFinset from layer _ _ sizes,ih B na.tail nb.tail tl]
    have e := eq L M nd (perm.nodup_iff.mp nd) perm.length_eq
    rw [diff,diff] at e; linarith only [e]

end MathlibExt.Combinatorics.PriorityScanLayerAmbiguity
