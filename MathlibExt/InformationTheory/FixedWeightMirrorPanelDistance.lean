/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Fixed-weight decoding of mirrored bit pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary words and substitution distance, pp. 132–134. Vadhan defines Hamming disagreement.
The coupled cardinality constraint on the mirrored repair and its exact optimum are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FixedWeightMirrorPanelDistance
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Substitutions needed for a mirrored panel.** The two halves, aligned by
reflection, have one-bit sets $x,y$. Use the same one-bit locations $T$ in each repaired
half, and count every differing site in the original two halves.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary words and substitution distance, pp. 132–134. Vadhan defines binary words and
substitution distance. The two halves in this model must agree after reflection. -/
def edits (x y T : Finset I) := (x \ T).card+(T \ x).card+(y \ T).card+(T \ y).card

/-- **Nearest mirrors at a prescribed weight.** Exactly $k$ repaired pairs must be
one, where $k$ does not exceed the number of pairs. A mixed input pair always costs one
edit. Every missed double one or selected double zero costs two more. The minimum
therefore includes the shortfall of $k$ below the double-one count and its excess over
the count of pairs with at least one input mark. A nearest choice exhausts both of
these lower bounds; thus the criterion includes all ties among pairs of the same kind.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, binary words and substitution distance, pp. 132–134. Vadhan measures coordinate
disagreement in codes. The fixed-weight coupling and its sharp distance formula for mirrored
repairs are proved here. -/
theorem decode (x y : Finset I) (k : ℕ) (cap : k ≤ Fintype.card I) :
    let D := x ∩ y; let U := x ∪ y
    let M := U.card-D.card; let price := M+2*(D.card-k)+2*(k-U.card)
    (∀ T : Finset I,T.card=k → price≤edits x y T) ∧
      (∃ T : Finset I,T.card=k ∧ edits x y T=price) ∧
      ∀ T : Finset I,T.card=k → (edits x y T=price ↔
        (D \ T).card=D.card-k ∧ (T \ U).card=k-U.card) := by
  classical
  intro D U M price
  have sub : D ⊆ U := fun _ hi ↦ mem_union_left _ (mem_inter.mp hi).1
  have decomp (T : Finset I) : edits x y T=M+2*(D \ T).card+2*(T \ U).card := by
    have Dle := card_le_card sub; have mu := Nat.sub_add_cancel Dle
    have atoms (a : Finset I) : a.card=∑ i : I,if i ∈ a then 1 else 0 := by simp
    dsimp only [edits,M]
    have eq : (x \ T).card+(T \ x).card+(y \ T).card+(T \ y).card+D.card=
        U.card+2*(D \ T).card+2*(T \ U).card := by
      simp_rw [atoms,mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _
      by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> by_cases ht : i ∈ T <;> simp [D,U,hx,hy,ht]
    omega
  have bounds T (z : T.card=k) : D.card-k≤(D \ T).card ∧ k-U.card≤(T \ U).card := by
    rw [← z]; exact ⟨le_card_sdiff T D,le_card_sdiff U T⟩
  have sharp T (z : T.card=k) : edits x y T=price ↔
      (D \ T).card=D.card-k ∧ (T \ U).card=k-U.card := by
    have ⟨a,b⟩ := bounds T z; dsimp only [price]; rw [decomp]; omega
  refine ⟨fun T h ↦ ?_,?_,sharp⟩
  · have ⟨a,b⟩ := bounds T h; dsimp [price]; rw [decomp]; omega
  · by_cases below : k≤D.card
    · obtain ⟨T,td,tk⟩ := exists_subset_card_eq below; refine ⟨T,tk,(sharp T tk).mpr ?_⟩
      simp [card_sdiff_of_subset td,tk,sdiff_eq_empty_iff_subset.mpr (td.trans sub),
        Nat.sub_eq_zero_of_le (below.trans (card_le_card sub))]
    by_cases inside : k≤U.card
    · obtain ⟨T,dt,tu,tk⟩ := exists_subsuperset_card_eq sub (by omega : D.card≤k) inside
      refine ⟨T,tk,(sharp T tk).mpr ?_⟩
      simp [sdiff_eq_empty_iff_subset.mpr dt,sdiff_eq_empty_iff_subset.mpr tu,
        Nat.sub_eq_zero_of_le (by omega : D.card≤k),Nat.sub_eq_zero_of_le inside]
    · obtain ⟨T,ut,_,tk⟩ := exists_subsuperset_card_eq (subset_univ U)
        (by omega : U.card≤k) (by simpa using cap)
      refine ⟨T,tk,(sharp T tk).mpr ?_⟩
      simp [sdiff_eq_empty_iff_subset.mpr (sub.trans ut),card_sdiff_of_subset ut,tk,
        Nat.sub_eq_zero_of_le (by omega : D.card≤k)]

end MathlibExt.InformationTheory.FixedWeightMirrorPanelDistance
