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
# Reversed priority and common-sentinel measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses and union counting, pp. 29–30. Vadhan uses a canonical first witness to
count assignments. The shared-ranking mixture, reversed experiment and overlap inverse are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReversedPrioritySentinelOverlap
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Sentinel precedes its competitors.** In a priority ranking a sentinel already
known to belong to a witness set wins iff no other member is earlier. Negating integer ranks
turns this test into the corresponding last-place test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses and union counting, pp. 29–30. Vadhan assigns a point to its first
witness. The sentinel experiment uses priority rankings chosen afresh between trials. -/
def leads (r : I → ℤ) (s : I) (A : Finset I) := ∀ i ∈ A,r s ≤ r i

/-- **Reversing one priority order calibrates its sharing frequency.** Let two
finite witness pools include two distinct common sentinels. Use injective uniform priorities,
so first and last place have reciprocal-size marginal probability. With a common positive
frequency share the ranking; otherwise draw independently. The marginal and two joint rates
for a named sentinel, before and after reversing the second ranking, identify sharing and
the sizes of both padded sets, their union, and their intersection. At zero sharing the
joint rates depend only on the two sizes, not the overlap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first witnesses and union counting, pp. 29–30. Vadhan orders witnesses to count a union
once. The reversed-order obstruction and four-rate overlap calibration are proved here. -/
theorem calibrate (A B : Finset I) (s t : I) (ne : s ≠ t) (sa : s ∈ A) (sb : s ∈ B)
    (ta : t ∈ A) (tb : t ∈ B) (c : ℝ) (positive : 0 < c) :
    let a := (A.card:ℝ); let b := (B.card:ℝ); let u := ((A∪B).card:ℝ)
    let x := 1/a; let y := 1/b
    let aligned := c/u+(1-c)*x*y; let reversed := (1-c)*x*y
    (∀ r : I → ℤ,(leads r s A ∧ leads r s B ↔ leads r s (A∪B)) ∧
      (Function.Injective r → ¬(leads r s A ∧ leads (fun i ↦ -r i) s B))) ∧
      (let C := 1-reversed/(x*y); let U := C/(aligned-reversed)
       x⁻¹=a ∧ y⁻¹=b ∧ C=c ∧ U=u ∧ x⁻¹+y⁻¹-U=((A∩B).card:ℝ)) ∧
      (∀ z z' : ℝ,0/z+(1-0)*x*y=0/z'+(1-0)*x*y) := by
  classical
  intro a b u x y aligned reversed
  have ap : 0 < a := by dsimp [a]; exact_mod_cast card_pos.mpr ⟨s,sa⟩
  have bp : 0 < b := by dsimp [b]; exact_mod_cast card_pos.mpr ⟨s,sb⟩
  have up : 0 < u := by dsimp [u]; exact_mod_cast card_pos.mpr ⟨s,mem_union_left B sa⟩
  constructor
  · intro r; constructor
    · constructor
      · rintro ⟨l,h⟩ i hi; exact (mem_union.mp hi).elim (l i) (h i)
      · intro h; exact ⟨fun i hi ↦ h i (mem_union_left B hi),fun i hi ↦ h i (mem_union_right A hi)⟩
    · rintro inj ⟨first,last⟩
      exact ne (inj ((first t ta).antisymm (neg_le_neg_iff.mp (last t tb))))
  constructor
  · intro C U; have hx : x⁻¹=a := by simp [x]
    have hy : y⁻¹=b := by simp [y]
    have xy : x*y≠0 := mul_ne_zero (one_div_ne_zero ap.ne') (one_div_ne_zero bp.ne')
    have share : C=c := by dsimp only [C,reversed]; rw [mul_assoc,mul_div_cancel_right₀ _ xy]; ring
    have union : U=u := by
      dsimp only [U]; rw [share]; dsimp only [aligned,reversed]; rw [add_sub_cancel_right]
      field_simp [positive.ne',up.ne']
    have card : u+((A∩B).card:ℝ)=a+b := by
      dsimp [a,b,u]; exact_mod_cast card_union_add_card_inter A B
    exact ⟨hx,hy,share,union,by rw [hx,hy,union]; linarith only [card]⟩
  · simp

end MathlibExt.Probability.ReversedPrioritySentinelOverlap
