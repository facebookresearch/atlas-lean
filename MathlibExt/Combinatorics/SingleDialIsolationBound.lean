/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Isolation with a single perturbation parameter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7 and matching-polynomial expansion, p. 16; §3.2, Proposition 3.5, p. 53. Vadhan
encodes matchings as polynomial terms and discusses fixing a random choice. The one-parameter
affine isolation bound and sharp example are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SingleDialIsolationBound
open Finset
variable {I : Type*}

/-- **Minimum-cost candidates at a dial setting.** A finite family has integer
base costs and slopes. The dial adds the same integer parameter times the candidate's
own slope. All minimizers are retained, including both sides of a transition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7 and matching-polynomial expansion, p. 16; §3.2, Proposition 3.5, p. 53.
Vadhan uses distinct polynomial terms for matchings. This common affine perturbation model is
defined here. -/
def winners (S : Finset I) (b s : I → ℤ) (t : ℤ) := S.filter fun i ↦ ∀ j ∈ S,b i+t*s i≤b j+t*s j

/-- **Bad settings for a single perturbation dial.** For a finite nonempty family
with distinct integer slopes on its members, at most $|S|-1$ settings of any finite
integer grid yield multiple optimal candidates. A uniformly sampled grid therefore
has at most that many bad tickets. This counts settings, not pairs of tied minimizers.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7 and matching-polynomial expansion, p. 16; §3.2, Proposition 3.5, p. 53.
Vadhan represents matchings by distinct terms in a determinant and studies fixing random choices.
The common-parameter tie bound is proved here. -/
theorem bound (S : Finset I) (non : S.Nonempty) (b s : I → ℤ) (inj : Set.InjOn s S) (T : Finset ℤ) :
    let bad := T.filter (fun t ↦ 1<(winners S b s t).card)
    bad.card≤S.card-1 := by
  classical
  intro bad; let W := winners S b s
  have order {t u : ℤ} (lt : t<u) {i j} (it : i ∈ W t) (ju : j ∈ W u) : s j≤s i := by
    have a := (mem_filter.mp it).2 j (mem_filter.mp ju).1
    have c := (mem_filter.mp ju).2 i (mem_filter.mp it).1
    by_contra! h; nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr h)]
  obtain ⟨root,rs,least⟩ := exists_min_image S s non
  have pair t (ht : t ∈ bad) : ∃ i ∈ W t,∃ j ∈ W t,s j<s i := by
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp (mem_filter.mp ht).2
    have diff : s i≠s j := fun eq ↦ ne (inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq)
    rcases lt_or_gt_of_ne diff with h|h
    · exact ⟨j,hj,i,hi,h⟩
    · exact ⟨i,hi,j,hj,h⟩
  choose high highMem low lowMem gap using pair
  have hit t (ht : t ∈ bad) : high t ht ∈ S.erase root := by
    refine mem_erase.mpr ⟨?_,(mem_filter.mp (highMem t ht)).1⟩
    intro eq; have a := gap t ht; rw [eq] at a
    exact (not_lt_of_ge (least _ (mem_filter.mp (lowMem t ht)).1)) a
  have separate t (ht : t ∈ bad) u (hu : u ∈ bad) (lt : t<u) : s (high u hu)<s (high t ht) :=
    (order lt (lowMem t ht) (highMem u hu)).trans_lt (gap t ht)
  have card := card_le_card_of_injOn (s := bad) (t := S.erase root)
    (fun t ↦ if h : t ∈ bad then high t h else root) (fun t ht ↦ by
      change t ∈ bad at ht; dsimp only; rw [dite_eq_left ht]; exact hit t ht)
    (by intro t ht u hu eq; change t ∈ bad at ht; change u ∈ bad at hu
        dsimp only at eq; rw [dite_eq_left ht,dite_eq_left hu] at eq
        rcases lt_trichotomy t u with lt|same|lt
        · have h := separate t ht u hu lt; rw [eq] at h; exact (lt_irrefl _ h).elim
        · exact same
        · have h := separate u hu t ht lt; rw [eq] at h; exact (lt_irrefl _ h).elim)
  simpa [card_erase_of_mem rs] using card

/-- **Sharp integer family of tie settings.** Give each candidate $j=0,\ldots,m$
base cost $j^2$ and slope $-j$. The $m$ odd positive settings through $2m-1$ all have
a tie and there are exactly $m$ such settings, attaining the family-size bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7 and matching-polynomial expansion, p. 16; §3.2, Proposition 3.5, p. 53.
Vadhan motivates isolating a single polynomial term. This sharp affine-cost example on the
integer grid is proved here. -/
theorem sharp (m : ℕ) :
    let S := range (m+1); let b := fun j : ℕ ↦ (j:ℤ)^2; let s := fun j : ℕ ↦ -(j:ℤ)
    let grid := (range m).image (fun i : ℕ ↦ 2*(i:ℤ)+1)
    (grid.filter (fun t ↦ 1<(winners S b s t).card))=grid ∧ grid.card=m := by
  intro S b s grid
  have aim (i : ℕ) (hi : i<m) : 1<(winners S b s (2*(i:ℤ)+1)).card := by
    have opt (j : ℕ) : (i:ℤ)^2+(2*(i:ℤ)+1)*(-(i:ℤ))≤(j:ℤ)^2+(2*(i:ℤ)+1)*(-(j:ℤ)) := by
      have pos : 0≤((j:ℤ)-i)*((j:ℤ)-i-1) := by
        by_cases h : j ≤ i
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      nlinarith
    have a : i ∈ winners S b s (2*(i:ℤ)+1) := mem_filter.mpr
      ⟨mem_range.mpr (by omega),fun j _ ↦ opt j⟩
    have c : i+1 ∈ winners S b s (2*(i:ℤ)+1) := by
      apply mem_filter.mpr; refine ⟨mem_range.mpr (by omega),?_⟩; intro j _
      dsimp [b,s]; nlinarith [opt j]
    exact one_lt_card.mpr ⟨i,a,i+1,c,by omega⟩
  constructor
  · apply filter_true_of_mem; intro t ht; obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact aim i (mem_range.mp hi)
  · dsimp [grid]; rw [card_image_of_injective _ (by intro i j eq; dsimp at eq; omega),card_range]

end MathlibExt.Combinatorics.SingleDialIsolationBound
