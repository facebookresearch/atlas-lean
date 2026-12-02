/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Boundary ranks of a Ferrers diagram

For the weakly increasing column heights `c` of a Ferrers diagram in an `n` by `n`
square, let `a l` count the columns of height at most `l`. The horizontal step at column
`i < n` has integer edge rank `i - c i`. The vertical step at level `l < n` has rank
`a l - l - 1`. The two collections of ranks are equal as multisets. The proof sums a
discrete difference over the cells, first by columns and then by rows.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

/-- The number of indices `i < n` whose column height `c i` is at most `l`. -/
def ferrersPrefixCount (n : ℕ) (c : ℕ → ℕ) (l : ℕ) : ℕ :=
  ((range n).filter fun i => c i ≤ l).card

private theorem prefix_le (n : ℕ) (c : ℕ → ℕ) (l : ℕ) : ferrersPrefixCount n c l ≤ n := by
  exact (card_le_card (filter_subset _ _)).trans_eq (card_range n)

private theorem mem_prefix_iff (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j) (l i : ℕ) (hi : i < n) :
    c i ≤ l ↔ i < ferrersPrefixCount n c l := by
  constructor
  · intro hil
    have hs : range (i + 1) ⊆ (range n).filter (fun j => c j ≤ l) := by
      intro j hj
      have hj := mem_range.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), (hc j i (by omega) hi).trans hil⟩
    have hcard := card_le_card hs
    rw [card_range] at hcard
    exact hcard
  · intro hi'
    by_contra hn
    have hs : (range n).filter (fun j => c j ≤ l) ⊆ range i := by
      intro j hj
      obtain ⟨hj, hjl⟩ := mem_filter.mp hj
      have hj := mem_range.mp hj
      apply mem_range.mpr
      by_contra hji
      exact hn ((hc i j (by omega) hj).trans hjl)
    have hcard := card_le_card hs
    rw [card_range] at hcard
    change ferrersPrefixCount n c l ≤ i at hcard
    omega

private theorem upper_columns (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j) (l : ℕ) :
    (range n).filter (fun i => l < c i) = Ico (ferrersPrefixCount n c l) n := by
  ext i
  simp only [mem_filter, mem_range, mem_Ico]
  constructor
  · rintro ⟨hi, hci⟩
    have hiff := mem_prefix_iff n c hc l i hi
    exact ⟨by omega, hi⟩
  · rintro ⟨hia, hi⟩
    have hiff := mem_prefix_iff n c hc l i hi
    exact ⟨hi, by omega⟩

private theorem down_telescope (f : ℤ → ℤ) (i k : ℕ) :
    ∑ p ∈ range k, (f ((i : ℤ) - p) - f ((i : ℤ) - p - 1)) =
      f i - f ((i : ℤ) - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have he : (i : ℤ) - (k + 1 : ℕ) = (i : ℤ) - k - 1 := by omega
    rw [he]
    ring

private theorem up_telescope (f : ℤ → ℤ) (p k : ℕ) :
    ∑ i ∈ range k, (f ((i : ℤ) - p) - f ((i : ℤ) - p - 1)) =
      f ((k : ℤ) - p - 1) - f (-(p : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    have he : ((k + 1 : ℕ) : ℤ) - p - 1 = (k : ℤ) - p := by omega
    rw [he]
    ring

private theorem interval_telescope (f : ℤ → ℤ) (p a n : ℕ) (ha : a ≤ n) :
    ∑ i ∈ Ico a n, (f ((i : ℤ) - p) - f ((i : ℤ) - p - 1)) =
      f ((n : ℤ) - p - 1) - f ((a : ℤ) - p - 1) := by
  rw [sum_Ico_eq_sub _ ha, up_telescope, up_telescope]
  ring

/-- For weakly increasing column heights `c i ≤ n`, sum an integer-valued function on the
horizontal ranks `i - c i` or the vertical ranks `a l - l - 1` to get the same value.
Here `a l` counts columns of height at most `l`, and both indices range over `0 ≤ i, l < n`. -/
theorem ferrersBoundary_sum (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j)
    (hbound : ∀ i < n, c i ≤ n) (f : ℤ → ℤ) :
    ∑ i ∈ range n, f ((i : ℤ) - c i) =
      ∑ l ∈ range n, f ((ferrersPrefixCount n c l : ℤ) - l - 1) := by
  classical
  let g (i p : ℕ) := f ((i : ℤ) - p) - f ((i : ℤ) - p - 1)
  have hswitch : (∑ i ∈ range n, ∑ p ∈ range (c i), g i p) =
      ∑ p ∈ range n, ∑ i ∈ Ico (ferrersPrefixCount n c p) n, g i p := by
    calc
      _ = ∑ i ∈ range n, ∑ p ∈ range n, if p < c i then g i p else 0 := by
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter]
        congr 1
        ext p
        simp only [mem_filter, mem_range]
        have := hbound i (mem_range.mp hi)
        omega
      _ = ∑ p ∈ range n, ∑ i ∈ range n, if p < c i then g i p else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro p hp
        rw [← sum_filter, upper_columns n c hc p]
  have hcol : (∑ i ∈ range n, ∑ p ∈ range (c i), g i p) =
      (∑ i ∈ range n, f i) - ∑ i ∈ range n, f ((i : ℤ) - c i) := by
    calc
      _ = ∑ i ∈ range n, (f i - f ((i : ℤ) - c i)) :=
        sum_congr rfl fun i hi => down_telescope f i (c i)
      _ = _ := by rw [sum_sub_distrib]
  have hrow : (∑ p ∈ range n, ∑ i ∈ Ico (ferrersPrefixCount n c p) n, g i p) =
      (∑ p ∈ range n, f ((n : ℤ) - p - 1)) -
        ∑ p ∈ range n, f ((ferrersPrefixCount n c p : ℤ) - p - 1) := by
    simp only [g, interval_telescope f _ _ n (prefix_le n c _), sum_sub_distrib]
  have hbase : (∑ p ∈ range n, f ((n : ℤ) - p - 1)) = ∑ i ∈ range n, f i := by
    calc
      _ = ∑ p ∈ range n, f ((n - 1 - p : ℕ) : ℤ) := by
        apply sum_congr rfl
        intro p hp
        congr 1
        have hp := mem_range.mp hp
        omega
      _ = _ := sum_range_reflect (fun i : ℕ => f i) n
  rw [hcol, hrow, hbase] at hswitch
  omega

/-- For weakly increasing column heights `c i ≤ n`, each integer `z` occurs equally often as a
horizontal rank `i - c i` and a vertical rank `a l - l - 1`. Here `a l` counts columns of
height at most `l`, and both indices range over `0 ≤ i, l < n`. -/
theorem ferrersBoundary_fiber_card (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j)
    (hbound : ∀ i < n, c i ≤ n) (z : ℤ) :
    ((range n).filter fun i : ℕ => (i : ℤ) - c i = z).card =
      ((range n).filter fun l : ℕ => (ferrersPrefixCount n c l : ℤ) - l - 1 = z).card := by
  have he := ferrersBoundary_sum n c hc hbound (fun w => if w = z then 1 else 0)
  simp only [sum_boole] at he
  exact_mod_cast he

/-- For weakly increasing column heights `c i ≤ n`, an arbitrary function into a commutative
monoid gives the same product over the horizontal ranks `i - c i` and the vertical ranks
`a l - l - 1`. Here `a l` counts columns of height at most `l`, and both indices range over
`0 ≤ i, l < n`. -/
theorem ferrersBoundary_prod {M : Type*} [CommMonoid M] (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j)
    (hbound : ∀ i < n, c i ≤ n) (f : ℤ → M) :
    ∏ i ∈ range n, f ((i : ℤ) - c i) =
      ∏ l ∈ range n, f ((ferrersPrefixCount n c l : ℤ) - l - 1) := by
  classical
  let H (i : ℕ) : ℤ := (i : ℤ) - c i
  let V (l : ℕ) : ℤ := (ferrersPrefixCount n c l : ℤ) - l - 1
  let T := (range n).image H ∪ (range n).image V
  have hH : (∏ i ∈ range n, f (H i)) =
      ∏ z ∈ T, f z ^ ((range n).filter fun i => H i = z).card := by
    rw [← prod_fiberwise_of_maps_to' (g := H) (t := T)
      (fun i hi => mem_union_left _ (mem_image_of_mem _ hi)) f]
    apply prod_congr rfl
    intro z hz
    simp
  have hV : (∏ l ∈ range n, f (V l)) =
      ∏ z ∈ T, f z ^ ((range n).filter fun l => V l = z).card := by
    rw [← prod_fiberwise_of_maps_to' (g := V) (t := T)
      (fun l hl => mem_union_right _ (mem_image_of_mem _ hl)) f]
    apply prod_congr rfl
    intro z hz
    simp
  rw [show (∏ i ∈ range n, f ((i : ℤ) - c i)) = _ from hH,
    show (∏ l ∈ range n, f ((ferrersPrefixCount n c l : ℤ) - l - 1)) = _ from hV]
  apply prod_congr rfl
  intro z hz
  rw [ferrersBoundary_fiber_card n c hc hbound z]

/-- Horizontal corners are the indices `i < n` of height `c i < n` that end a run of equal
heights. Such a column ends the board or precedes a column of a different height. -/
def ferrersLastCorners (n : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  (range n).filter fun i => c i < n ∧ (i + 1 = n ∨ c (i + 1) ≠ c i)

/-- Vertical corners are the levels `l < n` attained as a height `c i` for some `i < n`. -/
def ferrersOccupiedLevels (n : ℕ) (c : ℕ → ℕ) : Finset ℕ :=
  (range n).filter fun l => l ∈ (range n).image c

private theorem prefix_at_last (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j) (i : ℕ) (hi : i < n)
    (hlast : i + 1 = n ∨ c (i + 1) ≠ c i) :
    ferrersPrefixCount n c (c i) = i + 1 := by
  have hpos : i < ferrersPrefixCount n c (c i) :=
    (mem_prefix_iff n c hc (c i) i hi).mp le_rfl
  have hcap := prefix_le n c (c i)
  have hnot : ¬i + 1 < ferrersPrefixCount n c (c i) := by
    intro hlt
    have hin : i + 1 < n := by omega
    have hnext := (mem_prefix_iff n c hc (c i) (i + 1) hin).mpr hlt
    rcases hlast with hlast | hlast
    · omega
    · exact hlast (Nat.le_antisymm hnext (hc i (i + 1) (by omega) hin))
  omega

private theorem corner_bijective (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j) :
    Set.BijOn c (ferrersLastCorners n c : Set ℕ) (ferrersOccupiedLevels n c : Set ℕ) := by
  constructor
  · intro i hi
    obtain ⟨hi, hci, _⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr hci, mem_image_of_mem c hi⟩
  constructor
  · intro i hi j hj he
    obtain ⟨hi, _, hilast⟩ := mem_filter.mp hi
    obtain ⟨hj, _, hjlast⟩ := mem_filter.mp hj
    have hi' := prefix_at_last n c hc i (mem_range.mp hi) hilast
    have hj' := prefix_at_last n c hc j (mem_range.mp hj) hjlast
    rw [he] at hi'
    omega
  · intro l hl
    obtain ⟨hl, hm⟩ := mem_filter.mp hl
    have hl := mem_range.mp hl
    obtain ⟨i, hi, he⟩ := mem_image.mp hm
    have hi := mem_range.mp hi
    have hia : i < ferrersPrefixCount n c l :=
      (mem_prefix_iff n c hc l i hi).mp he.le
    let j := ferrersPrefixCount n c l - 1
    have hcap := prefix_le n c l
    have hj : j < n := by omega
    have hjpre : j < ferrersPrefixCount n c l := by omega
    have hjhi := (mem_prefix_iff n c hc l j hj).mpr hjpre
    have hjlo : l ≤ c j := by
      rw [← he]
      exact hc i j (by omega) hj
    have hje : c j = l := Nat.le_antisymm hjhi hjlo
    have hjlast : j + 1 = n ∨ c (j + 1) ≠ c j := by
      by_cases he' : j + 1 = n
      · exact Or.inl he'
      · right
        intro hsame
        have hjn : j + 1 < n := by omega
        have hjnext : c (j + 1) ≤ l := by simpa only [hsame, hje] using (le_rfl : l ≤ l)
        have hjnextpre := (mem_prefix_iff n c hc l (j + 1) hjn).mp hjnext
        omega
    exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hje ▸ hl, hjlast⟩, hje⟩

/-- For weakly increasing column heights, let column `i < n` end a run of equal heights at
`l = c i < n`. Its horizontal rank `i - c i` equals the vertical rank `a l - l - 1` at
level `l`, where `a l` counts the columns of height at most `l`. -/
theorem ferrersBoundary_corner_rank (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j) (i : ℕ)
    (hi : i ∈ ferrersLastCorners n c) :
    (ferrersPrefixCount n c (c i) : ℤ) - c i - 1 = (i : ℤ) - c i := by
  obtain ⟨hi, _, hlast⟩ := mem_filter.mp hi
  rw [prefix_at_last n c hc i (mem_range.mp hi) hlast]
  omega

private theorem split_fiber_card (I S : Finset ℕ) (hsub : S ⊆ I) (r : ℕ → ℤ) (z : ℤ) :
    (S.filter fun i => r i = z).card +
        ((I.filter fun i => i ∉ S).filter fun i => r i = z).card =
      (I.filter fun i => r i = z).card := by
  classical
  have h₁ : ((I.filter fun i => r i = z).filter fun i => i ∈ S) =
      S.filter (fun i => r i = z) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun ⟨⟨_, hr⟩, hi⟩ => ⟨hi, hr⟩, fun ⟨hi, hr⟩ => ⟨⟨hsub hi, hr⟩, hi⟩⟩
  have h₂ : ((I.filter fun i => r i = z).filter fun i => i ∉ S) =
      (I.filter fun i => i ∉ S).filter (fun i => r i = z) := by
    ext i
    simp only [mem_filter]
    tauto
  have he := card_filter_add_card_filter_not (s := I.filter fun i => r i = z) (fun i => i ∈ S)
  rwa [h₁, h₂] at he

private theorem prod_of_fiber_card {M : Type*} [CommMonoid M] (s t : Finset ℕ)
    (H V : ℕ → ℤ)
    (hcard : ∀ z, (s.filter fun i => H i = z).card = (t.filter fun i => V i = z).card)
    (f : ℤ → M) : (∏ i ∈ s, f (H i)) = ∏ j ∈ t, f (V j) := by
  classical
  let T := s.image H ∪ t.image V
  have hH : (∏ i ∈ s, f (H i)) = ∏ z ∈ T, f z ^ (s.filter fun i => H i = z).card := by
    rw [← prod_fiberwise_of_maps_to' (g := H) (t := T)
      (fun i hi => mem_union_left _ (mem_image_of_mem _ hi)) f]
    exact prod_congr rfl fun z hz => by simp
  have hV : (∏ j ∈ t, f (V j)) = ∏ z ∈ T, f z ^ (t.filter fun j => V j = z).card := by
    rw [← prod_fiberwise_of_maps_to' (g := V) (t := T)
      (fun j hj => mem_union_right _ (mem_image_of_mem _ hj)) f]
    exact prod_congr rfl fun z hz => by simp
  rw [hH, hV]
  exact prod_congr rfl fun z hz => by rw [hcard z]

/-- For weakly increasing column heights `c i ≤ n`, the products of `f (i - c i)` over
columns and `f (a l - l - 1)` over levels agree, where `a l` counts columns of height at most
`l`. The indices satisfy `0 ≤ i, l < n`. At each attained height `l < n`, pair the last column
of height `l` with the vertical step at level `l`. Replacing both factors in each pair by
`g l` gives equal products in any commutative monoid. -/
theorem ferrersBoundary_modified_prod {M : Type*} [CommMonoid M] (n : ℕ) (c : ℕ → ℕ)
    (hc : ∀ i j, i ≤ j → j < n → c i ≤ c j)
    (hbound : ∀ i < n, c i ≤ n) (f : ℤ → M) (g : ℕ → M) :
    (∏ i ∈ range n, if i ∈ ferrersLastCorners n c then g (c i) else f ((i : ℤ) - c i)) =
      ∏ l ∈ range n, if l ∈ ferrersOccupiedLevels n c then g l else
        f ((ferrersPrefixCount n c l : ℤ) - l - 1) := by
  classical
  let A := ferrersLastCorners n c
  let B := ferrersOccupiedLevels n c
  let H (i : ℕ) : ℤ := (i : ℤ) - c i
  let V (l : ℕ) : ℤ := (ferrersPrefixCount n c l : ℤ) - l - 1
  have hA : A ⊆ range n := filter_subset _ _
  have hB : B ⊆ range n := filter_subset _ _
  have hbij := corner_bijective n c hc
  have hmarked (z : ℤ) : (A.filter fun i => H i = z).card = (B.filter fun l => V l = z).card := by
    apply card_nbij c
    · intro i hi
      obtain ⟨hi, hr⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hbij.mapsTo hi, ?_⟩
      exact (ferrersBoundary_corner_rank n c hc i hi).trans hr
    · intro i hi j hj he
      exact hbij.injOn (mem_filter.mp hi).1 (mem_filter.mp hj).1 he
    · intro l hl
      obtain ⟨hl, hr⟩ := mem_filter.mp hl
      obtain ⟨i, hi, rfl⟩ := hbij.surjOn hl
      refine ⟨i, mem_filter.mpr ⟨hi, ?_⟩, rfl⟩
      exact (ferrersBoundary_corner_rank n c hc i hi).symm.trans hr
  have hrest (z : ℤ) :
      (((range n).filter fun i => i ∉ A).filter fun i => H i = z).card =
        (((range n).filter fun l => l ∉ B).filter fun l => V l = z).card := by
    have ht := ferrersBoundary_fiber_card n c hc hbound z
    change ((range n).filter fun i => H i = z).card =
      ((range n).filter fun l => V l = z).card at ht
    have h₁ := split_fiber_card (range n) A hA H z
    have h₂ := split_fiber_card (range n) B hB V z
    have h₃ := hmarked z
    omega
  have hpmarked : (∏ i ∈ A, g (c i)) = ∏ l ∈ B, g l := by
    exact prod_nbij c hbij.mapsTo hbij.injOn hbij.surjOn (fun i hi => rfl)
  have hprest := prod_of_fiber_card ((range n).filter fun i => i ∉ A)
    ((range n).filter fun l => l ∉ B) H V hrest f
  have hfA : (range n).filter (fun i => i ∈ A) = A := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
  have hfB : (range n).filter (fun i => i ∈ B) = B := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hB h, h⟩⟩
  change (∏ i ∈ range n, if i ∈ A then g (c i) else f (H i)) =
    ∏ l ∈ range n, if l ∈ B then g l else f (V l)
  rw [prod_ite, prod_ite, hfA, hfB, hpmarked, hprest]

end

end MetaMathlibExt
