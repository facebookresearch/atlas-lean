/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MPTQSets
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Five-element sets with two negative elements are not MPTQ sets

`not_isMPTQSet_of_card_five_two_neg` is Lemma 5 of Shetty and Shankar's paper. Taking logarithms
of absolute values, with a sign tag, converts products and quotients to sums and differences.
The two mixed difference families are reflections of one another. Their overlap forces an
overlap in the positive sums, which offsets the lost differences in the cardinality bound.

## References

* Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*, INTEGERS 24
  (2024), [Article A96](https://math.colgate.edu/~integers/y96/y96.pdf#page=5), Lemma 5, pp. 5–10.
-/

set_option autoImplicit false

open scoped Pointwise

namespace MetaMathlibExt

-- Normalize the three positive logarithms to 0 < a < s, and let d be the gap
-- between the two negative logarithms. The cross differences are a translate
-- of cross, together with their reflection across h / 2.
private noncomputable def positiveSums (a s : ℝ) : Finset ℝ :=
  {0, a, s, 2 * a, a + s, 2 * s}

private noncomputable def positiveDiffs (a s d : ℝ) : Finset ℝ :=
  {0, a, -a, s, -s, s - a, a - s, d, -d}

private noncomputable def negativeSums (h d : ℝ) : Finset ℝ :=
  {h, h + d, h + 2 * d}

private noncomputable def cross (a s d : ℝ) : Finset ℝ :=
  {0, a, s, -d, a - d, s - d}

private noncomputable def mirror (h : ℝ) (C : Finset ℝ) : Finset ℝ :=
  C.image (h - ·)

private theorem card_mirror (h : ℝ) (C : Finset ℝ) : (mirror h C).card = C.card := by
  apply Finset.card_image_of_injective
  intro x y hxy
  linarith

private theorem card_cross_ge_four {a s d : ℝ} (ha : 0 < a) (has : a < s) (hd : 0 < d) :
    4 ≤ (cross a s d).card := by
  classical
  let V : Finset ℝ := {0, a, s, -d}
  have hV : V.card = 4 := by
    have h0a : (0 : ℝ) ≠ a := by linarith
    have h0s : (0 : ℝ) ≠ s := by linarith
    have h0d : (0 : ℝ) ≠ -d := by linarith
    have has' : a ≠ s := by linarith
    have had : a ≠ -d := by linarith
    have hsd : s ≠ -d := by linarith
    simp [V, Finset.card_insert_of_notMem, h0a, h0s, h0d, has', had, hsd]
  rw [← hV]
  apply Finset.card_le_card
  simp only [V, cross, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  simp

private theorem bounds_cross {a s d x : ℝ} (ha : 0 < a) (has : a < s) (hd : 0 < d)
    (hx : x ∈ cross a s d) : -d ≤ x ∧ x ≤ s := by
  classical
  simp only [cross, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith

private theorem cross_eq_image {a s d : ℝ} :
    cross a s d = ({0, a, s} : Finset ℝ) ∪ ({0, a, s} : Finset ℝ).image (· - d) := by
  classical
  ext x
  simp only [cross, Finset.mem_union, Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_singleton, zero_sub]
  tauto

private theorem card_pos_sum_le (a s : ℝ) : (positiveSums a s).card ≤ 6 := by
  classical
  calc
    _ = ([0, a, s, 2 * a, a + s, 2 * s] : List ℝ).toFinset.card := by
      simp [positiveSums]
    _ ≤ _ := List.toFinset_card_le _

private theorem overlap_sums {a s d h : ℝ}
    (hint : (cross a s d ∩ mirror h (cross a s d)).Nonempty) :
    (positiveSums a s ∩ negativeSums h d).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hint
  obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hx
  change x ∈ (cross a s d).image (h - ·) at hy
  obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hy
  have hxy : h = x + y := by linarith
  rw [cross_eq_image] at hx hy
  simp only [Finset.mem_union, Finset.mem_image] at hx hy
  have add_mem {u v : ℝ} (hu : u ∈ ({0, a, s} : Finset ℝ))
      (hv : v ∈ ({0, a, s} : Finset ℝ)) : u + v ∈ positiveSums a s := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp only [positiveSums, Finset.mem_insert, Finset.mem_singleton] <;> grind
  rcases hx with hx | ⟨u, hu, hue⟩ <;> rcases hy with hy | ⟨v, hv, hve⟩
  · refine ⟨h, Finset.mem_inter.mpr ⟨?_, by simp [negativeSums]⟩⟩
    rw [hxy]
    exact add_mem hx hy
  · refine ⟨h + d, Finset.mem_inter.mpr ⟨?_, by simp [negativeSums]⟩⟩
    rw [show h + d = x + v by linarith]
    exact add_mem hx hv
  · refine ⟨h + d, Finset.mem_inter.mpr ⟨?_, by simp [negativeSums]⟩⟩
    rw [show h + d = u + y by linarith]
    exact add_mem hu hy
  · refine ⟨h + 2 * d, Finset.mem_inter.mpr ⟨?_, by simp [negativeSums]⟩⟩
    rw [show h + 2 * d = u + v by linarith]
    exact add_mem hu hv

-- A reflection with no new points has to exchange the endpoints of the cross set.
private theorem center_of_mirror_subset {a s d h : ℝ} (ha : 0 < a) (has : a < s) (hd : 0 < d)
    (hsub : mirror h (cross a s d) ⊆ cross a s d) : h = s - d := by
  have hs : s ∈ cross a s d := by simp [cross]
  have hb : -d ∈ cross a s d := by simp [cross]
  have hmin := (bounds_cross ha has hd (hsub (Finset.mem_image_of_mem (h - ·) hs))).1
  have hmax := (bounds_cross ha has hd (hsub (Finset.mem_image_of_mem (h - ·) hb))).2
  linarith

private theorem card_new_ge_two {C F : Finset ℝ} {x y : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) (hxc : x ∉ C) (hyc : y ∉ C) (hne : x ≠ y) :
    2 ≤ (F \ C).card := by
  classical
  have hh : ({x, y} : Finset ℝ) ⊆ F \ C := by
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hx, hy, hxc, hyc]
  simpa [Finset.card_pair hne] using Finset.card_le_card hh

private theorem ap_mirror_centers {a d h : ℝ} (ha : 0 < a) (hd : d = a ∨ d = 2 * a)
    (hle : (mirror h (cross a (2 * a) d) \ cross a (2 * a) d).card ≤ 1) :
    h = 2 * a - d ∨ h = 2 * a - d - a ∨ h = 2 * a - d + a := by
  classical
  let C := cross a (2 * a) d
  let F := mirror h C
  change (F \ C).card ≤ 1 at hle
  have hd0 : 0 < d := by rcases hd with h | h <;> linarith
  have ha2 : a < 2 * a := by linarith
  have hm {x : ℝ} (hx : x ∈ C) : h - x ∈ F := Finset.mem_image_of_mem _ hx
  have hs : 2 * a ∈ C := by simp [C, cross]
  have hA : a ∈ C := by simp [C, cross]
  have hb : -d ∈ C := by simp [C, cross]
  have hB : a - d ∈ C := by simp [C, cross]
  have nearBottom {x : ℝ} (hx : -d < x) (hy : x < a - d) : x ∉ C := by
    simp only [C, cross, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rcases hd with h | h <;> linarith
  have nearTop {x : ℝ} (hx : a < x) (hy : x < 2 * a) : x ∉ C := by
    simp only [C, cross, Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rcases hd with h | h <;> linarith
  rcases lt_trichotomy h (2 * a - d) with hl | he | hr
  · right; left
    rcases lt_trichotomy h (2 * a - d - a) with hl' | he | hr'
    · have hn₁ (ht : h - 2 * a ∈ C) : False := by
        have := (bounds_cross ha ha2 hd0 ht).1
        linarith
      have hn₂ (ht : h - a ∈ C) : False := by
        have := (bounds_cross ha ha2 hd0 ht).1
        linarith
      have hk := card_new_ge_two (hm hs) (hm hA) hn₁ hn₂ (by linarith : h - 2 * a ≠ h - a)
      omega
    · exact he
    · have hn₁ (ht : h - 2 * a ∈ C) : False := by
        have := (bounds_cross ha ha2 hd0 ht).1
        linarith
      have hn₂ : h - a ∉ C := nearBottom (by linarith) (by linarith)
      have hk := card_new_ge_two (hm hs) (hm hA) hn₁ hn₂ (by linarith : h - 2 * a ≠ h - a)
      omega
  · exact Or.inl he
  · right; right
    rcases lt_trichotomy h (2 * a - d + a) with hl' | he | hr'
    · have hn₁ (ht : h - -d ∈ C) : False := by
        have := (bounds_cross ha ha2 hd0 ht).2
        linarith
      have hn₂ : h - (a - d) ∉ C := nearTop (by linarith) (by linarith)
      have hk := card_new_ge_two (hm hb) (hm hB) hn₁ hn₂ (by linarith : h - -d ≠ h - (a - d))
      omega
    · exact he
    · have hn₁ (ht : h - -d ∈ C) : False := by
        have := (bounds_cross ha ha2 hd0 ht).2
        linarith
      have hn₂ (ht : h - (a - d) ∈ C) : False := by
        have := (bounds_cross ha ha2 hd0 ht).2
        linarith
      have hk := card_new_ge_two (hm hb) (hm hB) hn₁ hn₂ (by linarith : h - -d ≠ h - (a - d))
      omega

private theorem card_sums_ap_le (a : ℝ) : (positiveSums a (2 * a)).card ≤ 5 := by
  classical
  calc
    _ = ([0, a, 2 * a, a + 2 * a, 2 * (2 * a)] : List ℝ).toFinset.card := by
      simp [positiveSums]
    _ ≤ _ := List.toFinset_card_le _

private theorem card_extra_sums {h d : ℝ} (hd : 0 < d) : (negativeSums h d).card = 3 := by
  classical
  have h₁ : h ≠ h + d := by linarith
  have h₂ : h ≠ h + 2 * d := by linarith
  have h₃ : h + d ≠ h + 2 * d := by linarith
  simp [negativeSums, Finset.card_insert_of_notMem, h₁, h₂, h₃]

private theorem card_diffs_ge_five {a s d : ℝ} (ha : 0 < a) (has : a < s) :
    5 ≤ (positiveDiffs a s d).card := by
  classical
  let L : List ℝ := [0, a, -a, s, -s]
  have hL : L.Nodup := by
    simp only [L, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_true, not_false_eq_true]
    repeat' constructor
    all_goals linarith
  have he : L.toFinset.card = 5 := List.toFinset_card_of_nodup hL
  rw [← he]
  apply Finset.card_le_card
  intro x hx
  simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [positiveDiffs]

private theorem card_diffs_ge_seven {a s d : ℝ} (ha : 0 < a) (has : a < s)
    (hn : s ≠ 2 * a) : 7 ≤ (positiveDiffs a s d).card := by
  classical
  let L : List ℝ := [0, a, -a, s, -s, s - a, a - s]
  have hL : L.Nodup := by
    simp only [L, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_true, not_false_eq_true]
    repeat' constructor
    all_goals first | linarith | (intro he; apply hn; linarith)
  have he : L.toFinset.card = 7 := List.toFinset_card_of_nodup hL
  rw [← he]
  apply Finset.card_le_card
  intro x hx
  simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [positiveDiffs]

private theorem diffs_outside_gaps {a s d : ℝ} (ha : 0 < a) (has : a < s) (hd : 0 < d)
    (h₁ : d ≠ a) (h₂ : d ≠ s) (h₃ : d ≠ s - a) :
    (if s = 2 * a then 7 else 9) ≤ (positiveDiffs a s d).card := by
  classical
  by_cases hs : s = 2 * a
  · let L : List ℝ := [0, a, -a, s, -s, d, -d]
    have hL : L.Nodup := by
      simp only [L, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, and_true, not_false_eq_true]
      repeat' constructor
      all_goals first | linarith | (intro he; first | (apply h₁; linarith) | (apply h₂; linarith))
    have he : L.toFinset.card = 7 := List.toFinset_card_of_nodup hL
    simp only [ite_eq_left hs]
    rw [← he]
    apply Finset.card_le_card
    intro x hx
    simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [positiveDiffs]
  · let L : List ℝ := [0, a, -a, s, -s, s - a, a - s, d, -d]
    have hL : L.Nodup := by
      simp only [L, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, and_true, not_false_eq_true]
      repeat' constructor
      all_goals first | linarith | (intro he; first
        | (apply hs; linarith) | (apply h₁; linarith) | (apply h₂; linarith)
        | (apply h₃; linarith))
    have he : L.toFinset.card = 9 := List.toFinset_card_of_nodup hL
    simp only [ite_eq_right hs]
    rw [← he]
    apply Finset.card_le_card
    intro x hx
    simp only [L, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hv | hv | hv | hv | hv | hv | hv | hv | hv <;>
      simp [positiveDiffs, hv]

private theorem ap_center_overlap {a d : ℝ} (ha : 0 < a) (hd : d = a ∨ d = 2 * a) :
    (positiveSums a (2 * a) ∩ negativeSums (2 * a - d) d).card = 3 := by
  classical
  have hd0 : 0 < d := by rcases hd with h | h <;> linarith
  rw [Finset.inter_eq_right.mpr ?_, card_extra_sums hd0]
  intro x hx
  simp only [negativeSums, Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [positiveSums, Finset.mem_insert, Finset.mem_singleton]
  rcases hd with hd | hd <;> rcases hx with hx | hx | hx <;> grind

private theorem ap_near_center_overlap {a d h : ℝ} (ha : 0 < a) (hd : d = a ∨ d = 2 * a)
    (hh : h = 2 * a - d - a ∨ h = 2 * a - d + a) :
    2 ≤ (positiveSums a (2 * a) ∩ negativeSums h d).card := by
  classical
  let S := positiveSums a (2 * a) ∩ negativeSums h d
  have ha1 : 0 ≠ a := by linarith
  have ha2 : a ≠ 2 * a := by linarith
  have ha3 : a ≠ 3 * a := by linarith
  have ha4 : 2 * a ≠ 3 * a := by linarith
  rcases hd with hd | hd <;> rcases hh with hh | hh
  · have hsub : ({0, a} : Finset ℝ) ⊆ S := by
      simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter,
        negativeSums, positiveSums, Finset.mem_insert, Finset.mem_singleton]
      grind
    simpa [Finset.card_pair ha1] using Finset.card_le_card hsub
  · have hsub : ({2 * a, 3 * a} : Finset ℝ) ⊆ S := by
      simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter,
        negativeSums, positiveSums, Finset.mem_insert, Finset.mem_singleton]
      grind
    simpa [Finset.card_pair ha4] using Finset.card_le_card hsub
  · have hsub : ({a, 3 * a} : Finset ℝ) ⊆ S := by
      simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter,
        negativeSums, positiveSums, Finset.mem_insert, Finset.mem_singleton]
      grind
    simpa [Finset.card_pair ha3] using Finset.card_le_card hsub
  · have hsub : ({a, 3 * a} : Finset ℝ) ⊆ S := by
      simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter,
        negativeSums, positiveSums, Finset.mem_insert, Finset.mem_singleton]
      grind
    simpa [Finset.card_pair ha3] using Finset.card_le_card hsub

private theorem center_overlap_ge_two {a s d : ℝ} (ha : 0 < a) (has : a < s)
    (hd : d = a ∨ d = s ∨ d = s - a) :
    2 ≤ (positiveSums a s ∩ negativeSums (s - d) d).card := by
  classical
  let S := positiveSums a s ∩ negativeSums (s - d) d
  rcases hd with h | h | h
  · have hne : s ≠ a + s := by linarith
    have hh : ({s, a + s} : Finset ℝ) ⊆ S := by
      simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter,
        negativeSums, positiveSums, Finset.mem_insert, Finset.mem_singleton]
      grind
    simpa [Finset.card_pair hne] using Finset.card_le_card hh
  · have hne : (0 : ℝ) ≠ s := by linarith
    have hh : ({0, s} : Finset ℝ) ⊆ S := by
      simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter,
        negativeSums, positiveSums, Finset.mem_insert, Finset.mem_singleton]
      grind
    simpa [Finset.card_pair hne] using Finset.card_le_card hh
  · have hne : a ≠ s := by linarith
    have hh : ({a, s} : Finset ℝ) ⊆ S := by
      simp only [S, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter,
        negativeSums, positiveSums, Finset.mem_insert, Finset.mem_singleton]
      grind
    simpa [Finset.card_pair hne] using Finset.card_le_card hh

-- The loss from the naive positive-sum bound is the number of common sums;
-- the gain in negative differences is the number added by reflection.
private theorem additive_count_bound {a s d h : ℝ} (ha : 0 < a) (has : a < s) (hd : 0 < d) :
    (positiveSums a s ∪ negativeSums h d).card + (cross a s d).card ≤
      (positiveDiffs a s d).card + (cross a s d ∪ mirror h (cross a s d)).card := by
  classical
  let C := cross a s d
  let F := mirror h C
  let P := positiveSums a s
  let E := negativeSums h d
  let Q := positiveDiffs a s d
  let j := (P ∩ E).card
  let k := (F \ C).card
  change (P ∪ E).card + C.card ≤ Q.card + (C ∪ F).card
  have hsums : (P ∪ E).card + j = P.card + 3 := by
    unfold j
    rw [Finset.card_union_add_card_inter]
    congr 1
    exact card_extra_sums hd
  have hcross : (C ∪ F).card = C.card + k := by
    have he : C ∪ F = C ∪ (F \ C) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hj : Disjoint C (F \ C) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_sdiff.mp hy).2 hx
    rw [he, Finset.card_union_of_disjoint hj]
  have shared (hk : k < 4) : 1 ≤ j := by
    have h0 : (C ∩ F).Nonempty := by
      by_contra he
      have heq : F \ C = F := by
        ext x
        simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
        intro hx hx'
        exact he ⟨x, Finset.mem_inter.mpr ⟨hx', hx⟩⟩
      have hcard : k = C.card := by
        change (F \ C).card = C.card
        rw [heq, card_mirror]
      have hc := card_cross_ge_four ha has hd
      change 4 ≤ C.card at hc
      omega
    exact Finset.card_pos.mpr (overlap_sums h0)
  have center (hk : k = 0) : h = s - d := by
    have he : F \ C = ∅ := Finset.card_eq_zero.mp hk
    exact center_of_mirror_subset ha has hd (Finset.sdiff_eq_empty_iff_subset.mp he)
  have hbudget : P.card + 3 ≤ Q.card + (j + k) := by
    by_cases ha' : s = 2 * a
    · have hp : P.card ≤ 5 := by
        change (positiveSums a s).card ≤ 5
        rw [ha']
        exact card_sums_ap_le a
      by_cases hd' : d = a ∨ d = 2 * a
      · have hq : 5 ≤ Q.card := card_diffs_ge_five ha has
        have hb : 3 ≤ j + k := by
          by_cases hk : 2 ≤ k
          · by_cases hk' : k < 3
            · have hj := shared (by omega : k < 4)
              omega
            · omega
          · have hk' : (mirror h (cross a (2 * a) d) \ cross a (2 * a) d).card ≤ 1 := by
              have : k ≤ 1 := by omega
              simpa [k, C, F, ha'] using this
            rcases ap_mirror_centers ha hd' hk' with hc | hl | hr
            · have hj : j = 3 := by
                change (positiveSums a s ∩ negativeSums h d).card = 3
                rw [ha', hc, ap_center_overlap ha hd']
              omega
            · have hj : 2 ≤ j := by
                change 2 ≤ (positiveSums a s ∩ negativeSums h d).card
                rw [ha']
                exact ap_near_center_overlap ha hd' (Or.inl hl)
              have hk0 : k ≠ 0 := by
                intro he
                have hh := center he
                linarith
              have hkpos := Nat.pos_of_ne_zero hk0
              omega
            · have hj : 2 ≤ j := by
                change 2 ≤ (positiveSums a s ∩ negativeSums h d).card
                rw [ha']
                exact ap_near_center_overlap ha hd' (Or.inr hr)
              have hk0 : k ≠ 0 := by
                intro he
                have hh := center he
                linarith
              have hkpos := Nat.pos_of_ne_zero hk0
              omega
        omega
      · have h₁ : d ≠ a := fun he => hd' (Or.inl he)
        have h₂ : d ≠ s := fun he => hd' (Or.inr (he.trans ha'))
        have h₃ : d ≠ s - a := fun he => hd' (Or.inl (by linarith))
        have hq : 7 ≤ Q.card := by
          simpa only [ite_eq_left ha'] using diffs_outside_gaps ha has hd h₁ h₂ h₃
        by_cases hk : 1 ≤ k
        · omega
        · have hj := shared (by omega : k < 4)
          omega
    · have hp : P.card ≤ 6 := card_pos_sum_le a s
      by_cases hd' : d = a ∨ d = s ∨ d = s - a
      · have hq : 7 ≤ Q.card := card_diffs_ge_seven ha has ha'
        have hb : 2 ≤ j + k := by
          by_cases hk : 2 ≤ k
          · omega
          · by_cases hk' : 1 ≤ k
            · have hj := shared (by omega : k < 4)
              omega
            · have hc := center (by omega : k = 0)
              have hj : 2 ≤ j := by
                change 2 ≤ (positiveSums a s ∩ negativeSums h d).card
                rw [hc]
                exact center_overlap_ge_two ha has hd'
              omega
        omega
      · have h₁ : d ≠ a := fun he => hd' (Or.inl he)
        have h₂ : d ≠ s := fun he => hd' (Or.inr (Or.inl he))
        have h₃ : d ≠ s - a := fun he => hd' (Or.inr (Or.inr he))
        have hq : 9 ≤ Q.card := by
          simpa only [ite_eq_right ha'] using diffs_outside_gaps ha has hd h₁ h₂ h₃
        omega
  omega

-- A sign tag retains the distinction between positive and negative values;
-- on either half-line the logarithm preserves distinct magnitudes.
private noncomputable def signedLog (c x : ℝ) : Bool × ℝ :=
  (decide (x < 0), Real.log x - c)

private theorem signedLog_injOn (c : ℝ) : Set.InjOn (signedLog c) {x | x ≠ 0} := by
  intro x hx y hy he
  change x ≠ 0 at hx
  change y ≠ 0 at hy
  have hs := congrArg Prod.fst he
  have hl := congrArg Prod.snd he
  change decide (x < 0) = decide (y < 0) at hs
  change Real.log x - c = Real.log y - c at hl
  have hlog : Real.log |x| = Real.log |y| := by
    rw [Real.log_abs, Real.log_abs]
    linarith
  have habs : |x| = |y| := Real.log_injOn_pos (abs_pos.mpr hx) (abs_pos.mpr hy) hlog
  by_cases hx' : x < 0 <;> by_cases hy' : y < 0
  · rw [abs_of_neg hx', abs_of_neg hy'] at habs
    linarith only [habs]
  · simp [hx', hy'] at hs
  · simp [hx', hy'] at hs
  · rw [abs_of_nonneg (le_of_not_gt hx'), abs_of_nonneg (le_of_not_gt hy')] at habs
    exact habs

private noncomputable def tagged (b : Bool) (S : Finset ℝ) : Finset (Bool × ℝ) :=
  S.image (b, ·)

private theorem mem_tagged {b : Bool} {S : Finset ℝ} {w : Bool × ℝ} :
    w ∈ tagged b S ↔ w.1 = b ∧ w.2 ∈ S := by
  classical
  rcases w with ⟨c, x⟩
  constructor
  · intro hw
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hw
    simp only [Prod.mk.injEq] at he
    simpa [he.1, he.2] using hy
  · rintro ⟨bc, hx⟩
    exact Finset.mem_image.mpr ⟨x, hx, by simpa using bc.symm⟩

private theorem card_tagged (b : Bool) (S : Finset ℝ) : (tagged b S).card = S.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact congrArg Prod.snd h

private theorem card_tagged_union (S T : Finset ℝ) :
    (tagged false S ∪ tagged true T).card = S.card + T.card := by
  have hd : Disjoint (tagged false S) (tagged true T) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h₁ := (mem_tagged.mp hx).1
    have h₂ := (mem_tagged.mp hy).1
    simp [h₁] at h₂
  rw [Finset.card_union_of_disjoint hd, card_tagged, card_tagged]

private theorem card_translate (c : ℝ) (S : Finset ℝ) : (S.image (· + c)).card = S.card := by
  apply Finset.card_image_of_injective
  intro x y he
  linarith

private theorem signedLog_mul {x y c p q : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : Real.log x = p) (hq : Real.log y = q) :
    signedLog c (x * y) = (Bool.xor (decide (x < 0)) (decide (y < 0)), p + q - c) := by
  apply Prod.ext
  · change decide (x * y < 0) = Bool.xor (decide (x < 0)) (decide (y < 0))
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · simp [hx', hy', (mul_pos_of_neg_of_neg hx' hy').not_gt]
    · simp [hx', hy'.not_gt, mul_neg_of_neg_of_pos hx' hy']
    · simp [hx'.not_gt, hy', mul_neg_of_pos_of_neg hx' hy']
    · simp [hx'.not_gt, hy'.not_gt, (mul_pos hx' hy').not_gt]
  · simp [signedLog, Real.log_mul hx hy, hp, hq]

private theorem signedLog_div {x y p q : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : Real.log x = p) (hq : Real.log y = q) :
    signedLog 0 (x / y) = (Bool.xor (decide (x < 0)) (decide (y < 0)), p - q) := by
  apply Prod.ext
  · change decide (x / y < 0) = Bool.xor (decide (x < 0)) (decide (y < 0))
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · simp [hx', hy', (div_pos_of_neg_of_neg hx' hy').not_gt]
    · simp [hx', hy'.not_gt, div_neg_of_neg_of_pos hx' hy']
    · simp [hx'.not_gt, hy', div_neg_of_pos_of_neg hx' hy']
    · simp [hx'.not_gt, hy'.not_gt, (div_pos hx' hy').not_gt]
  · simp [signedLog, Real.log_div hx hy, hp, hq]

private def combine (f : ℝ → ℝ → ℝ) (x y : Bool × ℝ) : Bool × ℝ :=
  (Bool.xor x.1 y.1, f x.2 y.2)

private theorem combine_tagged (f : ℝ → ℝ → ℝ) (b c : Bool) (S T : Finset ℝ) :
    Finset.image₂ (combine f) (tagged b S) (tagged c T) =
      tagged (Bool.xor b c) (Finset.image₂ f S T) := by
  simp only [tagged, Finset.image₂_image_left, Finset.image₂_image_right, Finset.image_image₂,
    combine]

private theorem signedLog_mul_image {A : Finset ℝ} {c : ℝ} (hz : 0 ∉ A) :
    (A * A).image (signedLog (c + c)) =
      Finset.image₂ (combine (· + ·)) (A.image (signedLog c)) (A.image (signedLog c)) := by
  classical
  ext w
  simp only [Finset.mem_image, Finset.mem_image₂]
  constructor
  · rintro ⟨z, hz', rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hz'
    refine ⟨signedLog c x, ⟨x, hx, rfl⟩, signedLog c y, ⟨y, hy, rfl⟩, ?_⟩
    rw [signedLog_mul (ne_of_mem_of_not_mem hx hz) (ne_of_mem_of_not_mem hy hz) rfl rfl]
    apply Prod.ext
    · rfl
    · simp only [combine, signedLog]
      ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x * y, Finset.mul_mem_mul hx hy, ?_⟩
    rw [signedLog_mul (ne_of_mem_of_not_mem hx hz) (ne_of_mem_of_not_mem hy hz) rfl rfl]
    apply Prod.ext
    · rfl
    · simp only [combine, signedLog]
      ring

private theorem signedLog_div_image {A : Finset ℝ} {c : ℝ} (hz : 0 ∉ A) :
    (A / A).image (signedLog 0) =
      Finset.image₂ (combine (· - ·)) (A.image (signedLog c)) (A.image (signedLog c)) := by
  classical
  ext w
  simp only [Finset.mem_image, Finset.mem_image₂]
  constructor
  · rintro ⟨z, hz', rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_div.mp hz'
    refine ⟨signedLog c x, ⟨x, hx, rfl⟩, signedLog c y, ⟨y, hy, rfl⟩, ?_⟩
    rw [signedLog_div (ne_of_mem_of_not_mem hx hz) (ne_of_mem_of_not_mem hy hz) rfl rfl]
    apply Prod.ext
    · rfl
    · simp only [combine, signedLog]
      ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x / y, Finset.div_mem_div hx hy, ?_⟩
    rw [signedLog_div (ne_of_mem_of_not_mem hx hz) (ne_of_mem_of_not_mem hy hz) rfl rfl]
    apply Prod.ext
    · rfl
    · simp only [combine, signedLog]
      ring

private theorem image_mul_card {A : Finset ℝ} (c : ℝ) (hz : 0 ∉ A) :
    ((A * A).image (signedLog c)).card = (A * A).card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hx
  obtain ⟨u', hu', v', hv', rfl⟩ := Finset.mem_mul.mp hy
  exact signedLog_injOn c (mul_ne_zero (ne_of_mem_of_not_mem hu hz) (ne_of_mem_of_not_mem hv hz))
    (mul_ne_zero (ne_of_mem_of_not_mem hu' hz) (ne_of_mem_of_not_mem hv' hz)) he

private theorem image_div_card {A : Finset ℝ} (c : ℝ) (hz : 0 ∉ A) :
    ((A / A).image (signedLog c)).card = (A / A).card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_div.mp hx
  obtain ⟨u', hu', v', hv', rfl⟩ := Finset.mem_div.mp hy
  exact signedLog_injOn c (div_ne_zero (ne_of_mem_of_not_mem hu hz) (ne_of_mem_of_not_mem hv hz))
    (div_ne_zero (ne_of_mem_of_not_mem hu' hz) (ne_of_mem_of_not_mem hv' hz)) he

private noncomputable abbrev threeLogs (a s : ℝ) : Finset ℝ := {0, a, s}

private noncomputable abbrev twoLogs (t d : ℝ) : Finset ℝ := {t, t + d}

private noncomputable def logShape (a s t d : ℝ) : Finset (Bool × ℝ) :=
  tagged false (threeLogs a s) ∪ tagged true (twoLogs t d)

private theorem add_threeLogs (a s : ℝ) :
    Finset.image₂ (· + ·) (threeLogs a s) (threeLogs a s) = positiveSums a s := by
  classical
  ext x
  simp only [threeLogs, positiveSums, Finset.image₂_insert_left, Finset.image₂_singleton_left,
    Finset.image_insert, Finset.image_singleton, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  grind

private theorem add_twoLogs (t d : ℝ) :
    Finset.image₂ (· + ·) (twoLogs t d) (twoLogs t d) = negativeSums (2 * t) d := by
  classical
  ext x
  simp only [twoLogs, negativeSums, Finset.image₂_insert_left, Finset.image₂_singleton_left,
    Finset.image_insert, Finset.image_singleton, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  grind

private theorem sum_crossLogs (a s t d : ℝ) :
    Finset.image₂ (· + ·) (threeLogs a s) (twoLogs t d) =
      (cross a s d).image (· + (t + d)) := by
  classical
  ext x
  simp only [threeLogs, twoLogs, cross, Finset.image₂_insert_left, Finset.image₂_singleton_left,
    Finset.image_insert, Finset.image_singleton, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton]
  grind

private theorem even_diffLogs (a s t d : ℝ) :
    Finset.image₂ (· - ·) (threeLogs a s) (threeLogs a s) ∪
      Finset.image₂ (· - ·) (twoLogs t d) (twoLogs t d) = positiveDiffs a s d := by
  classical
  ext x
  simp only [threeLogs, twoLogs, positiveDiffs, Finset.image₂_insert_left,
    Finset.image₂_singleton_left, Finset.image_insert, Finset.image_singleton,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  grind

private theorem odd_diffLogs (a s t d : ℝ) :
    Finset.image₂ (· - ·) (threeLogs a s) (twoLogs t d) ∪
      Finset.image₂ (· - ·) (twoLogs t d) (threeLogs a s) =
      (cross a s d ∪ mirror (2 * t) (cross a s d)).image (· + (-t)) := by
  classical
  ext x
  simp only [threeLogs, twoLogs, mirror, cross, Finset.image_union,
    Finset.image₂_insert_left, Finset.image₂_singleton_left, Finset.image_insert,
    Finset.image_singleton, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  grind

private theorem card_logShape_mul (a s t d : ℝ) :
    (Finset.image₂ (combine (· + ·)) (logShape a s t d) (logShape a s t d)).card =
      (positiveSums a s ∪ negativeSums (2 * t) d).card + (cross a s d).card := by
  classical
  have hrev : Finset.image₂ (· + ·) (twoLogs t d) (threeLogs a s) =
      Finset.image₂ (· + ·) (threeLogs a s) (twoLogs t d) := by
    ext x
    simp only [Finset.mem_image₂]
    exact ⟨fun ⟨u, hu, v, hv, he⟩ => ⟨v, hv, u, hu, (add_comm _ _).trans he⟩,
      fun ⟨u, hu, v, hv, he⟩ => ⟨v, hv, u, hu, (add_comm _ _).trans he⟩⟩
  simp only [logShape, Finset.image₂_union_left, Finset.image₂_union_right, combine_tagged]
  rw [add_threeLogs, add_twoLogs, hrev, sum_crossLogs]
  have he : tagged false (positiveSums a s) ∪
      tagged true ((cross a s d).image (· + (t + d))) ∪
      (tagged true ((cross a s d).image (· + (t + d))) ∪
        tagged false (negativeSums (2 * t) d)) =
      tagged false (positiveSums a s ∪ negativeSums (2 * t) d) ∪
        tagged true ((cross a s d).image (· + (t + d))) := by
    ext x
    simp only [mem_tagged, Finset.mem_union]
    tauto
  change ((tagged false (positiveSums a s) ∪ tagged true ((cross a s d).image (· + (t + d)))) ∪
    (tagged true ((cross a s d).image (· + (t + d))) ∪
      tagged false (negativeSums (2 * t) d))).card = _
  rw [he, card_tagged_union, card_translate]

private theorem card_logShape_div (a s t d : ℝ) :
    (Finset.image₂ (combine (· - ·)) (logShape a s t d) (logShape a s t d)).card =
      (positiveDiffs a s d).card + (cross a s d ∪ mirror (2 * t) (cross a s d)).card := by
  classical
  let P := Finset.image₂ (· - ·) (threeLogs a s) (threeLogs a s)
  let S := Finset.image₂ (· - ·) (twoLogs t d) (twoLogs t d)
  let Q := Finset.image₂ (· - ·) (threeLogs a s) (twoLogs t d)
  let T := Finset.image₂ (· - ·) (twoLogs t d) (threeLogs a s)
  have he : (tagged false P ∪ tagged true T) ∪ (tagged true Q ∪ tagged false S) =
      tagged false (P ∪ S) ∪ tagged true (Q ∪ T) := by
    ext x
    simp only [mem_tagged, Finset.mem_union]
    tauto
  simp only [logShape, Finset.image₂_union_left, Finset.image₂_union_right, combine_tagged]
  change ((tagged false P ∪ tagged true T) ∪ (tagged true Q ∪ tagged false S)).card = _
  rw [he, card_tagged_union]
  change (Finset.image₂ (· - ·) (threeLogs a s) (threeLogs a s) ∪
      Finset.image₂ (· - ·) (twoLogs t d) (twoLogs t d)).card +
    (Finset.image₂ (· - ·) (threeLogs a s) (twoLogs t d) ∪
      Finset.image₂ (· - ·) (twoLogs t d) (threeLogs a s)).card = _
  rw [even_diffLogs, odd_diffLogs, card_translate]

private theorem ordered_triple {S : Finset ℝ} (h : S.card = 3) :
    ∃ a b c, S = {a, b, c} ∧ a < b ∧ b < c := by
  classical
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image id (Finset.card_pos.mp (by omega))
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.mp
    (show (S.erase c).card = 2 by rw [Finset.card_erase_of_mem hc, h])
  have hx : x ∈ S.erase c := by simp [hS]
  have hy : y ∈ S.erase c := by simp [hS]
  have hxc : x < c := lt_of_le_of_ne (hmax x (Finset.mem_of_mem_erase hx))
    (Finset.ne_of_mem_erase hx)
  have hyc : y < c := lt_of_le_of_ne (hmax y (Finset.mem_of_mem_erase hy))
    (Finset.ne_of_mem_erase hy)
  have hxyz : S = {x, y, c} := by
    rw [← Finset.insert_erase hc, hS]
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x, y, c, hxyz, hlt, hyc⟩
  · refine ⟨y, x, c, hxyz.trans ?_, hgt, hxc⟩
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

private theorem ordered_negative_pair {S : Finset ℝ} (hc : S.card = 2)
    (hn : ∀ x ∈ S, x < 0) : ∃ x y, S = {x, y} ∧ Real.log x < Real.log y := by
  classical
  obtain ⟨x, y, hne, hS⟩ := Finset.card_eq_two.mp hc
  have hx := hn x (by simp [hS])
  have hy := hn y (by simp [hS])
  have hlog : Real.log x ≠ Real.log y := by
    intro he
    apply hne
    apply signedLog_injOn 0 hx.ne hy.ne
    simp [signedLog, hx, hy, he]
  rcases lt_or_gt_of_ne hlog with h | h
  · exact ⟨x, y, hS, h⟩
  · exact ⟨y, x, hS.trans (Finset.pair_comm x y), h⟩

/-- **Five-element sets with two negative elements are not MPTQ sets.** If $A$ is a set of five
real numbers exactly two of which are negative, then $A$ is not an MPTQ set.

The source assumes the elements are nonzero; this is not needed, since a set containing $0$ is
never an MPTQ set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Lemma 5 (`integers-2024-A96-lem-5`). -/
public theorem not_isMPTQSet_of_card_five_two_neg {A : Finset ℝ} (hcard : A.card = 5)
    (hneg : (A.filter (· < 0)).card = 2) : ¬ IsMPTQSet A := by
  classical
  intro hm
  have hz : (0 : ℝ) ∉ A := hm.1
  let S := A.filter (0 < ·)
  let T := A.filter (· < 0)
  have hn (x : ℝ) (hx : x ∈ A) : ¬x < 0 ↔ 0 < x := by
    have hne := ne_of_mem_of_not_mem hx hz
    exact ⟨fun ht => lt_of_le_of_ne (le_of_not_gt ht) hne.symm, fun ht => ht.not_gt⟩
  have hScompl : A.filter (fun x => ¬ x < 0) = S := by
    ext x
    simp only [S, Finset.mem_filter]
    constructor <;> rintro ⟨hx, h⟩
    · exact ⟨hx, (hn x hx).mp h⟩
    · exact ⟨hx, (hn x hx).mpr h⟩
  have hc := Finset.card_filter_add_card_filter_not (s := A) (p := (· < 0))
  have hcS : S.card = 3 := by
    rw [hScompl, hneg, hcard] at hc
    omega
  have hA : S ∪ T = A := by
    rw [← hScompl]
    simpa [T, Finset.union_comm] using (Finset.filter_union_filter_not_eq (s := A) (p := (· < 0)))
  obtain ⟨p, q, r, hS, hpq, hqr⟩ := ordered_triple hcS
  have hcT : T.card = 2 := hneg
  obtain ⟨x, y, hT, hxy⟩ := ordered_negative_pair hcT
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hp : 0 < p := (Finset.mem_filter.mp (show p ∈ S by simp [hS])).2
  have hx : x < 0 := (Finset.mem_filter.mp (show x ∈ T by simp [hT])).2
  have hy : y < 0 := (Finset.mem_filter.mp (show y ∈ T by simp [hT])).2
  let c := Real.log p
  let a := Real.log q - c
  let s := Real.log r - c
  let t := Real.log x - c
  let d := Real.log y - Real.log x
  have hcv : Real.log p - c = 0 := sub_self _
  have hqv : Real.log q - c = a := rfl
  have hrv : Real.log r - c = s := rfl
  have hxv : Real.log x - c = t := rfl
  have hyv : Real.log y - c = t + d := by dsimp [t, d]; ring
  have hq : 0 < q := hp.trans hpq
  have hr : 0 < r := hq.trans hqr
  have hcode : A.image (signedLog c) = logShape a s t d := by
    rw [← hA, Finset.image_union, hS, hT]
    simp [logShape, tagged, threeLogs, twoLogs, signedLog, hp.not_gt, hq.not_gt, hr.not_gt,
      hx, hy, hcv, hqv, hrv, hxv, hyv]
  have ha : 0 < a := sub_pos.mpr (Real.log_lt_log hp hpq)
  have has : a < s := sub_lt_sub_right (Real.log_lt_log hq hqr) _
  have hd : 0 < d := sub_pos.mpr hxy
  have hmul := image_mul_card (c + c) hz
  have hdiv := image_div_card 0 hz
  rw [signedLog_mul_image (c := c) hz, hcode, card_logShape_mul] at hmul
  rw [signedLog_div_image (c := c) hz, hcode, card_logShape_div] at hdiv
  have hbound := additive_count_bound (h := 2 * t) ha has hd
  rw [hmul, hdiv] at hbound
  exact (not_lt_of_ge hbound) hm.2

end MetaMathlibExt
