/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Zip

/-!
# Positional certificates for simultaneous subsequences

A common subsequence can be certified by a list of pairs of original positions. Both
projections must strictly increase, and reading either projection must give the same
word. Repeated values in a word do not relax the strictness requirement.
-/

public section
namespace List

/-- **A sublist is exactly a reading at strictly increasing original indices.** This
uses `Sublist`, which permits skipping letters, not contiguous-substring inclusion.

Source: proved here using Mathlib's sorted finite range and list sublist operations. -/
theorem sublist_iff_index_read {α : Type*} (w x : List α) : w <+ x ↔
    ∃ I : List (Fin x.length), I.Pairwise (· < ·) ∧ I.map x.get = w := by
  have full : (finRange x.length).map x.get = x := by apply ext_getElem <;> simp
  have sorted := (sortedLT_finRange x.length).pairwise
  constructor
  · intro h; rw [← full] at h
    obtain ⟨I,sub,e⟩ := sublist_map_iff.mp h
    exact ⟨I,sorted.sublist sub,e.symm⟩
  · rintro ⟨I,inc,rfl⟩
    let J := (finRange x.length).filter (fun j => j ∈ I)
    have sub : J <+ finRange x.length := filter_sublist
    have eq : I = J := inc.eq_of_mem_iff (sorted.sublist sub) (by simp [J])
    calc I.map x.get <+ (finRange x.length).map x.get := (eq ▸ sub).map _
         _ = x := full

/-- **A simultaneous reading has strictly increasing positions in both inputs.** Two
words have `w` as a common sublist iff there is a paired original-position witness: both
projections are strictly increasing and both readings are exactly `w` in order.

Source: zipped index embeddings, proved here. -/
theorem common_sublist_iff_paired_read {α : Type*} (w x y : List α) :
    w <+ x ∧ w <+ y ↔ ∃ c : List (Fin x.length × Fin y.length),
    (c.map Prod.fst).Pairwise (· < ·) ∧ (c.map Prod.snd).Pairwise (· < ·) ∧
    (c.map Prod.fst).map x.get = w ∧ (c.map Prod.snd).map y.get = w := by
  constructor
  · rintro ⟨hx,hy⟩; obtain ⟨I,ix,wx⟩ := (sublist_iff_index_read ..).mp hx
    obtain ⟨J,iy,wy⟩ := (sublist_iff_index_read ..).mp hy
    have len : I.length = J.length := by simpa using congrArg length (wx.trans wy.symm)
    refine ⟨I.zip J,?_⟩; rw [map_fst_zip (by omega),map_snd_zip (by omega)]
    exact ⟨ix,iy,wx,wy⟩
  · rintro ⟨c,hx,hy,ex,ey⟩
    exact ⟨(sublist_iff_index_read ..).mpr ⟨_,hx,ex⟩,(sublist_iff_index_read ..).mpr ⟨_,hy,ey⟩⟩

end List
