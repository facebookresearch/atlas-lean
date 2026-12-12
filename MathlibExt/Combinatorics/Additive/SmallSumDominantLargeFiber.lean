/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Small real sets with a sum having at least six representations

If six or seven reals have a sum with at least six ordered representations, all but at most one
point form a set symmetric under reflection. The symmetric set has equally many sums and
differences. For the extra point `x`, either a new difference accounts for the potential extra
sum `x + x`, or every `x - s` is already a difference of the symmetric set and `x + x` is already
one of its sums. The last implication is proved by a finite case split according to the position
of `x` among the six ordered real numbers, followed by linear arithmetic on the membership
witnesses.
-/

open scoped Pointwise

namespace AdditiveCombinatorics.SmallSumDominantSets

/-- A finite set symmetric about `c` has no more sums than differences. -/
private theorem card_add_le_card_sub_of_symm {α : Type*} [AddCommGroup α] [DecidableEq α]
    (A : Finset α) (c : α) (h : ∀ x ∈ A, c - x ∈ A) :
    (A + A).card ≤ (A - A).card := by
  have hsub : A + A ⊆ {c} + (A - A) := by
    intro z hz
    rw [Finset.mem_add] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have hmem : x - (c - y) ∈ A - A := Finset.sub_mem_sub hx (h y hy)
    rw [Finset.mem_add]
    exact ⟨c, by simp, x - (c - y), hmem, by abel⟩
  calc (A + A).card ≤ ({c} + (A - A)).card := Finset.card_le_card hsub
    _ = (A - A).card := Finset.card_singleton_add c (A - A)

/-- Adding one point `x` to a set `S` symmetric about `c` gives a set with no more sums than
differences, provided `x - S ⊆ S - S` forces `x + x ∈ S + S`. -/
private theorem card_add_le_card_sub_insert_of_symm {α : Type*} [AddCommGroup α] [DecidableEq α]
    (S : Finset α) (c x : α) (hS : ∀ a ∈ S, c - a ∈ S)
    (hkey : (∀ a ∈ S, x - a ∈ S - S) → x + x ∈ S + S) :
    (insert x S + insert x S).card ≤ (insert x S - insert x S).card := by
  set D : Finset α := (S - S) ∪ S.image (x - ·) with hDdef
  have hsub : insert x S + insert x S ⊆ insert (x + x) (D.image (c + ·)) := by
    intro z hz
    obtain ⟨a, ha, b, hb, hz⟩ := Finset.mem_add.mp hz
    subst hz
    rw [Finset.mem_insert] at ha hb
    rw [Finset.mem_insert, Finset.mem_image]
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left
      rw [ha, hb]
    · right
      refine ⟨x - (c - b),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c - b, hS b hb, rfl⟩), ?_⟩
      rw [ha]
      abel
    · right
      refine ⟨x - (c - a),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c - a, hS a ha, rfl⟩), ?_⟩
      rw [hb]
      abel
    · right
      exact ⟨a - (c - b), Finset.mem_union_left _ (Finset.sub_mem_sub ha (hS b hb)), by abel⟩
  have hD : D ⊆ insert x S - insert x S := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hd
      exact Finset.sub_mem_sub (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.sub_mem_sub (Finset.mem_insert_self x S) (Finset.mem_insert_of_mem ha)
  by_cases h2 : x + x ∈ S + S
  · have hsub' : insert x S + insert x S ⊆ D.image (c + ·) := by
      intro z hz
      rcases Finset.mem_insert.mp (hsub hz) with h | h
      · rw [h]
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp h2
        refine Finset.mem_image.mpr
          ⟨a - (c - b), Finset.mem_union_left _ (Finset.sub_mem_sub ha (hS b hb)), ?_⟩
        rw [← hab]
        abel
      · exact h
    calc (insert x S + insert x S).card ≤ (D.image (c + ·)).card := Finset.card_le_card hsub'
      _ ≤ D.card := Finset.card_image_le
      _ ≤ (insert x S - insert x S).card := Finset.card_le_card hD
  · obtain ⟨s, hs, hns⟩ : ∃ a ∈ S, x - a ∉ S - S := by
      by_contra hcon
      exact h2 (hkey fun a ha => by_contra fun hn => hcon ⟨a, ha, hn⟩)
    have hnot : s - x ∉ D := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hm | hm
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_sub.mp hm
        refine hns (Finset.mem_sub.mpr ⟨b, hb, a, ha, ?_⟩)
        rw [← neg_sub, hab, neg_sub]
      · obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hm
        refine h2 (Finset.mem_add.mpr ⟨s, hs, a, ha, ?_⟩)
        calc s + a = (s - x) + x + a := by abel
          _ = (x - a) + x + a := by rw [hax]
          _ = x + x := by abel
    have hins : insert (s - x) D ⊆ insert x S - insert x S := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Finset.sub_mem_sub (Finset.mem_insert_of_mem hs) (Finset.mem_insert_self x S)
      · exact hD hd
    calc (insert x S + insert x S).card
        ≤ (insert (x + x) (D.image (c + ·))).card := Finset.card_le_card hsub
      _ ≤ (D.image (c + ·)).card + 1 := Finset.card_insert_le _ _
      _ ≤ D.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (insert (s - x) D).card := (Finset.card_insert_of_notMem hnot).symm
      _ ≤ (insert x S - insert x S).card := Finset.card_le_card hins

/-! ### The case tree for six symmetric reals (generated by `gen_tree.py`) -/

/-- Membership in `S - S` for `S = {s0, …, s5}`, as an explicit disjunction over the
36 ordered pairs. -/
private theorem eq_sub_of_mem_sub_six {s0 s1 s2 s3 s4 s5 y : ℝ}
    (hy : y ∈ ({s0, s1, s2, s3, s4, s5} : Finset ℝ) - {s0, s1, s2, s3, s4, s5}) :
    y = s0 - s0 ∨ y = s0 - s1 ∨ y = s0 - s2 ∨ y = s0 - s3 ∨ y = s0 - s4 ∨ y = s0 - s5 ∨
      y = s1 - s0 ∨ y = s1 - s1 ∨ y = s1 - s2 ∨ y = s1 - s3 ∨ y = s1 - s4 ∨ y = s1 - s5 ∨
      y = s2 - s0 ∨ y = s2 - s1 ∨ y = s2 - s2 ∨ y = s2 - s3 ∨ y = s2 - s4 ∨ y = s2 - s5 ∨
      y = s3 - s0 ∨ y = s3 - s1 ∨ y = s3 - s2 ∨ y = s3 - s3 ∨ y = s3 - s4 ∨ y = s3 - s5 ∨
      y = s4 - s0 ∨ y = s4 - s1 ∨ y = s4 - s2 ∨ y = s4 - s3 ∨ y = s4 - s4 ∨ y = s4 - s5 ∨
      y = s5 - s0 ∨ y = s5 - s1 ∨ y = s5 - s2 ∨ y = s5 - s3 ∨ y = s5 - s4 ∨ y = s5 - s5 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem add_self_mem_add_six_pos0
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hhi : x < s0)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s5 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (exfalso; linarith)

private theorem add_self_mem_add_six_pos1
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s0 < x) (_hhi : x < s1)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s5 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (exfalso; linarith)

private theorem add_self_mem_add_six_pos2_14
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s1 < x) (_hhi : x < s2) (_hb : x - s5 = s1 - s4)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s2 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · exact Finset.mem_add.mpr ⟨s1, by simp, s2, by simp, by linarith⟩
  · rcases eq_sub_of_mem_sub_six (hx s4 (by simp)) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals try (exfalso; linarith)
    · exact Finset.mem_add.mpr ⟨s1, by simp, s3, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s0, by simp, s3, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s0, by simp, s3, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s1, by simp, s3, by simp, by linarith⟩
  · exact Finset.mem_add.mpr ⟨s1, by simp, s2, by simp, by linarith⟩

private theorem add_self_mem_add_six_pos2
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s1 < x) (_hhi : x < s2)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s5 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · exact add_self_mem_add_six_pos2_14 s0 s1 s2 s3 s4 s5 x
      _h01 _h12 _h23 _h34 _h45 _hc1 _hc2 _ rfl _hlo _hhi h hx

private theorem add_self_mem_add_six_pos3_31
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s2 < x) (_hhi : x < s3) (_hb : x - s0 = s3 - s1)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s5 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · exact Finset.mem_add.mpr ⟨s0, by simp, s5, by simp, by linarith⟩
  · exact Finset.mem_add.mpr ⟨s1, by simp, s3, by simp, by linarith⟩
  · exact Finset.mem_add.mpr ⟨s2, by simp, s4, by simp, by linarith⟩
  · exact Finset.mem_add.mpr ⟨s0, by simp, s5, by simp, by linarith⟩

private theorem add_self_mem_add_six_pos3_32
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s2 < x) (_hhi : x < s3) (_hb : x - s0 = s3 - s2)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s4 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · exact Finset.mem_add.mpr ⟨s0, by simp, s4, by simp, by linarith⟩

private theorem add_self_mem_add_six_pos3_41
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s2 < x) (_hhi : x < s3) (_hb : x - s0 = s4 - s1)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s3 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · rcases eq_sub_of_mem_sub_six (hx s5 (by simp)) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals try (exfalso; linarith)
    · exact Finset.mem_add.mpr ⟨s2, by simp, s4, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s0, by simp, s5, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s1, by simp, s5, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s2, by simp, s4, by simp, by linarith⟩
  · rcases eq_sub_of_mem_sub_six (hx s5 (by simp)) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals try (exfalso; linarith)
    · exact Finset.mem_add.mpr ⟨s2, by simp, s4, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s0, by simp, s5, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s1, by simp, s5, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s2, by simp, s4, by simp, by linarith⟩

private theorem add_self_mem_add_six_pos3_42
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s2 < x) (_hhi : x < s3) (_hb : x - s0 = s4 - s2)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s5 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · exact Finset.mem_add.mpr ⟨s0, by simp, s5, by simp, by linarith⟩
  · exact Finset.mem_add.mpr ⟨s1, by simp, s3, by simp, by linarith⟩
  · exact Finset.mem_add.mpr ⟨s2, by simp, s4, by simp, by linarith⟩
  · exact Finset.mem_add.mpr ⟨s0, by simp, s5, by simp, by linarith⟩

private theorem add_self_mem_add_six_pos3
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s2 < x) (_hhi : x < s3)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s0 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · exact add_self_mem_add_six_pos3_31 s0 s1 s2 s3 s4 s5 x
      _h01 _h12 _h23 _h34 _h45 _hc1 _hc2 _ rfl _hlo _hhi h hx
  · exact add_self_mem_add_six_pos3_32 s0 s1 s2 s3 s4 s5 x
      _h01 _h12 _h23 _h34 _h45 _hc1 _hc2 _ rfl _hlo _hhi h hx
  · exact add_self_mem_add_six_pos3_41 s0 s1 s2 s3 s4 s5 x
      _h01 _h12 _h23 _h34 _h45 _hc1 _hc2 _ rfl _hlo _hhi h hx
  · exact add_self_mem_add_six_pos3_42 s0 s1 s2 s3 s4 s5 x
      _h01 _h12 _h23 _h34 _h45 _hc1 _hc2 _ rfl _hlo _hhi h hx

private theorem add_self_mem_add_six_pos4_41
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s3 < x) (_hhi : x < s4) (_hb : x - s0 = s4 - s1)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s3 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · exact Finset.mem_add.mpr ⟨s3, by simp, s4, by simp, by linarith⟩
  · rcases eq_sub_of_mem_sub_six (hx s1 (by simp)) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals try (exfalso; linarith)
    · exact Finset.mem_add.mpr ⟨s2, by simp, s4, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s2, by simp, s5, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s2, by simp, s5, by simp, by linarith⟩
    · exact Finset.mem_add.mpr ⟨s2, by simp, s4, by simp, by linarith⟩
  · exact Finset.mem_add.mpr ⟨s3, by simp, s4, by simp, by linarith⟩

private theorem add_self_mem_add_six_pos4
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s3 < x) (_hhi : x < s4)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s0 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals try (exfalso; linarith)
  · exact add_self_mem_add_six_pos4_41 s0 s1 s2 s3 s4 s5 x
      _h01 _h12 _h23 _h34 _h45 _hc1 _hc2 _ rfl _hlo _hhi h hx

private theorem add_self_mem_add_six_pos5
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s4 < x) (_hhi : x < s5)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s0 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (exfalso; linarith)

private theorem add_self_mem_add_six_pos6
    (s0 s1 s2 s3 s4 s5 x : ℝ) (_h01 : s0 < s1) (_h12 : s1 < s2) (_h23 : s2 < s3)
    (_h34 : s3 < s4) (_h45 : s4 < s5) (_hc1 : s1 + s4 = s0 + s5) (_hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5})
    (_hlo : s5 < x)
    (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  subst hS
  rcases eq_sub_of_mem_sub_six (hx s0 (by simp)) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals (exfalso; linarith)

/-- Six reals `s0 < ⋯ < s5` with `s0 + s5 = s1 + s4 = s2 + s3`: if `x - S ⊆ S - S` then
`x + x ∈ S + S`. -/
private theorem add_self_mem_add_of_sub_subset_six (s0 s1 s2 s3 s4 s5 x : ℝ) (h01 : s0 < s1)
    (h12 : s1 < s2) (h23 : s2 < s3) (h34 : s3 < s4) (h45 : s4 < s5)
    (hc1 : s1 + s4 = s0 + s5) (hc2 : s2 + s3 = s0 + s5)
    (S : Finset ℝ) (hS : S = {s0, s1, s2, s3, s4, s5}) (hx : ∀ a ∈ S, x - a ∈ S - S) :
    x + x ∈ S + S := by
  have hdiag : ∀ t ∈ S, x = t → x + x ∈ S + S := fun t ht h =>
    Finset.mem_add.mpr ⟨t, ht, t, ht, by rw [h]⟩
  rcases lt_trichotomy x s0 with hp0 | hp0 | hp0
  · exact add_self_mem_add_six_pos0 s0 s1 s2 s3 s4 s5 x h01 h12 h23 h34 h45 hc1 hc2 S hS hp0 hx
  · exact hdiag s0 (by simp [hS]) hp0
  rcases lt_trichotomy x s1 with hp1 | hp1 | hp1
  · exact add_self_mem_add_six_pos1 s0 s1 s2 s3 s4 s5 x h01 h12 h23 h34 h45 hc1 hc2 S hS hp0
      hp1 hx
  · exact hdiag s1 (by simp [hS]) hp1
  rcases lt_trichotomy x s2 with hp2 | hp2 | hp2
  · exact add_self_mem_add_six_pos2 s0 s1 s2 s3 s4 s5 x h01 h12 h23 h34 h45 hc1 hc2 S hS hp1
      hp2 hx
  · exact hdiag s2 (by simp [hS]) hp2
  rcases lt_trichotomy x s3 with hp3 | hp3 | hp3
  · exact add_self_mem_add_six_pos3 s0 s1 s2 s3 s4 s5 x h01 h12 h23 h34 h45 hc1 hc2 S hS hp2
      hp3 hx
  · exact hdiag s3 (by simp [hS]) hp3
  rcases lt_trichotomy x s4 with hp4 | hp4 | hp4
  · exact add_self_mem_add_six_pos4 s0 s1 s2 s3 s4 s5 x h01 h12 h23 h34 h45 hc1 hc2 S hS hp3
      hp4 hx
  · exact hdiag s4 (by simp [hS]) hp4
  rcases lt_trichotomy x s5 with hp5 | hp5 | hp5
  · exact add_self_mem_add_six_pos5 s0 s1 s2 s3 s4 s5 x h01 h12 h23 h34 h45 hc1 hc2 S hS hp4
      hp5 hx
  · exact hdiag s5 (by simp [hS]) hp5
  · exact add_self_mem_add_six_pos6 s0 s1 s2 s3 s4 s5 x h01 h12 h23 h34 h45 hc1 hc2 S hS hp5 hx

/-- A six-element set of reals, listed in increasing order. -/
private theorem exists_sorted_of_card_eq_six (A : Finset ℝ) (h : A.card = 6) :
    ∃ a b c d e f : ℝ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ A = {a, b, c, d, e, f} := by
  let g := A.orderEmbOfFin h
  refine ⟨g 0, g 1, g 2, g 3, g 4, g 5, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact g.strictMono (by decide)
  · exact g.strictMono (by decide)
  · exact g.strictMono (by decide)
  · exact g.strictMono (by decide)
  · exact g.strictMono (by decide)
  · have huniv : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
    have himg := Finset.image_orderEmbOfFin_univ A h
    rw [huniv, Finset.image_insert, Finset.image_insert, Finset.image_insert,
      Finset.image_insert, Finset.image_insert, Finset.image_singleton] at himg
    rw [← himg]

/-- For a six-element set `S` of reals symmetric about `c`, `x - S ⊆ S - S` forces
`x + x ∈ S + S`. -/
private theorem add_self_mem_add_of_card_eq_six (S : Finset ℝ) (hcard : S.card = 6) (c x : ℝ)
    (hS : ∀ a ∈ S, c - a ∈ S) (hx : ∀ a ∈ S, x - a ∈ S - S) : x + x ∈ S + S := by
  obtain ⟨s0, s1, s2, s3, s4, s5, h01, h12, h23, h34, h45, rfl⟩ :=
    exists_sorted_of_card_eq_six S hcard
  have m : ∀ a ∈ ({s0, s1, s2, s3, s4, s5} : Finset ℝ),
      c - a = s0 ∨ c - a = s1 ∨ c - a = s2 ∨ c - a = s3 ∨ c - a = s4 ∨ c - a = s5 := by
    intro a ha
    have := hS a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have e0 : c - s0 ≤ s5 := by rcases m s0 (by simp) with h | h | h | h | h | h <;> linarith
  have e5 : s0 ≤ c - s5 := by rcases m s5 (by simp) with h | h | h | h | h | h <;> linarith
  have e1 : c - s1 ≤ s4 := by rcases m s1 (by simp) with h | h | h | h | h | h <;> linarith
  have e4 : s1 ≤ c - s4 := by rcases m s4 (by simp) with h | h | h | h | h | h <;> linarith
  have e2 : c - s2 ≤ s3 := by rcases m s2 (by simp) with h | h | h | h | h | h <;> linarith
  have e3 : s2 ≤ c - s3 := by rcases m s3 (by simp) with h | h | h | h | h | h <;> linarith
  exact add_self_mem_add_of_sub_subset_six s0 s1 s2 s3 s4 s5 x h01 h12 h23 h34 h45
    (by linarith) (by linarith) _ rfl hx

/-- If a sum `s` of a set `A` of six or seven reals has at least six ordered representations
`s = a + b` with `a, b ∈ A`, then `A` has no more sums than differences. -/
public theorem card_add_le_card_sub_of_large_sum_fiber (A : Finset ℝ) (hA : A.card = 6 ∨ A.card = 7)
    (hfiber : ∃ s, 6 ≤ ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card) :
    (A + A).card ≤ (A - A).card := by
  obtain ⟨c, hc⟩ := hfiber
  set T := A.filter (fun a => c - a ∈ A) with hTdef
  have hTcard : ((A ×ˢ A).filter fun p => p.1 + p.2 = c).card = T.card := by
    refine Finset.card_nbij' Prod.fst (fun a => (a, c - a)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, hTdef] at hp ⊢
      refine ⟨hp.1.1, ?_⟩
      have : c - p.1 = p.2 := by rw [← hp.2]; abel
      rw [this]
      exact hp.1.2
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq, hTdef] at ha ⊢
      exact ⟨⟨ha.1, ha.2⟩, by abel⟩
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp
      have : c - p.1 = p.2 := by rw [← hp.2]; abel
      simp [this]
    · intro a _
      rfl
  have hc' : 6 ≤ T.card := hTcard ▸ hc
  have hTA : T ⊆ A := Finset.filter_subset _ _
  have hTsymm : ∀ a ∈ T, c - a ∈ T := by
    intro a ha
    rw [hTdef, Finset.mem_filter] at ha ⊢
    exact ⟨ha.2, by rw [sub_sub_cancel]; exact ha.1⟩
  by_cases hTeq : T = A
  · have := card_add_le_card_sub_of_symm T c hTsymm
    rwa [hTeq] at this
  · have hlt : T.card < A.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTA, hTeq⟩)
    have hT6 : T.card = 6 := by omega
    have hsd : (A \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hTA]; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
    have hAins : A = insert x T := by
      rw [← Finset.union_sdiff_of_subset hTA, hx, Finset.union_comm, Finset.insert_eq]
    rw [hAins]
    exact card_add_le_card_sub_insert_of_symm T c x hTsymm
      (add_self_mem_add_of_card_eq_six T hT6 c x hTsymm)

end AdditiveCombinatorics.SmallSumDominantSets
