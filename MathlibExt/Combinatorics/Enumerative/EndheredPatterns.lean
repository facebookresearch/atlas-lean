/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.LinearChordBubbles
public import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max

/-!
# Endhered patterns in perfect matchings

Two disjoint blocks of consecutive vertices carry a pattern if every vertex of the first
block is matched to the prescribed vertex of the second. Positions need not be maximal:
overlapping occurrences count separately.

Source: C. Biane, G. Hampikian, S. Kirgizov and K. Nurligareev, *Endhered patterns in
matchings and RNA*, §2, Definition 2.1.
-/

@[expose] public section

namespace MetaMathlibExt.Endhered

/-- Perfect matchings on the linearly ordered vertices `0, …, 2*n-1`. -/
abbrev Matching (n : ℕ) := {σ : Fin (2 * n) → Fin (2 * n) // IsLinearChordDiagram n σ}

instance (n : ℕ) : Nonempty (Matching n) :=
  ⟨⟨Fin.rev, fun i ↦ ⟨fun h ↦ by
    have he := congrArg Fin.val h
    change 2 * n - (i.val + 1) = i.val at he
    have := i.isLt
    omega, Fin.rev_rev i⟩⟩⟩

/-- The pattern `π` occurs with left block starting at `i` and right block starting at `j`.
Its permutation lists the left partners in right-block order, so left offset `t` is joined
to right offset `π.symm t`. The two blocks may abut. By convention an empty pattern occurs
at no position. -/
def OccursAt {n p : ℕ} (M : Matching n) (π : Equiv.Perm (Fin p)) (i j : Fin (2 * n)) : Prop :=
  0 < p ∧ ∃ h : i.val + p ≤ j.val, j.val + p ≤ 2 * n ∧
    ∀ t : Fin p, (M.val ⟨i.val + t.val, by have := t.isLt; omega⟩).val = j.val + (π.symm t).val

instance {n p : ℕ} (M : Matching n) (π : Equiv.Perm (Fin p)) (i j : Fin (2 * n)) :
    Decidable (OccursAt M π i j) := by
  unfold OccursAt
  infer_instance

/-- The left block of an occurrence determines the position of its right block. -/
theorem rightStart_unique {n p : ℕ} {M : Matching n} {π : Equiv.Perm (Fin p)}
    {i j j' : Fin (2 * n)} (h : OccursAt M π i j) (h' : OccursAt M π i j') : j = j' := by
  obtain ⟨hp, _, _, e⟩ := h
  obtain ⟨_, _, _, e'⟩ := h'
  exact Fin.ext (Nat.add_right_cancel ((e ⟨0, hp⟩).symm.trans (e' ⟨0, hp⟩)))

/-- Number of occurrences of `π`, counting the left starts at which it occurs. In particular,
the empty pattern has count zero. -/
def occurrences {n p : ℕ} (M : Matching n) (π : Equiv.Perm (Fin p)) : ℕ :=
  (Finset.univ.filter fun i ↦ ∃ j, OccursAt M π i j).card

/-- Number of size-`n` matchings having exactly `k` occurrences of `π`. Comparing in `ℤ`
extends the counts by zero to negative indices. -/
def count (n : ℕ) {p : ℕ} (π : Equiv.Perm (Fin p)) (k : ℤ) : ℕ :=
  (Finset.univ.filter fun M : Matching n ↦ (occurrences M π : ℤ) = k).card

/-- Number of matchings with `k` occurrences of `π` and `m` occurrences of `τ`. -/
def jointCount (n : ℕ) {p : ℕ} (π τ : Equiv.Perm (Fin p)) (k m : ℕ) : ℕ :=
  (Finset.univ.filter fun M : Matching n ↦ occurrences M π = k ∧ occurrences M τ = m).card

/-- Negative occurrence indices have empty fibers. -/
theorem count_of_neg {n p : ℕ} (π : Equiv.Perm (Fin p)) {k : ℤ} (hk : k < 0) :
    count n π k = 0 := by
  simp [count, show ∀ a : ℕ, (a : ℤ) ≠ k by omega]

-- An occurrence uses the left endpoint of a chord at every position of its first block.
private theorem leftEndpoint {n p : ℕ} {M : Matching n} {π : Equiv.Perm (Fin p)}
    {i j : Fin (2 * n)} (h : OccursAt M π i j) (t : Fin p) :
    ∃ v : Fin (2 * n), v.val = i.val + t.val ∧ v < M.val v := by
  obtain ⟨_, hij, _, pair⟩ := h
  refine ⟨⟨i.val + t.val, by have := t.isLt; omega⟩, rfl, ?_⟩
  change i.val + t.val < (M.val _).val
  rw [pair t]
  have := t.isLt
  omega

/-- Any pattern of length at least two has at most `n - 1` occurrences in a nonempty matching:
its start must be a left endpoint, but it cannot be the last left endpoint. -/
theorem occurrences_lt_size {n p : ℕ} (M : Matching n) (π : Equiv.Perm (Fin p))
    (hn : 0 < n) (hp : 2 ≤ p) : occurrences M π < n := by
  let L := Finset.univ.filter fun i ↦ i < M.val i
  let R := Finset.univ.filter fun i ↦ ¬i < M.val i
  have hLR : L.card = R.card := by
    apply Finset.card_nbij' M.val M.val
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [(M.property i).2] using
        (not_lt.mpr (le_of_lt h) : ¬M.val i < i)⟩
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [(M.property i).2] using
        (lt_of_le_of_ne (le_of_not_gt h) (M.property i).1 : M.val i < i)⟩
    · exact fun i _ ↦ (M.property i).2
    · exact fun i _ ↦ (M.property i).2
  have hcard : L.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ i < M.val i)
    change L.card + R.card = Finset.univ.card at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hL : L.Nonempty := Finset.card_pos.mp (by omega)
  let S := Finset.univ.filter fun i ↦ ∃ j, OccursAt M π i j
  have hsub : S ⊆ L := by
    intro i hi
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨v, hv, hleft⟩ := leftEndpoint hj ⟨0, by omega⟩
    have he : v = i := Fin.ext (by simpa using hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hleft⟩
  have hproper : ¬L ⊆ S := by
    intro h
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp (h (L.max'_mem hL))).2
    obtain ⟨v, hv, hleft⟩ := leftEndpoint hj ⟨1, by omega⟩
    have hle := L.le_max' v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft⟩)
    change v.val ≤ (L.max' hL).val at hle
    change v.val = (L.max' hL).val + 1 at hv
    omega
  calc
    S.card < L.card := Finset.card_lt_card (show S ⊂ L from ⟨hsub, hproper⟩)
    _ = n := hcard

/-- The upper zero boundary of the counting array for patterns of length at least two. -/
theorem count_of_size_le {n p : ℕ} (π : Equiv.Perm (Fin p)) (hn : 0 < n) (hp : 2 ≤ p)
    {k : ℤ} (hk : (n : ℤ) ≤ k) : count n π k = 0 := by
  have hne (M : Matching n) : (occurrences M π : ℤ) ≠ k := by
    have := occurrences_lt_size M π hn hp
    omega
  simp [count, hne]

end MetaMathlibExt.Endhered
