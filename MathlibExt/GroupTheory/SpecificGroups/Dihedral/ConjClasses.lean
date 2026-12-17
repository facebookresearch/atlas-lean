/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
import Mathlib.Tactic.LinearCombination

/-!
# Conjugacy classes of dihedral groups

In the dihedral group $D_n$ of order $2n$, the conjugates of a rotation are itself and its
inverse, and the conjugates of a reflection $r^k s$ are the reflections $r^{k + 2t} s$. So
for odd $n$ all reflections form one class, while for even $n$ they form two classes, according
to the parity of the exponent of $r$.

## Main statements

* `DihedralGroup.range_conjClass_two_mul`: the conjugacy classes of $D_{2m}$ for every
  $m \ge 1$.
* `DihedralGroup.range_conjClass_two_mul_of_two_le`: the same for $m \ge 2$, as the source
  states it.
* `DihedralGroup.range_conjClass_two_mul_add_one`: the conjugacy classes of $D_{2m+1}$ for
  every $m$.
* `DihedralGroup.range_conjClass_two_mul_add_one_of_one_le`: the same for $m \ge 1$, as the
  source states it.

## Implementation notes

A conjugacy class is the finset `BurnsidePaqb.conjClass g`, so the set of all classes is the
range of `BurnsidePaqb.conjClass`. The statements use Mathlib's model of $D_n$, in which
`r k` is the rotation $r^k$ and the reflections are the elements `sr k`. A power $r^k s$ is
written `r 1 ^ k * sr i` for the reflection $s$ = `sr i`, and the statements hold for every
reflection $s$. The proofs compute conjugates with Mathlib's rules for multiplying rotations
and reflections.

## References

* [K. Conrad, *Dihedral groups* (§4, Theorem 4.1, pp. 7–8)][conrad2026dihedral]
-/

@[expose] public section

namespace DihedralGroup

open BurnsidePaqb

section Conjugates

variable {n : ℕ}

-- A conjugate of a rotation is the rotation or its inverse.
private theorem conj_r (c : DihedralGroup n) (k : ZMod n) :
    c * r k * c⁻¹ = r k ∨ c * r k * c⁻¹ = r (-k) := by
  rcases c with i | i
  · left; simp
  · right; simp

private theorem isConj_r_iff (g : DihedralGroup n) (k : ZMod n) :
    IsConj g (r k) ↔ g = r k ∨ g = r (-k) := by
  rw [isConj_comm, isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact conj_r c k
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨sr 0, by simp⟩

-- A conjugate of the reflection `sr k` is a reflection `sr (k + 2 * t)`.
private theorem conj_sr (c : DihedralGroup n) (k : ZMod n) :
    ∃ t : ZMod n, c * sr k * c⁻¹ = sr (k + 2 * t) := by
  rcases c with i | i
  · exact ⟨-i, by simp; ring⟩
  · exact ⟨i - k, by simp; ring⟩

private theorem isConj_sr_iff (g : DihedralGroup n) (k : ZMod n) :
    IsConj g (sr k) ↔ ∃ t : ZMod n, g = sr (k + 2 * t) := by
  rw [isConj_comm, isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact conj_sr c k
  · rintro ⟨t, rfl⟩
    exact ⟨r (-t), by simp; ring⟩

private theorem r_one_pow_mul_sr (k : ℕ) (i : ZMod n) :
    r 1 ^ k * sr i = sr (i - (k : ZMod n)) := by
  rw [r_one_pow, r_mul_sr]

private theorem r_one_zpow_neg (j : ℕ) :
    (r 1 : DihedralGroup n) ^ (-(j : ℤ)) = r (-(j : ZMod n)) := by
  rw [r_one_zpow]
  push_cast
  rfl

variable [NeZero n]

private theorem conjClass_eq_of_isConj {a b : DihedralGroup n} (h : IsConj a b) :
    conjClass a = conjClass b := by
  ext x
  simp only [mem_conjClass_iff]
  exact ⟨fun hx => hx.trans h, fun hx => hx.trans h.symm⟩

private theorem conjClass_r (k : ZMod n) : conjClass (r k) = {r k, r (-k)} := by
  ext x
  rw [mem_conjClass_iff, isConj_r_iff, Finset.mem_insert, Finset.mem_singleton]

private theorem conjClass_r_neg (k : ZMod n) : conjClass (r (-k)) = conjClass (r k) := by
  rw [conjClass_r, conjClass_r, neg_neg, Finset.pair_comm]

private theorem conjClass_one : conjClass (1 : DihedralGroup n) = {1} := by
  ext x
  rw [mem_conjClass_iff, isConj_one_left, Finset.mem_singleton]

private theorem conjClass_sr_add (k t : ZMod n) :
    conjClass (sr (k + 2 * t)) = conjClass (sr k) :=
  conjClass_eq_of_isConj ((isConj_sr_iff _ _).2 ⟨t, rfl⟩)

private theorem pair_eq_conjClass (j : ℕ) :
    ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup n)) = conjClass (r (j : ZMod n)) := by
  rw [conjClass_r, r_one_pow, r_one_zpow_neg]

end Conjugates

section Even

variable {m : ℕ}

private theorem two_mul_self_eq_zero : (2 * (m : ZMod (2 * m))) = 0 := by
  have : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self _
  push_cast at this
  exact this

variable [NeZero m]

-- Every even element `2 * t` of `ZMod (2 * m)` is `2 * j` for some `j < m`.
private theorem two_mul_eq_two_mul_mod (t : ZMod (2 * m)) :
    (2 * t : ZMod (2 * m)) = 2 * ((t.val % m : ℕ) : ZMod (2 * m)) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t]
  have h0 : ((2 * m * (t.val / m) : ℕ) : ZMod (2 * m)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Dvd.intro _ rfl
  have h1 : 2 * t.val = 2 * (t.val % m) + 2 * m * (t.val / m) := by
    have := Nat.mod_add_div t.val m
    nlinarith
  calc (2 * (t.val : ZMod (2 * m))) = ((2 * t.val : ℕ) : ZMod (2 * m)) := by push_cast; ring
    _ = ((2 * (t.val % m) : ℕ) : ZMod (2 * m)) + ((2 * m * (t.val / m) : ℕ) : ZMod (2 * m)) := by
        rw [h1]; push_cast; ring
    _ = _ := by rw [h0, add_zero]; push_cast; ring

private theorem conjClass_sr_eq_image (k : ZMod (2 * m)) :
    conjClass (sr k) =
      (Finset.range m).image (fun j : ℕ => sr (k - 2 * (j : ZMod (2 * m)))) := by
  ext x
  rw [mem_conjClass_iff, isConj_sr_iff, Finset.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(-t).val % m, Finset.mem_range.2 (Nat.mod_lt _ (NeZero.pos m)), ?_⟩
    rw [← two_mul_eq_two_mul_mod]
    ring_nf
  · rintro ⟨j, -, rfl⟩
    exact ⟨-j, by ring_nf⟩

-- Every rotation `r k` of `D_{2m}` is `1`, `r m`, or `r j` or `r (-j)` with `1 ≤ j < m`.
private theorem cover_r (k : ZMod (2 * m)) :
    k = 0 ∨ k = m ∨ ∃ j ∈ Set.Ico 1 m, k = (j : ZMod (2 * m)) ∨ k = -(j : ZMod (2 * m)) := by
  have hlt : k.val < 2 * m := ZMod.val_lt k
  have hk : ((k.val : ℕ) : ZMod (2 * m)) = k := ZMod.natCast_zmod_val k
  rcases Nat.lt_trichotomy k.val m with h | h | h
  · rcases Nat.eq_zero_or_pos k.val with h0 | h0
    · left; rw [← hk, h0, Nat.cast_zero]
    · right; right; exact ⟨k.val, ⟨h0, h⟩, Or.inl hk.symm⟩
  · right; left; rw [← hk, h]
  · right; right
    refine ⟨2 * m - k.val, ⟨by omega, by omega⟩, Or.inr ?_⟩
    rw [Nat.cast_sub hlt.le, hk]
    push_cast
    rw [two_mul_self_eq_zero]
    ring

-- Every reflection `sr k` of `D_{2m}` is `sr (i - 2 * j)` or `sr (i - (2 * j + 1))` with `j < m`.
private theorem cover_sr (i k : ZMod (2 * m)) :
    ∃ j < m, k = i - 2 * (j : ZMod (2 * m)) ∨ k = i - (2 * (j : ZMod (2 * m)) + 1) := by
  have hlt : (i - k).val < 2 * m := ZMod.val_lt _
  have hk : (((i - k).val : ℕ) : ZMod (2 * m)) = i - k := ZMod.natCast_zmod_val _
  refine ⟨(i - k).val / 2, by omega, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one (i - k).val with h | h
  · left
    have h2 : (i - k).val = 2 * ((i - k).val / 2) := by omega
    have : (((2 * ((i - k).val / 2) : ℕ)) : ZMod (2 * m)) = i - k := by rw [← h2, hk]
    push_cast at this
    rw [this]; ring
  · right
    have h2 : (i - k).val = 2 * ((i - k).val / 2) + 1 := by omega
    have : (((2 * ((i - k).val / 2) + 1 : ℕ)) : ZMod (2 * m)) = i - k := by rw [← h2, hk]
    push_cast at this
    rw [this]; ring

end Even

/-- **Conjugacy classes of a dihedral group of even degree.** Let $m \ge 1$ and $n = 2m$, and
let $D_n$ be the dihedral group of order $2n$. Let $r$ be the rotation through $2\pi/n$ and $s$
any reflection, so that the elements of $D_n$ are the rotations $r^k$ and the reflections
$r^k s$ for $0 \le k < n$. Then the conjugacy classes of $D_n$ are the two singletons $\{1\}$
and $\{r^m\}$, the sets $\{r^j, r^{-j}\}$ for $1 \le j < m$, and the two sets
$\{r^{2j} s : 0 \le j < m\}$ and $\{r^{2j+1} s : 0 \le j < m\}$, and these last two sets are
different.

Source: derived here from the rules for multiplying rotations and reflections; for $m \ge 2$,
these are the classes that [K. Conrad, *Dihedral groups* (§4, Theorem 4.1(2),
pp. 7–8)][conrad2026dihedral] lists, for a reflection $s$ whose axis contains a vertex. -/
theorem range_conjClass_two_mul (m : ℕ) [NeZero m] (i : ZMod (2 * m)) :
    Set.range (conjClass (G := DihedralGroup (2 * m))) =
      ({{1}, {r 1 ^ m}} : Set (Finset (DihedralGroup (2 * m)))) ∪
        (fun j : ℕ => ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup (2 * m)))) ''
          Set.Ico 1 m ∪
        {(Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i),
          (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i)} ∧
      (Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i) ≠
        (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i) := by
  have hE : (Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i) = conjClass (sr i) := by
    rw [conjClass_sr_eq_image]
    simp only [r_one_pow_mul_sr]
    push_cast
    rfl
  have hO : (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i) =
      conjClass (sr (i - 1)) := by
    rw [conjClass_sr_eq_image]
    simp only [r_one_pow_mul_sr]
    congr 1
    funext j
    push_cast
    ring_nf
  have hm1 : ({r 1 ^ m} : Finset (DihedralGroup (2 * m))) = conjClass (r (m : ZMod (2 * m))) := by
    rw [conjClass_r, r_one_pow]
    have : (-(m : ZMod (2 * m))) = m := by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, two_mul_self_eq_zero]
    rw [this, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  refine ⟨?_, ?_⟩
  · rw [hE, hO, hm1]
    ext C
    simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_image]
    constructor
    · rintro ⟨g, rfl⟩
      rcases g with k | k
      · rcases cover_r k with rfl | rfl | ⟨j, hj, rfl | rfl⟩
        · left; left; left; rw [← one_def, conjClass_one]
        · left; left; right; rfl
        · left; right; exact ⟨j, hj, pair_eq_conjClass j⟩
        · left; right; exact ⟨j, hj, (pair_eq_conjClass j).trans (conjClass_r_neg _).symm⟩
      · obtain ⟨j, -, rfl | rfl⟩ := cover_sr i k
        · right; left
          have := conjClass_sr_add (i - 2 * (j : ZMod (2 * m))) j
          rw [← this]; ring_nf
        · right; right
          have := conjClass_sr_add (i - (2 * (j : ZMod (2 * m)) + 1)) j
          rw [← this]; ring_nf
    · rintro (((rfl | rfl) | ⟨j, -, rfl⟩) | (rfl | rfl))
      · exact ⟨1, conjClass_one⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, (pair_eq_conjClass j).symm⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  · intro h
    have hs : sr i ∈ (Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i) :=
      Finset.mem_image.2 ⟨0, Finset.mem_range.2 (NeZero.pos m), by simp⟩
    rw [h, Finset.mem_image] at hs
    obtain ⟨j, hj, hji⟩ := hs
    rw [r_one_pow_mul_sr, sr.injEq, sub_eq_self, ZMod.natCast_eq_zero_iff] at hji
    obtain ⟨c, hc⟩ := hji
    rw [mul_assoc] at hc
    omega

/-- **Conjugacy classes in a dihedral group with even rotation order.** Let $n = 2m \ge 4$. In
the dihedral group $D_n$ of order $2n$, let $r$ be the counterclockwise rotation through
$2\pi/n$ and $s$ a reflection, for example one whose axis contains a vertex. Then the
conjugacy classes of $D_n$ are the two singletons $\{1\}$ and $\{r^m\}$; the sets
$\{r^j, r^{-j}\}$ for $1 \le j < m$; and $\{r^{2j} s : 0 \le j < m\}$ and
$\{r^{2j+1} s : 0 \le j < m\}$, which are two different classes of reflections.

Source: [K. Conrad, *Dihedral groups* (§2, p. 3, and §4, Theorem 4.1(2),
pp. 7–8)][conrad2026dihedral]. -/
theorem range_conjClass_two_mul_of_two_le {m : ℕ} (hm : 2 ≤ m) (i : ZMod (2 * m)) :
    haveI : NeZero m := ⟨by omega⟩
    Set.range (conjClass (G := DihedralGroup (2 * m))) =
      ({{1}, {r 1 ^ m}} : Set (Finset (DihedralGroup (2 * m)))) ∪
        (fun j : ℕ => ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup (2 * m)))) ''
          Set.Ico 1 m ∪
        {(Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i),
          (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i)} ∧
      (Finset.range m).image (fun j => r 1 ^ (2 * j) * sr i) ≠
        (Finset.range m).image (fun j => r 1 ^ (2 * j + 1) * sr i) :=
  haveI : NeZero m := ⟨by omega⟩
  range_conjClass_two_mul m i

section Odd

variable {m : ℕ}

private theorem two_mul_succ_eq_one : (2 * ((m + 1 : ℕ) : ZMod (2 * m + 1))) = 1 := by
  have : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination this

private theorem conjClass_sr_odd (k : ZMod (2 * m + 1)) :
    conjClass (sr k) =
      (Finset.range (2 * m + 1)).image (fun j : ℕ => sr (k - (j : ZMod (2 * m + 1)))) := by
  ext x
  rw [mem_conjClass_iff, isConj_sr_iff, Finset.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(-(2 * t)).val, Finset.mem_range.2 (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring_nf
  · rintro ⟨j, -, rfl⟩
    refine ⟨((m + 1 : ℕ) : ZMod (2 * m + 1)) * (-(j : ZMod (2 * m + 1))), ?_⟩
    rw [← mul_assoc, two_mul_succ_eq_one, one_mul]
    ring_nf

-- Every rotation `r k` of `D_{2m+1}` is `1`, or `r j` or `r (-j)` with `1 ≤ j ≤ m`.
private theorem cover_r_odd (k : ZMod (2 * m + 1)) :
    k = 0 ∨ ∃ j ∈ Set.Icc 1 m, k = (j : ZMod (2 * m + 1)) ∨ k = -(j : ZMod (2 * m + 1)) := by
  have hlt : k.val < 2 * m + 1 := ZMod.val_lt k
  have hk : ((k.val : ℕ) : ZMod (2 * m + 1)) = k := ZMod.natCast_zmod_val k
  rcases Nat.eq_zero_or_pos k.val with h0 | h0
  · left; rw [← hk, h0, Nat.cast_zero]
  · right
    rcases le_or_gt k.val m with h | h
    · exact ⟨k.val, ⟨h0, h⟩, Or.inl hk.symm⟩
    · refine ⟨2 * m + 1 - k.val, ⟨by omega, by omega⟩, Or.inr ?_⟩
      have : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
      rw [Nat.cast_sub hlt.le, hk, this]
      ring

end Odd

/-- **Conjugacy classes of a dihedral group of odd degree.** Let $m \ge 0$ and $n = 2m + 1$, and
let $D_n$ be the dihedral group of order $2n$. Let $r$ be the rotation through $2\pi/n$ and $s$
any reflection, so that the elements of $D_n$ are the rotations $r^k$ and the reflections
$r^k s$ for $0 \le k < n$. Then the conjugacy classes of $D_n$ are $\{1\}$, the sets
$\{r^j, r^{-j}\}$ for $1 \le j \le m$, and the set $\{r^j s : 0 \le j < n\}$ of all
reflections.

Source: derived here from the rules for multiplying rotations and reflections; for $m \ge 1$,
these are the classes that [K. Conrad, *Dihedral groups* (§4, Theorem 4.1(1),
pp. 7–8)][conrad2026dihedral] lists. -/
theorem range_conjClass_two_mul_add_one (m : ℕ) (i : ZMod (2 * m + 1)) :
    Set.range (conjClass (G := DihedralGroup (2 * m + 1))) =
      ({{1}} : Set (Finset (DihedralGroup (2 * m + 1)))) ∪
        (fun j : ℕ => ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup (2 * m + 1)))) ''
          Set.Icc 1 m ∪
        {(Finset.range (2 * m + 1)).image (fun j => r 1 ^ j * sr i)} := by
  have hR : (Finset.range (2 * m + 1)).image (fun j => r 1 ^ j * sr i) = conjClass (sr i) := by
    rw [conjClass_sr_odd]
    simp only [r_one_pow_mul_sr]
  have hall : ∀ k : ZMod (2 * m + 1), conjClass (sr k) = conjClass (sr i) := by
    intro k
    have := conjClass_sr_add i (((m + 1 : ℕ) : ZMod (2 * m + 1)) * (k - i))
    rw [← this, ← mul_assoc, two_mul_succ_eq_one, one_mul, add_sub_cancel]
  rw [hR]
  ext C
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨g, rfl⟩
    rcases g with k | k
    · rcases cover_r_odd k with rfl | ⟨j, hj, rfl | rfl⟩
      · left; left; rw [← one_def, conjClass_one]
      · left; right; exact ⟨j, hj, pair_eq_conjClass j⟩
      · left; right; exact ⟨j, hj, (pair_eq_conjClass j).trans (conjClass_r_neg _).symm⟩
    · right; exact hall k
  · rintro ((rfl | ⟨j, -, rfl⟩) | rfl)
    · exact ⟨1, conjClass_one⟩
    · exact ⟨_, (pair_eq_conjClass j).symm⟩
    · exact ⟨_, rfl⟩

/-- **Conjugacy classes in a dihedral group with odd rotation order.** Let $n = 2m + 1 \ge 3$. In
the dihedral group $D_n$ of order $2n$, let $r$ be the counterclockwise rotation through
$2\pi/n$ and $s$ a reflection. Then the conjugacy classes of $D_n$ are $\{1\}$; the sets
$\{r^j, r^{-j}\}$ for $1 \le j \le m$; and $\{r^j s : 0 \le j < n\}$, a single class of
reflections. The assumption $m \ge 1$, which is the source's standing assumption $n \ge 3$,
is not needed: the classes are the same for $m = 0$.

Source: [K. Conrad, *Dihedral groups* (§2, p. 3, and §4, Theorem 4.1(1),
pp. 7–8)][conrad2026dihedral]. -/
theorem range_conjClass_two_mul_add_one_of_one_le {m : ℕ} (_hm : 1 ≤ m) (i : ZMod (2 * m + 1)) :
    Set.range (conjClass (G := DihedralGroup (2 * m + 1))) =
      ({{1}} : Set (Finset (DihedralGroup (2 * m + 1)))) ∪
        (fun j : ℕ => ({r 1 ^ j, r 1 ^ (-(j : ℤ))} : Finset (DihedralGroup (2 * m + 1)))) ''
          Set.Icc 1 m ∪
        {(Finset.range (2 * m + 1)).image (fun j => r 1 ^ j * sr i)} :=
  range_conjClass_two_mul_add_one m i

end DihedralGroup
