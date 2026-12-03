/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
import Mathlib.Data.Finset.Max

/-! # Unit steps in uniquely encoded parking functions -/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

private def encEntry {n : ℕ} (f : Fin n → Fin n) (k : ℕ) : ℕ :=
  if h : k < n then (f ⟨k, h⟩).val else 0

private def encWalk (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => encWalk a k +
      (if a k < a (k + 1) then 1 else if a (k + 1) < a k then -1 else 0)

private theorem encWalk_step (a : ℕ → ℕ) (k : ℕ) :
    encWalk a (k + 1) ≤ encWalk a k + 1 ∧ encWalk a k ≤ encWalk a (k + 1) + 1 := by
  by_cases h : a k < a (k + 1) <;> by_cases h' : a (k + 1) < a k <;>
    simp [encWalk, h, h'] <;> omega

private theorem encWalk_hits {n : ℕ} (a : ℕ → ℕ) (b i : Fin n) (v : ℤ)
    (hb : encWalk a b.val ≤ v) (hi : v ≤ encWalk a i.val) :
    ∃ j : Fin n, encWalk a j.val = v := by
  classical
  by_contra miss
  have hne (k : ℕ) (hk : k < n) : encWalk a k ≠ v :=
    fun h => miss ⟨⟨k, hk⟩, h⟩
  have side (k : ℕ) (hk : k < n) : encWalk a k < v ↔ encWalk a 0 < v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := by omega
      have hs := encWalk_step a k
      have e₁ := hne k hk'
      have e₂ := hne (k + 1) hk
      have e : encWalk a (k + 1) < v ↔ encWalk a k < v := by
        constructor <;> intro h <;> omega
      exact e.trans (ih hk')
  have lo : encWalk a b.val < v := lt_of_le_of_ne hb (hne _ b.isLt)
  have bad := (side i.val i.isLt).2 ((side b.val b.isLt).1 lo)
  omega

private theorem encRange_count {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n))
    (k : ℕ) (h : ∀ m < k, ∃ j ∈ s, w j = m) : k ≤ s.card := by
  classical
  have sub : Finset.range k ⊆ s.image w := by
    intro m hm
    obtain ⟨j, hj, eq⟩ := h m (Finset.mem_range.mp hm)
    exact Finset.mem_image.mpr ⟨j, hj, eq⟩
  calc
    k = (Finset.range k).card := (Finset.card_range k).symm
    _ ≤ (s.image w).card := Finset.card_le_card sub
    _ ≤ s.card := Finset.card_image_le

private theorem encHeight_park {n : ℕ} (w : Fin n → ℕ)
    (hw : ∀ (i : Fin n) (m : ℕ), m ≤ w i → ∃ j, w j = m) :
    ∃ g : Fin n → Fin n, (∀ i, (g i).val = w i) ∧ IsParkingFunction n g := by
  classical
  have ltN (i : Fin n) : w i < n := by
    have b := encRange_count w Finset.univ (w i + 1) (by
      intro m hm
      obtain ⟨j, hj⟩ := hw i m (by omega)
      exact ⟨j, Finset.mem_univ _, hj⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at b
    omega
  let g (i : Fin n) : Fin n := ⟨w i, ltN i⟩
  refine ⟨g, fun _ => rfl, ?_⟩
  intro k
  let s : Finset (Fin n) := Finset.univ.filter (fun i => k ≤ g i)
  change s.card ≤ n - k.val
  by_cases he : s = ∅
  · simp [he]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hki : k.val ≤ w i := (Finset.mem_filter.mp hi).2
    have low : k.val ≤ (Finset.univ \ s).card :=
      encRange_count w (Finset.univ \ s) k.val (by
        intro m hm
        obtain ⟨j, ej⟩ := hw i m (by omega)
        have hj : j ∉ s := by
          intro mem
          have bad : k.val ≤ w j := (Finset.mem_filter.mp mem).2
          omega
        exact ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩, ej⟩)
    have hc : (Finset.univ \ s).card = n - s.card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_sdiff_of_subset (Finset.subset_univ s)
    have hs : s.card ≤ n := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ s)
    omega

private theorem encNormalize {n : ℕ} (a : ℕ → ℕ) (b₀ : Fin n) :
    ∃ (g : Fin n → Fin n) (lo : ℤ),
      (∀ i : Fin n, ((g i).val : ℤ) = encWalk a i.val - lo) ∧
      IsParkingFunction n g ∧
      ∀ i q : Fin n, q ≤ g i → ∃ j, g j = q := by
  classical
  let z (i : Fin n) : ℤ := encWalk a i.val
  let t : Finset ℤ := Finset.univ.image z
  have hmem (i : Fin n) : z i ∈ t := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have ht : t.Nonempty := ⟨z b₀, hmem b₀⟩
  let lo := t.min' ht
  have bound (i : Fin n) : lo ≤ z i := Finset.min'_le _ _ (hmem i)
  have hlo : lo ∈ t := Finset.min'_mem _ _
  obtain ⟨b, _, eb⟩ : ∃ b ∈ (Finset.univ : Finset (Fin n)), z b = lo :=
    Finset.mem_image.mp hlo
  let w (i : Fin n) : ℕ := (z i - lo).toNat
  have wc (i : Fin n) : (w i : ℤ) = z i - lo :=
    Int.toNat_of_nonneg (by have := bound i; omega)
  have full (i : Fin n) (m : ℕ) (hm : m ≤ w i) : ∃ j, w j = m := by
    have ci := wc i
    obtain ⟨j, ej⟩ := encWalk_hits a b i (lo + (m : ℤ))
      (by change z b ≤ _; omega) (by change _ ≤ z i; omega)
    change z j = _ at ej
    exact ⟨j, by have := wc j; omega⟩
  obtain ⟨g, hg, hp⟩ := encHeight_park w full
  refine ⟨g, lo, fun i => ?_, hp, ?_⟩
  · rw [hg i]; exact wc i
  · intro i q hq
    have hqi : q.val ≤ w i := by rw [← hg i]; exact hq
    obtain ⟨j, hj⟩ := full i q.val hqi
    exact ⟨j, Fin.ext ((hg j).trans hj)⟩

private theorem encRecover {n : ℕ} (f g : Fin n → Fin n) (lo : ℤ)
    (hz : ∀ i : Fin n, ((g i).val : ℤ) = encWalk (encEntry f) i.val - lo) :
    statEnc n g = statEnc n f := by
  funext k
  let i : Fin n := ⟨k.val, by have := k.isLt; omega⟩
  let j : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
  change compare (g i) (g j) = compare (f i) (f j)
  have entry (x : Fin n) : encEntry f x.val = (f x).val := by
    simp [encEntry, x.isLt]
  have hj := hz j
  have hij : j.val = i.val + 1 := rfl
  have step : ((g j).val : ℤ) = ((g i).val : ℤ) +
      (if (f i).val < (f j).val then 1 else if (f j).val < (f i).val then -1 else 0) := by
    rw [hij, encWalk, ← hij, entry i, entry j] at hj
    have hi := hz i
    omega
  rcases lt_trichotomy (f i).val (f j).val with h | h | h
  · rw [ite_eq_left h] at step
    have gg : g i < g j := by change (g i).val < (g j).val; omega
    exact (compare_lt_iff_lt.mpr gg).trans (compare_lt_iff_lt.mpr (show f i < f j from h)).symm
  · simp [h] at step
    have gg : g i = g j := Fin.ext (by omega)
    have ff : f i = f j := Fin.ext h
    rw [gg, ff]
    simp
  · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h] at step
    have gg : g j < g i := by change (g j).val < (g i).val; omega
    exact (compare_gt_iff_gt.mpr gg).trans (compare_gt_iff_gt.mpr (show f j < f i from h)).symm

/-- **Uniquely encoded parking functions have steps of at most one and no gaps.** The statistic
encoding of $f : \{0, \dots, n-1\} \to \{0, \dots, n-1\}$ is the word over $\{A, D, T\}$ whose
letter at each position $0 \le i \le n - 2$ is $A$, $D$ or $T$ according as $f(i) < f(i+1)$,
$f(i) > f(i+1)$ or $f(i) = f(i+1)$. Let $f$ be a parking function of length $n$ such that every
parking function of length $n$ with the same statistic encoding equals $f$. Then
$|f(i+1) - f(i)| \le 1$ for all $0 \le i \le n - 2$, and for all $q < p$ in $\{0, \dots, n-1\}$,
if $p$ is a value of $f$ then so is $q$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 49
(`jis-2024-24.8.6-lem-49`). -/
public theorem unique_statEnc_adjacent_and_downward_closed (n : ℕ)
    (f : Fin n → Fin n) (hf : IsParkingFunction n f)
    (huniq : ∀ g : Fin n → Fin n, IsParkingFunction n g → statEnc n g = statEnc n f → g = f) :
    (∀ i j : Fin n, j.val = i.val + 1 → (f j : ℕ) ≤ f i + 1 ∧ (f i : ℕ) ≤ f j + 1) ∧
    ∀ p q : Fin n, q < p → (∃ i, f i = p) → ∃ i, f i = q := by
  by_cases hn : n = 0
  · subst n
    exact ⟨fun i => Fin.elim0 i, fun p => Fin.elim0 p⟩
  obtain ⟨g, lo, hz, hp, hs⟩ := encNormalize (encEntry f) (⟨0, by omega⟩ : Fin n)
  have same : g = f := huniq g hp (encRecover f g lo hz)
  rw [← same]
  constructor
  · intro i j e
    have hi := hz i
    have hj := hz j
    rw [e] at hj
    have hstep := encWalk_step (encEntry f) i.val
    constructor <;> omega
  · rintro p q hqp ⟨i, rfl⟩
    exact hs i q hqp.le

end MetaMathlibExt
