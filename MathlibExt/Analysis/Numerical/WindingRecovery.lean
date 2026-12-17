/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Recovering an integer winding from noisy samples modulo one

Measure angles in turns. A real lift need only have its consecutive increments bounded
and its net change integral. The data record includes both endpoints, with independent
error bounds modulo one. The question is whether any two compatible lifts have the
same winding, not whether the lifts themselves can be recovered.
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open Finset

/-- The samples `y 0, …, y N`, interpreted modulo one with tolerance `ε`, are consistent
with a real lift of net change `w` whose step from `i` to `i + 1` has size at most `B i`.
Only the indicated finite prefixes of the functions are used. -/
def WindingCompatible (N : ℕ) (B : ℕ → ℝ) (ε : ℝ) (y : ℕ → ℝ) (w : ℤ) : Prop :=
  ∃ (x : ℕ → ℝ) (m : ℕ → ℤ), x N - x 0 = w ∧ (∀ i < N, |x (i + 1) - x i| ≤ B i) ∧
    ∀ i ≤ N, |x i - y i - (m i : ℝ)| ≤ ε

variable {N k : ℕ} {B : ℕ → ℝ} {ε : ℝ}

private theorem allocate (s : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (t : ℝ) (ht : 0 ≤ t) (h : t ≤ ∑ i ∈ s, b i) :
    ∃ a : ℕ → ℝ, (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ b i) ∧ ∑ i ∈ s, a i = t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [sum_empty] at h
    exact ⟨fun _ => 0, by simp, by simpa using le_antisymm ht h⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at h
    have hbi := hb i (mem_insert_self _ _)
    have hbs : ∀ j ∈ s, 0 ≤ b j := fun j hj => hb j (mem_insert_of_mem hj)
    let u := min t (b i)
    have hu : t - u ≤ ∑ j ∈ s, b j := by
      rcases le_total t (b i) with hz | hz
      · rw [show u = t from min_eq_left hz, sub_self]
        exact sum_nonneg hbs
      · rw [show u = b i from min_eq_right hz]
        linarith only [h]
    obtain ⟨a, ha, he⟩ := ih hbs (t - u) (sub_nonneg.mpr (min_le_left _ _)) hu
    refine ⟨Function.update a i u, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · rw [Function.update_self]
        exact ⟨le_min ht hbi, min_le_right _ _⟩
      · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
        exact ha j hj
    · have eq : ∑ j ∈ s, Function.update a i u j = ∑ j ∈ s, a j := by
        apply sum_congr rfl
        intro j hj
        exact Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) u a
      rw [sum_insert hi, Function.update_self, eq, he]
      exact add_sub_cancel _ _

-- Put the largest possible forward step at k. The second path goes backwards
-- there, then uses a suballocation of the remaining forward steps to close up.
private theorem paired_steps (hb : ∀ i < N, 0 ≤ B i) (ht : 1 ≤ ∑ i ∈ range N, B i)
    (hk : k < N) (he : 0 ≤ ε) (hbad : 1 ≤ 2 * B k + 4 * ε) :
    ∃ a b : ℕ → ℝ, (∑ i ∈ range N, a i) = 1 ∧ (∑ i ∈ range N, b i) = 0 ∧
      (∀ i < N, |a i| ≤ B i ∧ |b i| ≤ B i ∧ b i ≤ a i) ∧ 1 - 4 * ε ≤ a k - b k := by
  let s := (range N).erase k
  have hmem := mem_range.mpr hk
  let t := min 1 (B k)
  let u := min t (1 - t)
  have ht₀ : 0 ≤ t := le_min zero_le_one (hb k hk)
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htB : t ≤ B k := min_le_right _ _
  have hu : 0 ≤ u := le_min ht₀ (sub_nonneg.mpr ht₁)
  have hn : ∀ i ∈ s, 0 ≤ B i := fun i hi => hb i (mem_range.mp (mem_erase.mp hi).2)
  have cap : 1 - t ≤ ∑ i ∈ s, B i := by
    rcases le_total 1 (B k) with h | h
    · rw [show t = 1 from min_eq_left h, sub_self]
      exact sum_nonneg hn
    · rw [show t = B k from min_eq_right h]
      exact sub_le_iff_le_add.mpr (ht.trans_eq (sum_erase_add _ _ hmem).symm)
  obtain ⟨a, ha, ea⟩ := allocate s B hn _ (sub_nonneg.mpr ht₁) cap
  obtain ⟨b, hb', eb⟩ := allocate s a (fun i hi => (ha i hi).1) u hu
    ((min_le_right _ _).trans_eq ea.symm)
  have total (f : ℕ → ℝ) (r : ℝ) :
      ∑ i ∈ range N, Function.update f k r i = (∑ i ∈ s, f i) + r := by
    rw [← sum_erase_add _ _ hmem, Function.update_self]
    exact congrArg (· + r) (sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _)
  refine ⟨Function.update a k t, Function.update b k (-u), ?_, ?_, ?_, ?_⟩
  · rw [total, ea, sub_add_cancel]
  · rw [total, eb, add_neg_cancel]
  · intro i hi
    by_cases h : i = k
    · subst i
      rw [Function.update_self, Function.update_self, abs_neg, abs_of_nonneg ht₀, abs_of_nonneg hu]
      exact ⟨htB, (min_le_left _ _).trans htB, (neg_nonpos.mpr hu).trans ht₀⟩
    · have hi' : i ∈ s := mem_erase.mpr ⟨h, mem_range.mpr hi⟩
      have h₁ := ha i hi'
      have h₂ := hb' i hi'
      rw [Function.update_of_ne h, Function.update_of_ne h, abs_of_nonneg h₁.1, abs_of_nonneg h₂.1]
      exact ⟨h₁.2, h₂.2.trans h₁.2, h₂.2⟩
  · rw [Function.update_self, Function.update_self, sub_neg_eq_add]
    have h : 1 - 4 * ε ≤ 2 * t := by
      unfold t
      rcases le_total 1 (B k) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    unfold u
    rcases le_total t (1 - t) with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith

/-- If the total step budget permits a turn and one step reaches the noise-adjusted
half-turn threshold, one record is compatible with both winding zero and winding one.
The exceptional step can be anywhere, and equality in either bound suffices. -/
theorem exists_ambiguous_winding (hb : ∀ i < N, 0 ≤ B i) (he : 0 ≤ ε)
    (ht : 1 ≤ ∑ i ∈ range N, B i) (hk : k < N) (hbad : 1 ≤ 2 * B k + 4 * ε) :
    ∃ y, WindingCompatible N B ε y 0 ∧ WindingCompatible N B ε y 1 := by
  obtain ⟨a, b, ha, hb', hab, gap⟩ := paired_steps hb ht hk he hbad
  let A (n : ℕ) := ∑ i ∈ range n, a i
  let C (n : ℕ) := ∑ i ∈ range n, b i
  let D (n : ℕ) := A n - C n
  have start : D 0 = 0 := by simp [D, A, C]
  have stop : D N = 1 := by simp [D, A, C, ha, hb']
  have step (i : ℕ) : D (i + 1) = D i + (a i - b i) := by
    simp only [D, A, C, sum_range_succ]
    ring
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) : D i ≤ D j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      rw [step]
      exact (ih (by omega)).trans (le_add_of_nonneg_right (sub_nonneg.mpr (hab j hj).2.2))
  let c := (1 - D (k + 1) - D k) / 2
  let m (i : ℕ) : ℤ := if i ≤ k then 0 else 1
  have near (i : ℕ) (hi : i ≤ N) : |D i + c - (m i : ℝ)| ≤ 2 * ε := by
    have big : 1 - 4 * ε ≤ D (k + 1) - D k := by rw [step]; linarith only [gap]
    have left := mono 0 k (Nat.zero_le k) hk.le
    have right := mono (k + 1) N hk le_rfl
    unfold c m
    by_cases h : i ≤ k
    · rw [ite_eq_left h, Int.cast_zero]
      apply abs_le.mpr
      constructor <;> linarith only [mono 0 i (Nat.zero_le _) hi, mono i k h hk.le,
        start, stop, big, left, right]
    · rw [ite_eq_right h, Int.cast_one]
      apply abs_le.mpr
      constructor <;> linarith only [mono (k + 1) i (by omega) hi, mono i N hi le_rfl,
        start, stop, big, left, right]
  let y (i : ℕ) := (A i + c - (m i : ℝ) + C i) / 2
  refine ⟨y, ⟨C, fun _ => 0, ?_, ?_, ?_⟩, ⟨fun i => A i + c, m, ?_, ?_, ?_⟩⟩
  · simp [C, hb']
  · intro i hi
    simpa [C, sum_range_succ] using (hab i hi).2.1
  · intro i hi
    have h := abs_le.mp (near i hi)
    unfold D at h
    rw [Int.cast_zero]
    unfold y
    apply abs_le.mpr
    constructor <;> linarith only [h.1, h.2]
  · simp [A, ha]
  · intro i hi
    simpa [A, sum_range_succ] using (hab i hi).1
  · intro i hi
    have h := abs_le.mp (near i hi)
    unfold D at h
    unfold y
    apply abs_le.mpr
    constructor <;> linarith only [h.1, h.2]

private theorem integer_gap (u v : ℤ) (h₁ : (u : ℝ) - v < 1) (h₂ : (v : ℝ) - u < 1) : u = v := by
  have a : u - v < 1 := by exact_mod_cast h₁
  have b : v - u < 1 := by exact_mod_cast h₂
  omega

/-- All records identify winding uniquely exactly when the total budget is below one
turn, or every step stays strictly below half a turn after adding twice the noise.
No bound on the starting value of the lift or on the integer offsets is needed. -/
theorem winding_identifiable_iff (hb : ∀ i < N, 0 ≤ B i) (he : 0 ≤ ε) :
    (∀ y u v, WindingCompatible N B ε y u → WindingCompatible N B ε y v → u = v) ↔
      (∑ i ∈ range N, B i) < 1 ∨ ∀ i < N, 2 * B i + 4 * ε < 1 := by
  constructor
  · intro unique
    by_contra! bad
    obtain ⟨ht, k, hk, hbad⟩ := bad
    obtain ⟨y, h₀, h₁⟩ := exists_ambiguous_winding hb he ht hk hbad
    exact zero_ne_one (unique y 0 1 h₀ h₁)
  · rintro (ht | localBound) y u v hu hv
    · have zero (w : ℤ) (hw : WindingCompatible N B ε y w) : w = 0 := by
        obtain ⟨x, _, e, h, _⟩ := hw
        have hs := (abs_sum_le_sum_abs (fun i => x (i + 1) - x i) (range N)).trans
          (sum_le_sum fun i hi => h i (mem_range.mp hi))
        rw [sum_range_sub, e] at hs
        have hp := abs_lt.mp (hs.trans_lt ht)
        exact integer_gap w 0 (by simpa using hp.2) (by rw [Int.cast_zero]; linarith only [hp.1])
      exact (zero u hu).trans (zero v hv).symm
    · obtain ⟨x, m, ex, hx, ox⟩ := hu
      obtain ⟨z, l, ez, hz, oz⟩ := hv
      by_cases hN : N = 0
      · subst N
        exact integer_gap u v (by linarith only [ex, ez]) (by linarith only [ex, ez])
      have same (i : ℕ) (hi : i ≤ N) : m i - l i = m 0 - l 0 := by
        induction i with
        | zero => rfl
        | succ i ih =>
          refine Eq.trans ?_ (ih (by omega))
          have a := abs_le.mp (hx i hi)
          have b := abs_le.mp (hz i hi)
          have c := abs_le.mp (ox i (by omega))
          have d := abs_le.mp (oz i (by omega))
          have e := abs_le.mp (ox (i + 1) hi)
          have f := abs_le.mp (oz (i + 1) hi)
          apply integer_gap <;> push_cast <;>
            linarith only [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2, e.1, e.2, f.1, f.2,
              localBound i hi]
      have off := congrArg (fun j : ℤ => (j : ℝ)) (same N le_rfl)
      simp only [Int.cast_sub] at off
      have a := abs_le.mp (ox 0 (Nat.zero_le _))
      have b := abs_le.mp (oz 0 (Nat.zero_le _))
      have c := abs_le.mp (ox N le_rfl)
      have d := abs_le.mp (oz N le_rfl)
      have h₀ : 0 < N := Nat.pos_of_ne_zero hN
      apply integer_gap <;> linarith only [ex, ez, off, a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2,
        localBound 0 h₀, hb 0 h₀]

end MathlibExt.Analysis.Numerical
