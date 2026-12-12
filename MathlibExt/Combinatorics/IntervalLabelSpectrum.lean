/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Bichromatic edges of an interval subdivision -/

@[expose] public section
namespace MathlibExt.Combinatorics.IntervalLabelSpectrum

open Finset

private def walk (S : Finset ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => if i ∈ S then !(walk S i) else walk S i

private def atIndex {n : ℕ} (v : Fin (n + 1) → Bool) (i : ℕ) := v ⟨min i n, by omega⟩

/-- **Transition set of an interval labeling.** The $n+1$ vertices of an interval subdivision
carry binary labels in left-to-right order. Index edges from zero, and record exactly the
indices below $n$ whose two endpoint labels differ. The widths of the intervals do not enter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 5.2.3, p. 102, counts bichromatic edges in
one dimension. The indexed transition set is defined here. -/
def changes {n : ℕ} (v : Fin (n + 1) → Bool) :=
  (range n).filter fun i => v ⟨min i n, by omega⟩ ≠ v ⟨min (i + 1) n, by omega⟩

private theorem decode {n : ℕ} (S : Finset ℕ) (hS : S ⊆ range n) :
    changes (fun i : Fin (n + 1) => walk S i.val) = S := by
  ext i; simp only [changes, mem_filter, mem_range]; by_cases hi : i<n
  · simp only [hi, true_and, min_eq_left hi.le, min_eq_left (Nat.succ_le_iff.mpr hi), walk]
    by_cases h : i ∈ S <;> simp [h]
  · simp [hi, show i ∉ S from fun h => hi (mem_range.mp (hS h))]

private theorem encode {n : ℕ} (v : Fin (n + 1) → Bool) (z : v 0 = false) (i : ℕ) (hi : i ≤ n) :
    walk (changes v) i = atIndex v i := by
  induction i with
  | zero => exact z.symm
  | succ i ih =>
    have lt : i<n := by omega
    rw [walk, ih (by omega)]; change (if i ∈ changes v then !(atIndex v i) else atIndex v i) = _
    have h : i ∈ changes v ↔ atIndex v i ≠ atIndex v (i + 1) := by simp [changes, atIndex, lt]
    by_cases e : i ∈ changes v
    · rw [ite_eq_left e]; have := h.1 e
      cases a : atIndex v i <;> cases b : atIndex v (i + 1) <;> simp_all
    · rw [ite_eq_right e]; exact not_ne_iff.mp (fun t => e (h.2 t))

private theorem parity (S : Finset ℕ) (n : ℕ) :
    walk S n = decide ((S ∩ range n).card % 2=1) := by
  induction n with
  | zero => simp [walk]
  | succ i ih =>
    rw [walk, ih, range_add_one]; by_cases h : i ∈ S
    · have e : S ∩ insert i (range i) = insert i (S ∩ range i) := by ext j; simp; aesop
      rw [ite_eq_left h, e, card_insert_of_notMem (by simp)]
      by_cases odd : (S ∩ range i).card % 2=1
      · have even : ¬ ((S ∩ range i).card + 1) % 2=1 := by omega
        simp [odd, even]
      · have next : ((S ∩ range i).card + 1) % 2=1 := by omega
        simp [odd, next]
    · have e : S ∩ insert i (range i) = S ∩ range i := by ext j; simp; aesop
      rw [ite_eq_right h, e]

/-- **The exact label-change spectrum.** Fix the left endpoint to zero and specify the right
endpoint bit $b$ on a path of $n$ edges. A $k$-edge change set determines exactly one binary
labeling, by toggling at those edges only. The number of labelings with exactly $k$ changes
is $\binom{n}{k}$ when $b$ is one precisely for odd $k$, and zero otherwise. The empty path
and $k>n$ are included. This counts distinct labelings, not just transition sets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Lemma 5.2.3, p. 102, states odd parity for opposite
endpoint labels. The bijection, both endpoint choices and the full count are proved here. -/
theorem count (n k : ℕ) (b : Bool) :
    let V := univ.filter (fun v : Fin (n + 1) → Bool =>
      v 0=false ∧ v (Fin.last n)=b ∧ (changes v).card=k)
    V.card = if b=decide (k % 2=1) then n.choose k else 0 := by
  classical
  intro V
  let B := (range n).powersetCard k
  let f := fun S : Finset ℕ => fun i : Fin (n + 1) => walk S i.val
  have endp (S : Finset ℕ) (hs : S ⊆ range n) : f S (Fin.last n) = decide (S.card % 2=1) := by
    change walk S n = _; rw [parity, inter_eq_left.mpr hs]
  have inv (v : Fin (n + 1) → Bool) (z : v 0=false) : f (changes v)=v := by
    funext i
    have h := encode v z i.val (by omega)
    simpa [f, atIndex, min_eq_left (by omega : i.val ≤ n)] using h
  have inj : Set.InjOn f (B : Set (Finset ℕ)) := by
    intro S hS T hT eq; have d := congrArg changes eq
    rw [decode S (mem_powersetCard.mp hS).1, decode T (mem_powersetCard.mp hT).1] at d; exact d
  by_cases ok : b=decide (k % 2=1)
  · rw [ite_eq_left ok]
    have image : V=B.image f := by
      ext v; constructor
      · intro mem; obtain ⟨z, last, num⟩ := (mem_filter.mp mem).2
        exact mem_image.mpr ⟨changes v, mem_powersetCard.mpr ⟨filter_subset .., num⟩, inv v z⟩
      · intro mem; obtain ⟨S, hS, rfl⟩ := mem_image.mp mem
        obtain ⟨sub, card⟩ := mem_powersetCard.mp hS
        exact mem_filter.mpr ⟨mem_univ _, rfl, by rw [endp S sub, card, ok],
          by rw [decode S sub, card]⟩
    rw [image, card_image_of_injOn inj]; simp [B]
  · rw [ite_eq_right ok, card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro v mem
    obtain ⟨z, last, num⟩ := (mem_filter.mp mem).2
    have h := endp (changes v) (filter_subset ..); rw [inv v z, last, num] at h; exact ok h

end MathlibExt.Combinatorics.IntervalLabelSpectrum
