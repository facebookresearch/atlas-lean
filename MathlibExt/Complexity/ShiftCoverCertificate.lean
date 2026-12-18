/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi

/-!
# Covering a dense set by a short list of shifts

A tuple of offsets is a certificate, checked by asking whether every point can be shifted into
the set by at least one listed offset. Count the certificates missing a fixed point before
summing over points: offsets in the tuple are independent but failures at different points need
not be. For the sparse alternative it is enough to count the size of a union.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January
2007 web draft, proof of Theorem 7.18, Claims 1 and 2, pp. 127–128,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

@[expose] public section

namespace ComplexityTheory.ShiftCover

open Finset

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {k : ℕ}

/-- **Checking a proposed list of covering shifts.**
For a set $S$ in a finite additive group and an ordered list of $k$ offsets, every point $r$
must have $r+u_i\in S$ for at least one position $i$. Offsets may repeat. On bit vectors,
addition is coordinatewise XOR; on general groups the translates used here are right translates.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 7.18, Claims 1–2, pp. 127–128,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft uses XOR shifts of accepting
random strings. Here the coverage condition is defined for finite additive groups. -/
def Covers (S : Finset G) (u : Fin k → G) : Prop := ∀ r, ∃ i, r + u i ∈ S

instance instDecidableCovers (S : Finset G) (u : Fin k → G) : Decidable (Covers S u) :=
  inferInstanceAs (Decidable (∀ r, ∃ i, r + u i ∈ S))

private def miss (S : Finset G) (k : ℕ) (r : G) :=
  univ.filter fun u : Fin k → G ↦ ∀ i, r + u i ∉ S

private theorem miss_card (S : Finset G) (k : ℕ) (r : G) :
    (miss S k r).card = Sᶜ.card ^ k := by
  let e : (miss S k r) ≃ (Fin k → (Sᶜ : Finset G)) :=
    { toFun := fun u i ↦ ⟨r + u.val i, mem_compl.mpr ((mem_filter.mp u.property).2 i)⟩
      invFun := fun v ↦ ⟨fun i ↦ -r + (v i).val, mem_filter.mpr ⟨mem_univ _, fun i ↦ by
        simpa using mem_compl.mp (v i).property⟩⟩
      left_inv := fun u ↦ Subtype.ext (by funext i; simp)
      right_inv := fun v ↦ by funext i; exact Subtype.ext (by simp) }
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr e

/-- **Counting unsuccessful cover certificates.**
For $S$ in a finite additive group of order $N$, at most $N|S^c|^k$ of the $N^k$ ordered
$k$-tuples of shifts fail to cover. Dividing by the $N^k$ tuples, a uniform tuple fails with
probability at most $N(|S^c|/N)^k$. For $k=0$ every tuple fails; the count still holds.

Source: Arora and Barak, 8 January 2007 draft, Claim 2 in the proof of Theorem 7.18, p. 128,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source bounds the chance of missing
any point of a dense binary set by a union bound. This counts failing tuples for arbitrary $S$. -/
theorem failure_count (S : Finset G) (k : ℕ) :
    (univ.filter fun u : Fin k → G ↦ ¬Covers S u).card ≤ Fintype.card G * Sᶜ.card ^ k := by
  classical
  have hs : (univ.filter fun u : Fin k → G ↦ ¬Covers S u) ⊆ univ.biUnion (miss S k) := by
    intro u hu
    obtain ⟨r, h⟩ := not_forall.mp (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨r, mem_univ _, mem_filter.mpr ⟨mem_univ _, not_exists.mp h⟩⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans_eq (by simp [miss_card]))

/-- **Dense and sparse regimes of the shift-cover certificate.**
For a subset $S$ of a finite additive group of order $N$, $k|S|<N$ rules out every list of $k$
covering shifts, whereas $N|S^c|^k<N^k$ ensures that such a list exists.

Source: Arora and Barak, 8 January 2007 draft, proof of Theorem 7.18, Claims 1–2, p. 128,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The claims concern binary sets of
density at most $2^{-n}$ or at least $1-2^{-n}$. The proof of Claim 1 uses the test
$k|S| < 2^m$ directly; the exact form $N|S^c|^k < N^k$ of the union bound in Claim 2, and the
statement for arbitrary finite additive groups, are derived here. -/
theorem cover_gap (S : Finset G) (k : ℕ) :
    (k * S.card < Fintype.card G → ¬∃ u : Fin k → G, Covers S u) ∧
    (Fintype.card G * Sᶜ.card ^ k < Fintype.card G ^ k → ∃ u : Fin k → G, Covers S u) := by
  classical
  constructor
  · rintro h ⟨u, hu⟩
    let B i := S.map (Equiv.addRight (-(u i))).toEmbedding
    have he : univ.biUnion B = univ := eq_univ_of_forall fun r ↦ by
      obtain ⟨i,hi⟩ := hu r
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_map.mpr ⟨r + u i, hi, by simp⟩⟩
    have hle := card_biUnion_le (s := univ) (t := B); rw [he] at hle
    exact h.not_ge (by simpa [B] using hle)
  · intro h; by_contra! hn
    have he : (univ.filter fun u : Fin k → G ↦ ¬Covers S u) = univ := by simp [hn]
    have hle := failure_count S k
    rw [he, card_univ, Fintype.card_fun, Fintype.card_fin] at hle
    exact h.not_ge hle

/-- **XOR cover certificate at a binary density gap.**
Let $n>0$, $k=\lfloor m/n\rfloor+1$ and $k<2^n$. For a set $S$ of $m$-bit strings, a list
of $k$ XOR offsets can cover the cube if the complement has relative size at most $2^{-n}$.
No such list exists if $S$ itself has relative size at most $2^{-n}$. The integer conditions
multiply through by $2^{m+n}$, so they also make sense for $m<n$. The small-set side uses the
strict inequality on $k$; the large-set side only needs $nk>m$.

Source: Arora and Barak, 8 January 2007 draft, Claims 1–2 in the proof of Theorem 7.18,
pp. 127–128, <https://theory.cs.princeton.edu/complexity/book.pdf>. The draft writes
$k=m/n+1$ for polynomially many random bits $m$, with density gap $2^{-n}$. We give the rounded
witness length and the strict finite-size condition needed for the sparse conclusion. -/
theorem binary_cover_gap (m n : ℕ) (hn : 0 < n) (hk : m / n + 1 < 2 ^ n)
    (S : Finset (Fin m → ZMod 2)) :
    (S.card * 2 ^ n ≤ 2 ^ m → ¬∃ u : Fin (m / n + 1) → (Fin m → ZMod 2), Covers S u) ∧
    (Sᶜ.card * 2 ^ n ≤ 2 ^ m → ∃ u : Fin (m / n + 1) → (Fin m → ZMod 2), Covers S u) := by
  let k := m / n + 1
  have hc : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp [ZMod.card]
  obtain ⟨small, large⟩ := cover_gap S k
  rw [hc] at small large
  constructor
  · intro hs; apply small
    by_cases hz : S.card = 0
    · simp [hz]
    · exact (Nat.mul_lt_mul_of_pos_right hk (Nat.pos_of_ne_zero hz)).trans_le
        ((Nat.mul_comm ..).trans_le hs)
  · intro hs; apply large
    have hpow : 2 ^ m < (2 ^ n) ^ k := by
      rw [← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (Nat.lt_mul_div_succ m hn)
    have hb : (Sᶜ.card * 2 ^ n) ^ k ≤ (2 ^ m) ^ k := Nat.pow_le_pow_left hs _
    rw [mul_pow] at hb
    by_cases hz : Sᶜ.card ^ k = 0
    · simp [hz]
    · exact (Nat.mul_lt_mul_of_pos_right hpow (Nat.pos_of_ne_zero hz)).trans_le
        ((Nat.mul_comm ..).trans_le hb)

end ComplexityTheory.ShiftCover
