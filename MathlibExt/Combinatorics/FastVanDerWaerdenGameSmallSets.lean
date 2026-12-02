/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fast Maker wins for sets of size at most three

For three elements, each of two choices after the first move has two possible completions.
The two groups are disjoint, so the first Breaker move leaves one group entirely available.

The two scaled copies use the argument of Proposition 1 and Corollary 1 in Alpert, Barham,
Freidin, Tan, and Weiner, *Fast Winning Strategies in a Generalized van der Waerden Game*,
INTEGERS 26 (2026), Article A40, pp. 5–7. The three-element strategy starts from Figure 3.
-/

namespace MetaMathlibExt.FastVanDerWaerdenGame

open Finset

private theorem makerWinsWithin_succ_of_move {S M B : Finset ℕ} {p : ℕ} (x : ℕ)
    (hm : x ∉ M) (hb : x ∉ B)
    (h : ∀ y : ℕ, y ≠ x → y ∉ M → y ∉ B →
      MakerWinsWithin S p (insert x M) (insert y B)) : MakerWinsWithin S (p + 1) M B :=
  Or.inr ⟨x, hm, hb, h⟩

private theorem containsCopy_triple {a d e k x y z : ℕ} {M : Finset ℕ}
    (hk : 0 < k) (hxy : y = x + k * d) (hyz : z = y + k * e)
    (hx : x ∈ M) (hy : y ∈ M) (hz : z ∈ M) : ContainsCopy {a, a + d, a + d + e} M := by
  have hxy' : (y : ℤ) = (x : ℤ) + (k : ℤ) * d := by exact_mod_cast hxy
  have hyz' : (z : ℤ) = (y : ℤ) + (k : ℤ) * e := by exact_mod_cast hyz
  refine ⟨k, hk, (x : ℤ) - (k : ℤ) * a, ?_⟩
  intro s hs
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨x, hx, by ring⟩
  · exact ⟨y, hy, by rw [hxy']; push_cast; ring⟩
  · exact ⟨z, hz, by rw [hyz', hxy']; push_cast; ring⟩

private theorem makerWinsWithin_pair (a d : ℕ) (hd : 0 < d) : MakerWinsWithin {a, a + d} 2 ∅ ∅ := by
  refine makerWinsWithin_succ_of_move 0 (by simp) (by simp) fun w hw _ _ ↦ ?_
  let k : ℕ := if w = d then 2 else 1
  have hk : 0 < k := by dsimp [k]; split <;> decide
  have hkd : 0 < k * d := Nat.mul_pos hk hd
  have hkw : k * d ≠ w := by
    dsimp only [k]
    split
    · rename_i hw'
      rw [hw']
      omega
    · rename_i hw'
      simpa only [one_mul] using Ne.symm hw'
  refine makerWinsWithin_succ_of_move (k * d) (by simp [hkd.ne']) (by simp [hkw]) fun _ _ _ _ ↦ ?_
  change ContainsCopy {a, a + d} (insert (k * d) {0})
  refine ⟨k, hk, -(k : ℤ) * a, ?_⟩
  intro s hs
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact ⟨0, by simp, by push_cast; ring⟩
  · exact ⟨k * d, by simp, by push_cast; ring⟩

private theorem makerWinsWithin_triple_of_root (a d e k n w : ℕ)
    (hd : 0 < d) (he : 0 < e) (hk : 0 < k)
    (hn : k * (d * d) ≤ n) (hL : n - k * (d * d) ≠ w)
    (hQ : n + k * (d * e) ≠ w) (hR : n + k * (d * e) + k * (e * e) ≠ w) :
    MakerWinsWithin {a, a + d, a + d + e} 2 {n} {w} := by
  let L := n - k * (d * d)
  let Q := n + k * (d * e)
  let R := Q + k * (e * e)
  change L ≠ w at hL
  change Q ≠ w at hQ
  change R ≠ w at hR
  have hdd := Nat.mul_pos hk (Nat.mul_pos hd hd)
  have hde := Nat.mul_pos hk (Nat.mul_pos hd he)
  have hee := Nat.mul_pos hk (Nat.mul_pos he he)
  have hLn : L < n := by dsimp [L]; omega
  have hnQ : n < Q := by dsimp [Q]; omega
  have hQR : Q < R := by dsimp only [R]; omega
  have hLQ := hLn.trans hnQ
  have hnR := hnQ.trans hQR
  have hLR := hLn.trans hnR
  refine makerWinsWithin_succ_of_move Q (by simp [hnQ.ne']) (by simp [hQ]) fun v _ _ _ ↦ ?_
  by_cases hv : v = L
  · subst v
    refine makerWinsWithin_succ_of_move R (by simp [hQR.ne', hnR.ne'])
      (by simp [hLR.ne', hR]) fun _ _ _ _ ↦ ?_
    change ContainsCopy {a, a + d, a + d + e} (insert R (insert Q {n}))
    refine containsCopy_triple (Nat.mul_pos hk he) (x := n) (y := Q) (z := R) ?_ ?_
      (by simp) (by simp) (by simp)
    · dsimp [Q]; ring
    · dsimp only [R]; ring
  · refine makerWinsWithin_succ_of_move L (by simp [hLQ.ne, hLn.ne])
      (by simp [Ne.symm hv, hL]) fun _ _ _ _ ↦ ?_
    change ContainsCopy {a, a + d, a + d + e} (insert L (insert Q {n}))
    refine containsCopy_triple (Nat.mul_pos hk hd) (x := L) (y := n) (z := Q) ?_ ?_
      (by simp) (by simp) (by simp)
    · dsimp [L]
      rw [Nat.mul_assoc k d d, Nat.sub_add_cancel hn]
    · dsimp [Q]; ring

private theorem makerWinsWithin_triple (a d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    MakerWinsWithin {a, a + d, a + d + e} 3 ∅ ∅ := by
  let A := d * d
  let D := d * e
  let E := e * e
  let k := e + 2
  let n := k * A
  have hA : 0 < A := Nat.mul_pos hd hd
  have hD : 0 < D := Nat.mul_pos hd he
  have hE : 0 < E := Nat.mul_pos he he
  have hk : 1 < k := by dsimp [k]; omega
  have hAn : A < n := by
    have h := Nat.mul_lt_mul_of_pos_right hk hA
    simpa only [one_mul, n] using h
  have hnD : D + E < k * D := by
    have hle : e ≤ D := by
      simpa only [D, one_mul] using Nat.mul_le_mul_right e (show 1 ≤ d by omega)
    have heD : E ≤ e * D := Nat.mul_le_mul_left e hle
    have eq : k * D = e * D + D + D := by dsimp only [k]; ring
    omega
  have hpos : 0 < k * E := Nat.mul_pos (by omega) hE
  refine makerWinsWithin_succ_of_move n (by simp) (by simp) fun w _ _ _ ↦ ?_
  by_cases hb : w = n - A ∨ w = n + D ∨ w = n + D + E
  · apply makerWinsWithin_triple_of_root a d e k n w hd he (by omega) (by rfl)
    · change n - k * A ≠ w
      intro h
      change n - n = w at h
      rcases hb with h' | h' | h' <;> omega
    · change n + k * D ≠ w
      intro h
      rcases hb with h' | h' | h' <;> omega
    · change n + k * D + k * E ≠ w
      intro h
      rcases hb with h' | h' | h' <;> omega
  · apply makerWinsWithin_triple_of_root a d e 1 n w hd he (by decide)
    · change 1 * A ≤ n
      omega
    · change n - 1 * A ≠ w
      intro h
      exact hb (Or.inl (by omega))
    · change n + 1 * D ≠ w
      intro h
      exact hb (Or.inr (Or.inl (by omega)))
    · change n + 1 * D + 1 * E ≠ w
      intro h
      exact hb (Or.inr (Or.inr (by omega)))

private theorem mem_ordered {S : Finset ℕ} {n : ℕ} (h : S.card = n) {s : ℕ} :
    s ∈ S ↔ ∃ i : Fin n, S.orderEmbOfFin h i = s := by
  change s ∈ (S : Set ℕ) ↔ s ∈ Set.range (S.orderEmbOfFin h)
  rw [Finset.range_orderEmbOfFin]

private theorem exists_lt_eq_pair {S : Finset ℕ} (h : S.card = 2) :
    ∃ a b : ℕ, a < b ∧ S = {a, b} := by
  let f := S.orderEmbOfFin h
  refine ⟨f 0, f 1, f.strictMono (by decide), ?_⟩
  ext s
  rw [mem_ordered h]
  change (∃ i : Fin 2, f i = s) ↔ s ∈ ({f 0, f 1} : Finset ℕ)
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private theorem exists_lt_lt_eq_triple {S : Finset ℕ} (h : S.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ S = {a, b, c} := by
  let f := S.orderEmbOfFin h
  refine ⟨f 0, f 1, f 2, f.strictMono (by decide), f.strictMono (by decide), ?_⟩
  ext s
  rw [mem_ordered h]
  change (∃ i : Fin 3, f i = s) ↔ s ∈ ({f 0, f 1, f 2} : Finset ℕ)
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- **Maker wins the $S$-game in $|S|$ moves when $|S| \le 3$.** If $S$ is a finite set of
natural numbers with $|S| \le 3$, then, starting from the position where no number has been
claimed, Maker wins the $S$-game within $|S|$ moves.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40,
Corollary 1 (`integers-2026-A40-cor-1`). -/
public theorem makerWinsWithin_card_of_card_le_three (S : Finset ℕ)
    (hS : S.card ≤ 3) :
    MakerWinsWithin S S.card ∅ ∅ := by
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hc with h | h | h | h
  · rw [h, Finset.card_eq_zero.mp h]
    exact ⟨1, by decide, 0, by simp⟩
  · rw [h]
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    refine makerWinsWithin_succ_of_move 0 (by simp) (by simp) fun _ _ _ _ ↦ ?_
    change ContainsCopy {a} {0}
    refine ⟨1, by decide, -(a : ℤ), ?_⟩
    intro s hs
    rw [Finset.mem_singleton.mp hs]
    exact ⟨0, by simp, by simp⟩
  · rw [h]
    obtain ⟨a, b, hab, rfl⟩ := exists_lt_eq_pair h
    have he : a + (b - a) = b := by omega
    simpa only [he] using makerWinsWithin_pair a (b - a) (by omega)
  · rw [h]
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_lt_lt_eq_triple h
    have h₁ : a + (b - a) = b := by omega
    have h₂ : b + (c - b) = c := by omega
    simpa only [h₁, h₂] using makerWinsWithin_triple a (b - a) (c - b) (by omega) (by omega)

end MetaMathlibExt.FastVanDerWaerdenGame
