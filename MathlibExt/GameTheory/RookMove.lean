/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SpragueGrundyValues
import MathlibExt.GameTheory.SpragueGrundyZero
import MathlibExt.GameTheory.BoutonNim
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.LawfulXor.Basic
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Tactic.FinCases

@[expose] public section

namespace MathlibExt.GameTheory.RookMove

open MetaMathlibExt MetaMathlibExt.SpragueGrundy

/-- **Northwest rook game.** From $(r,c)$ a rook can move to any square strictly above it in
column $c$ or strictly to its left in row $r$. The player with no move loses. Coordinates are
numbered from zero at the northwest corner; the starting coordinates bound the reachable board.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes, 8 September 2016, §1.12, pp. 27–29, Figures 1.1–1.2. -/
def game (r c : ℕ) : ImpartialGame where
  Pos := ℕ × ℕ
  eqDec := inferInstance
  moves p := ((Finset.range p.1).image fun u => (u, p.2)) ∪
    ((Finset.range p.2).image fun v => (p.1, v))
  rank p := p.1 + p.2
  rank_lt p q h := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at h
    rcases h with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩ <;> dsimp <;> omega
  start := (r, c)

private theorem options (r c : ℕ) (p : ℕ × ℕ) : p ∈ (game r c).moves (game r c).start ↔
    (∃ u < r, (u, c) = p) ∨ (∃ v < c, (r, v) = p) := by
  change p ∈ ((Finset.range r).image fun u => (u, c)) ∪ ((Finset.range c).image fun v => (r, v)) ↔ _
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]

private theorem smaller {r c m : ℕ} (hm : m < r ^^^ c) :
    (∃ u < r, u ^^^ c = m) ∨ (∃ v < c, r ^^^ v = m) := by
  have hn : [r, c, m].foldl Nat.xor 0 ≠ 0 := by simpa [Nat.xor_eq_zero_iff] using hm.ne'
  obtain ⟨i, y, hy, he⟩ := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions _).2 hn
  change Fin 3 at i
  fin_cases i
  · left; exact ⟨y, hy, by simpa [Nat.xor_eq_zero_iff] using he⟩
  · right; exact ⟨y, hy, by simpa [Nat.xor_eq_zero_iff] using he⟩
  · have h : r ^^^ c = y := by simpa [Nat.xor_eq_zero_iff] using he
    change y < m at hy; omega

private theorem value (r c : ℕ) : Equiv (game r c) (nimHeap (r ^^^ c)) := by
  obtain ⟨n, hn⟩ := sprague_grundy (game r c)
  have mx := spragueGrundyValue_eq_mex_options _ _ hn
  suffices n = r ^^^ c by rwa [← this]
  rcases lt_trichotomy n (r ^^^ c) with h | h | h
  · obtain ⟨u, hu, e⟩ | ⟨v, hv, e⟩ := smaller h
    · exfalso; apply mx.1 (u, c) ((options ..).2 (Or.inl ⟨u, hu, rfl⟩))
      change Equiv (game u c) (nimHeap n); rw [← e]; exact value u c
    · exfalso; apply mx.1 (r, v) ((options ..).2 (Or.inr ⟨v, hv, rfl⟩))
      change Equiv (game r v) (nimHeap n); rw [← e]; exact value r v
  · exact h
  · obtain ⟨p, hp, eqv⟩ := mx.2 _ h
    rcases (options _ _ _).mp hp with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    · have e := (equiv_nimHeap_iff_eq_of_equiv_nimHeap (value u c) _).mp eqv
      exact (hu.ne (Nat.xor_left_inj.mp e).symm).elim
    · have e := (equiv_nimHeap_iff_eq_of_equiv_nimHeap (value r v) _).mp eqv
      exact (hv.ne (Nat.xor_right_inj.mp e).symm).elim
termination_by r + c
decreasing_by all_goals omega

/-- **Rook moves have coordinate nim-sum.** A rook starting at $(r,c)$ has the same value in
any disjunctive sum as a single Nim heap of size $r\mathbin{\mathrm{xor}}c$. Without any
additional summand it is a losing position precisely when $r=c$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes, 8 September 2016, §1.12, pp. 27–29, in particular the discussion after Figure 1.2. -/
theorem position_value (r c : ℕ) : Equiv (game r c) (nimHeap (r ^^^ c)) ∧
    (IsP (game r c) (game r c).start ↔ r = c) :=
  ⟨value r c, (isP_start_iff_of_equiv_nimHeap _ _ (value r c)).trans Nat.xor_eq_zero_iff⟩

end MathlibExt.GameTheory.RookMove
