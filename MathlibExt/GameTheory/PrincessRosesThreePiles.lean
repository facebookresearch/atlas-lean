/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessRosesMex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Three-pile Princess and the Roses

For three natural pile sizes listed in non-increasing order, the Sprague–Grundy value is
encoded by the parities of the two adjacent sums. To verify the mex rule, sort the piles
before and after each move. The same permutation can sort both positions because a move
lowers each pile by at most one: in a tie, order the piles by their heights after the move.

## References

- Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, pp. 1–40, Corollary 10 (p. 7), https://zenodo.org/records/23217410/files/aag4.pdf.
  The proof here uses the mex rule directly instead of reducing to two piles via Lemma 9.
- The induction on total pile size follows `size_eq_pileValue` in
  `MathlibExt.GameTheory.PrincessRosesTwoPiles`. The simultaneous sorting argument follows
  `sort_one_two_move` in `MathlibExt.GameTheory.PrincessAndRosesSimplification`, which also
  supplies `mem_princessRoses_moves_iff`.
-/

namespace MetaMathlibExt

open SpragueGrundy

private def sortedPiles (p : Fin 3 → ℕ) : Fin 3 → ℕ := p ∘ Tuple.sortDesc p

private theorem sortedPiles_eq_self {p : Fin 3 → ℕ} (hp : Antitone p) : sortedPiles p = p := by
  have h : Antitone (p ∘ Equiv.refl (Fin 3)) := hp
  exact Tuple.unique_antitone (Tuple.antitone_sortDesc p) h

private theorem sum_sortedPiles (p : Fin 3 → ℕ) : ∑ i, sortedPiles p i = ∑ i, p i :=
  Equiv.sum_comp (Tuple.sortDesc p) p

-- Sorting a move preserves the coordinate bounds. Use the sum of the old and new
-- heights as a common sort key, then use uniqueness of the sorted tuple on both sides.
private theorem sorted_move_bounds {p q : Fin 3 → ℕ}
    (h : ∀ i, q i ≤ p i ∧ p i ≤ q i + 1) :
    ∀ i, sortedPiles q i ≤ sortedPiles p i ∧ sortedPiles p i ≤ sortedPiles q i + 1 := by
  let σ := Tuple.sortDesc fun i => p i + q i
  have ⟨hp, hq⟩ : Antitone (p ∘ σ) ∧ Antitone (q ∘ σ) := by
    constructor <;> intro i j hij
    all_goals
      have hs : p (σ j) + q (σ j) ≤ p (σ i) + q (σ i) :=
        Tuple.antitone_sortDesc (fun k => p k + q k) hij
      have hi := h (σ i)
      have hj := h (σ j)
      dsimp only [Function.comp_apply]
      omega
  have ep : p ∘ σ = sortedPiles p := Tuple.unique_antitone hp (Tuple.antitone_sortDesc p)
  have eq : q ∘ σ = sortedPiles q := Tuple.unique_antitone hq (Tuple.antitone_sortDesc q)
  intro i
  rw [← ep, ← eq]
  exact h (σ i)

-- Conversely, transport a sorted option back to the original labels.
private theorem exists_move_of_sorted_option {p r : Fin 3 → ℕ} (hr : Antitone r)
    (hm : r ∈ (princessRoses (sortedPiles p)).moves (sortedPiles p)) :
    ∃ q ∈ (princessRoses p).moves p, sortedPiles q = r := by
  obtain ⟨hb, hsum⟩ := mem_princessRoses_moves_iff.mp hm
  let σ := Tuple.sortDesc p
  let q := r ∘ σ.symm
  have hq : q ∘ σ = r := by
    ext i
    simp [q, Function.comp_apply]
  have hqsum : ∑ i, q i = ∑ i, r i := σ.symm.sum_comp r
  refine ⟨q, mem_princessRoses_moves_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    simpa [q, sortedPiles, ← show σ = Tuple.sortDesc p from rfl, Function.comp_apply] using
      hb (σ.symm i)
  · rwa [hqsum, ← sum_sortedPiles p]
  · exact (Tuple.unique_antitone (Tuple.antitone_sortDesc q) (hq.symm ▸ hr)).trans hq

private theorem antitone_three {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone (![a, b, c] : Fin 3 → ℕ) := by
  rw [Fin.antitone_iff_succ_le]
  intro i
  fin_cases i
  · exact hab
  · exact hbc

private def parityValue (a b c : ℕ) : ℕ := 2 * ((b + c) % 2) + (a + b) % 2

private def pileValue (p : Fin 3 → ℕ) : ℕ :=
  parityValue (sortedPiles p 0) (sortedPiles p 1) (sortedPiles p 2)

-- Unchanged adjacent-sum parities would require identical decrements at all
-- three coordinates, which is impossible when exactly one or two piles decrease.
private theorem pileValue_ne_of_move {p q : Fin 3 → ℕ} (h : q ∈ (princessRoses p).moves p) :
    pileValue q ≠ pileValue p := by
  obtain ⟨hb, hlo, hhi⟩ := mem_princessRoses_moves_iff.mp h
  have hb' := sorted_move_bounds hb
  rw [← sum_sortedPiles q, ← sum_sortedPiles p] at hlo hhi
  simp only [Fin.sum_univ_three] at hlo hhi
  have h₀ := hb' 0
  have h₁ := hb' 1
  have h₂ := hb' 2
  unfold pileValue parityValue
  omega

-- Lower the low bit by taking from the largest pile, the high bit by taking
-- from the two largest, or both bits by taking from the middle pile.
private theorem lower_parityValue {a b c m : ℕ} (hab : b ≤ a) (hbc : c ≤ b)
    (hm : m < parityValue a b c) :
    (b < a ∧ parityValue (a - 1) b c = m) ∨
      (c < b ∧ parityValue a (b - 1) c = m) ∨
      (c < b ∧ parityValue (a - 1) (b - 1) c = m) := by
  unfold parityValue at *
  omega

private theorem exists_move_of_lt_pileValue (p : Fin 3 → ℕ) {m : ℕ} (hm : m < pileValue p) :
    ∃ q ∈ (princessRoses p).moves p, pileValue q = m := by
  let s := sortedPiles p
  have hs : Antitone s := Tuple.antitone_sortDesc p
  have hab : s 1 ≤ s 0 := hs (by decide)
  have hbc : s 2 ≤ s 1 := hs (by decide)
  have witness (x y z : ℕ) (hxy : y ≤ x) (hyz : z ≤ y)
      (hmove : ![x, y, z] ∈ (princessRoses s).moves s) (hval : parityValue x y z = m) :
      ∃ q ∈ (princessRoses p).moves p, pileValue q = m := by
    obtain ⟨q, hq, hsort⟩ := exists_move_of_sorted_option (antitone_three hxy hyz) hmove
    exact ⟨q, hq, by simpa [pileValue, hsort] using hval⟩
  rcases lower_parityValue hab hbc hm with ⟨ha, hv⟩ | ⟨hb, hv⟩ | ⟨hb, hv⟩
  · refine witness (s 0 - 1) (s 1) (s 2) (by omega) hbc ?_ hv
    rw [mem_princessRoses_moves_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_three]
    omega
  · refine witness (s 0) (s 1 - 1) (s 2) (by omega) (by omega) ?_ hv
    rw [mem_princessRoses_moves_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_three]
    omega
  · refine witness (s 0 - 1) (s 1 - 1) (s 2) (by omega) (by omega) ?_ hv
    rw [mem_princessRoses_moves_iff]
    simp [Fin.forall_fin_succ, Fin.sum_univ_three]
    omega

private theorem equiv_nimHeap_iff_pileValue (p : Fin 3 → ℕ) (n : ℕ) :
    Equiv (princessRoses p) (nimHeap n) ↔ n = pileValue p := by
  rw [princessRoses_equiv_nimHeap_iff_mex_options]
  dsimp only
  simp_rw [← mem_princessRoses_moves_iff (s := p)]
  constructor
  · rintro ⟨havoid, hreach⟩
    rcases lt_trichotomy n (pileValue p) with h | h | h
    · obtain ⟨q, hq, hval⟩ := exists_move_of_lt_pileValue p h
      exact (havoid q hq ((equiv_nimHeap_iff_pileValue q n).mpr hval.symm)).elim
    · exact h
    · obtain ⟨q, hq, heq⟩ := hreach _ h
      exact (pileValue_ne_of_move hq ((equiv_nimHeap_iff_pileValue q _).mp heq).symm).elim
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro q hq heq
      exact pileValue_ne_of_move hq ((equiv_nimHeap_iff_pileValue q _).mp heq).symm
    · intro m hm
      obtain ⟨q, hq, hval⟩ := exists_move_of_lt_pileValue p hm
      exact ⟨q, hq, (equiv_nimHeap_iff_pileValue q m).mpr hval.symm⟩
termination_by ∑ i, p i
decreasing_by all_goals exact (mem_princessRoses_moves_iff.mp hq).2.1

/-- **Sprague–Grundy values of three-pile Princess and the Roses.** For natural numbers
$a \ge b \ge c$, the Princess and the Roses position $(a, b, c)$ is equivalent to the Nim heap
$*n$, that is, it has Sprague–Grundy value $n$, where $n = 0$ if $a$ and $b$ both have the parity
of $c$, $n = 1$ if $a$ differs from $c$ in parity and $b$ does not, $n = 2$ if $a$ and $b$ both
differ from $c$ in parity, and $n = 3$ if $b$ differs from $c$ in parity and $a$ does not.

Writing $E$ for even and $O$ for odd, the value is $0$ on $(E, E, E)$ and $(O, O, O)$, $1$ on
$(O, E, E)$ and $(E, O, O)$, $2$ on $(O, O, E)$ and $(E, E, O)$, and $3$ on $(E, O, E)$ and
$(O, E, O)$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Corollary 10 (`integers-2026-G4-cor-10`). -/
public theorem princessRoses_three_piles_equiv_nimHeap (a b c : ℕ) (hab : b ≤ a)
    (hbc : c ≤ b) :
    Equiv (princessRoses ![a, b, c])
      (nimHeap (if a % 2 = c % 2 then (if b % 2 = c % 2 then 0 else 3)
        else (if b % 2 = c % 2 then 1 else 2))) := by
  apply (equiv_nimHeap_iff_pileValue _ _).mpr
  rw [pileValue, sortedPiles_eq_self (antitone_three hab hbc)]
  change (if a % 2 = c % 2 then (if b % 2 = c % 2 then 0 else 3)
    else (if b % 2 = c % 2 then 1 else 2)) = parityValue a b c
  unfold parityValue
  split_ifs <;> omega

end MetaMathlibExt
