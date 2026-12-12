/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SubtractionGame
public import MathlibExt.GameTheory.SpragueGrundyValues
import Mathlib.Tactic

/-! # Nimbers for lower- and upper-bounded single-heap removals -/

@[expose] public section
namespace MathlibExt.GameTheory.BandSubtractionNimbers

open Finset MetaMathlibExt MetaMathlibExt.SpragueGrundy MetaMathlibExt.SpragueGrundy.SubtractionGame

/-- **Residue-block value of a heap.** With allowed removals the positive integers from $a$
through $b$, reduce the heap modulo $a+b$ and divide the residue by $a$, rounding down. The
last block in one period can have fewer than $a$ heaps. The theorem below assumes $1≤a≤b$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.2, p. 32, uses two removal intervals
starting at one. The residue-block function for arbitrary lower bounds is defined here. -/
def block (a b n : ℕ) := (n % (a + b)) / a

/-- **Legal options avoid their own block and reach every lower block.** For normal play
on a single heap, let a move remove any $s$ with $a≤s≤b$ and $s≤n$, where $1≤a≤b$. The
residue-block label of the successor cannot equal that of the original heap. Conversely,
for every smaller label at least one legal removal realizes it. This includes the incomplete
last block of a period; it does not require $a$ to divide $a+b$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.2, p. 32, gives bounded removal games.
The option characterization for a general band of move sizes is proved here. -/
theorem options (a b n : ℕ) (ha : 0 < a) (ab : a ≤ b) :
    (∀ s, a ≤ s → s ≤ b → s ≤ n → block a b (n - s) ≠ block a b n) ∧
      ∀ m < block a b n, ∃ s, a ≤ s ∧ s ≤ b ∧ s ≤ n ∧ block a b (n - s)=m := by
  let P := a + b; have pp : 0 < P := by dsimp [P]; omega
  let r := n % P; have small : r < P := Nat.mod_lt _ pp
  have rn : r ≤ n := Nat.mod_le ..
  constructor
  · intro s lo hi hn same; let u := (n - s) % P
    change u / a=r / a at same
    have uP : u < P := Nat.mod_lt _ pp
    have modEq : r = (u + s) % P := by
      dsimp [r, u]; rw [Nat.mod_add_mod, Nat.sub_add_cancel hn]
    have lb := Nat.div_mul_le_self r a; have ub := Nat.lt_mul_div_succ r ha
    have lb' := Nat.div_mul_le_self u a; have ub' := Nat.lt_mul_div_succ u ha
    rw [same] at lb' ub'; rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm a (r / a)] at ub ub'
    by_cases wrap : u + s < P
    · rw [Nat.mod_eq_of_lt wrap] at modEq; omega
    · have sh : (u + s) % P=u + s - P := by
        have e : u + s=(u + s - P) + P := by omega
        conv_lhs => rw [e, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show u + s - P < P by dsimp [P] at *; omega)]
      rw [sh] at modEq; dsimp [P] at *; omega
  · intro m lt; change m < r / a at lt
    have bound := (Nat.mul_le_mul_right a lt).trans (Nat.div_mul_le_self r a)
    rw [Nat.succ_mul] at bound
    let u := max (m * a) (r - b)
    have u₁ : m * a ≤ u := le_max_left ..; have u₂ : r - b ≤ u := le_max_right ..
    have du : u < (m + 1) * a := by
      rw [Nat.add_mul, Nat.one_mul]; dsimp [u]; apply max_lt <;> dsimp [P] at * <;> omega
    have ua : u + a ≤ r := by
      dsimp [u]; rcases le_total (m * a) (r - b) with h | h <;> simp [h] <;> omega
    refine ⟨r - u, by omega, by omega, by omega, ?_⟩
    change ((n - (r - u)) % P) / a=m
    rw [← Nat.mod_sub_of_le (show r - u ≤ n % P by dsimp [r]; omega)]
    change (r - (r - u)) / a=m; rw [show r - (r - u)=u by omega]; exact Nat.div_eq_of_lt_le u₁ du

/-- **Complete Sprague–Grundy sequence for an interval of removals.** A heap of size $n$
with legal removal sizes $a,\ldots,b$, $1≤a≤b$, is equivalent under disjunctive sum to a
Nim heap of size $\lfloor(n\bmod(a+b))/a\rfloor$. Thus the block labels describe the full
game values, not only the losing heaps. Heaps with residues smaller than $a$ have value zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.2, p. 32, asks about caps four and
five starting at one. This closed form for the full band and its Nim equivalence are proved here. -/
theorem nim_equivalence (a b : ℕ) (ha : 0 < a) (ab : a ≤ b) (n : ℕ) :
    SpragueGrundy.Equiv (game (Icc a b) n) (nimHeap (block a b n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let G := game (Icc a b) n
    obtain ⟨v, hv⟩ := sprague_grundy G
    obtain ⟨avoid, reach⟩ := spragueGrundyValue_eq_mex_options G v hv
    obtain ⟨diff, all⟩ := options a b n ha ab
    rcases lt_trichotomy v (block a b n) with low|eq|high
    · obtain ⟨s, lo, hi, hn, label⟩ := all v low
      have legal : n - s ∈ G.moves G.start :=
        mem_game_moves.mpr ⟨s, mem_Icc.mpr ⟨lo, hi⟩, by omega, hn, rfl⟩
      exact (avoid _ legal (by change SpragueGrundy.Equiv (game _ (n - s)) (nimHeap v)
                               rw [← label]; exact ih _ (by omega))).elim
    · exact eq ▸ hv
    · obtain ⟨q, hq, got⟩ := reach _ high
      obtain ⟨s, hs, pos, hn, rfl⟩ := mem_game_moves.mp hq
      obtain ⟨lo, hi⟩ := mem_Icc.mp hs
      change s ≤ n at hn
      have past := ih (n - s) (by omega)
      have same := (equiv_nimHeap_iff_eq_of_equiv_nimHeap past _).mp got
      exact (diff s lo hi hn same.symm).elim

end MathlibExt.GameTheory.BandSubtractionNimbers
