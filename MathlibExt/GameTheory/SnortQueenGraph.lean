/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SnortAlmostOppositionStrategy
import Mathlib.Data.Fin.Rev
import all MathlibExt.GameTheory.SnortBishopGraph

/-!
# Peaceable Queens

A half-turn pairs the remaining squares after deleting a centre line in mixed parity,
or the centre's closed neighbourhood when both sides are odd. In the latter case the
second coordinate of the half-turn is `m - 1 - y`, not `m - 1 - x` as printed.

## References

* Rylo Ashmore, Beth Ann Austin, Alfie M. Davies, Danny Dyer, and William Kellough,
  *On Graph Automorphisms Related to SNORT*, INTEGERS 26 (2026), Article G2,
  Theorem 12 (pp. 23–24).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Queen's graph.** For natural numbers $n$ and $m$, the queen's graph of the $n \times m$
board is the simple graph whose vertices are the pairs $(i, j)$ with $0 \le i < n$ and
$0 \le j < m$, in which two distinct pairs $(i, j)$ and $(i', j')$ are adjacent when $i = i'$,
or $j = j'$, or $|i - i'| = |j - j'|$; that is, when they share a row, a column or a diagonal.

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Section 5. -/
def queenGraph (n m : ℕ) : SimpleGraph (Fin n × Fin m) :=
  SimpleGraph.fromRel fun x y =>
    x.1 = y.1 ∨ x.2 = y.2 ∨ |(x.1 : ℤ) - y.1| = |(x.2 : ℤ) - y.2|

instance (n m : ℕ) : DecidableRel (queenGraph n m).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ _))

end

private theorem queenGraph_adj_iff {n m : ℕ} {x y : Fin n × Fin m} :
    (queenGraph n m).Adj x y ↔
      x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨ |(x.1 : ℤ) - y.1| = |(x.2 : ℤ) - y.2|) := by
  rw [queenGraph, SimpleGraph.fromRel_adj]
  rw [eq_comm (a := y.1) (b := x.1), eq_comm (a := y.2) (b := x.2),
    abs_sub_comm (y.1 : ℤ) x.1, abs_sub_comm (y.2 : ℤ) x.2, or_self]

private theorem queenGraph_compl_adj_iff {n m : ℕ} {x y : Fin n × Fin m} :
    (queenGraph n m)ᶜ.Adj x y ↔
      x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ |(x.1 : ℤ) - y.1| ≠ |(x.2 : ℤ) - y.2| := by
  rw [SimpleGraph.compl_adj, queenGraph_adj_iff]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨fun e => h ⟨hne, Or.inl e⟩, fun e => h ⟨hne, Or.inr (Or.inl e)⟩,
      fun e => h ⟨hne, Or.inr (Or.inr e)⟩⟩
  · rintro ⟨h₁, h₂, hd⟩
    refine ⟨fun e => h₁ (congrArg Prod.fst e), ?_⟩
    rintro ⟨_, e | e | e⟩
    · exact h₁ e
    · exact h₂ e
    · exact hd e

private def queenGraphHalfTurn (n m : ℕ) : queenGraph n m ≃g queenGraph n m :=
  ⟨Fin.revPerm.prodCongr Fin.revPerm, by
    intro x y
    change (queenGraph n m).Adj (x.1.rev, x.2.rev) (y.1.rev, y.2.rev) ↔ _
    simp only [queenGraph_adj_iff, ne_eq, Prod.ext_iff, Fin.rev_inj, abs_finRev_sub_finRev]⟩

private theorem queenGraphHalfTurn_involutive (n m : ℕ) :
    Function.Involutive (queenGraphHalfTurn n m) := fun x =>
  Prod.ext (Fin.rev_rev x.1) (Fin.rev_rev x.2)

private theorem fin_eq_center_of_rev_eq_self {n : ℕ} {x c : Fin n} (hc : (c : ℕ) = n / 2)
    (hx : x.rev = x) : x = c := by
  rcases Nat.even_or_odd n with h | h
  · exact (finRev_ne_self_of_even h x hx).elim
  · exact Fin.ext (((finRev_eq_self_iff_of_odd h x).mp hx).trans hc.symm)

private theorem queenGraph_isAlmostOpposable_of_mixed {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hpar : (Odd n ∧ Even m) ∨ (Even n ∧ Odd m)) : IsAlmostOpposable (queenGraph n m) := by
  let u : Fin n × Fin m := (⟨n / 2, by omega⟩, ⟨m / 2, by omega⟩)
  -- The even coordinate has no fixed point, so this union is just the odd side's centre line.
  let S : Set (Fin n × Fin m) := {x | x.1.rev = x.1 ∨ x.2.rev = x.2}
  have hu : u ∈ S := by
    change u.1.rev = u.1 ∨ u.2.rev = u.2
    rcases hpar with ⟨ho, _⟩ | ⟨_, ho⟩
    · exact Or.inl ((finRev_eq_self_iff_of_odd ho u.1).mpr rfl)
    · exact Or.inr ((finRev_eq_self_iff_of_odd ho u.2).mpr rfl)
  refine ⟨u, S, hu, ?_, ?_⟩
  · intro x hx
    change x.1.rev = x.1 ∨ x.2.rev = x.2 at hx
    rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet]
    by_cases he : u = x
    · exact Or.inl he.symm
    exact Or.inr (queenGraph_adj_iff.mpr ⟨he, hx.elim
      (fun h => Or.inl (fin_eq_center_of_rev_eq_self (c := u.1) rfl h).symm)
      (fun h => Or.inr (Or.inl (fin_eq_center_of_rev_eq_self (c := u.2) rfl h).symm))⟩)
  · obtain ⟨f, hf, _⟩ := (exists_compatible_opposition_iff (S := S)
      (queenGraphHalfTurn_involutive n m)).mpr (fun x hx => by
        change ¬ (x.1.rev = x.1 ∨ x.2.rev = x.2) at hx
        constructor
        · change ¬ (x.1.rev.rev = x.1.rev ∨ x.2.rev.rev = x.2.rev)
          simpa only [Fin.rev_rev, eq_comm] using hx
        · apply queenGraph_compl_adj_iff.mpr
          change x.1 ≠ x.1.rev ∧ x.2 ≠ x.2.rev ∧
            |(x.1 : ℤ) - x.1.rev| ≠ |(x.2 : ℤ) - x.2.rev|
          obtain ⟨hx₁, hx₂⟩ := not_or.mp hx
          refine ⟨Ne.symm hx₁, Ne.symm hx₂, ?_⟩
          -- The displacements `2 * x + 1 - n` and `2 * y + 1 - m` have opposite parity.
          intro hd
          have h₁ := intCast_finRev x.1
          have h₂ := intCast_finRev x.2
          rcases hpar with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ <;>
            rcases abs_eq_abs.mp hd with he | he <;> omega)
    exact ⟨f, hf⟩

private theorem queenGraph_isAlmostOpposable_of_odd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hno : Odd n) (hmo : Odd m) : IsAlmostOpposable (queenGraph n m) := by
  let u : Fin n × Fin m := (⟨n / 2, by omega⟩, ⟨m / 2, by omega⟩)
  let S := insert u ((queenGraph n m).neighborSet u)
  let f := queenGraphHalfTurn n m
  have hu₁ : u.1.rev = u.1 := (finRev_eq_self_iff_of_odd hno u.1).mpr rfl
  have hu₂ : u.2.rev = u.2 := (finRev_eq_self_iff_of_odd hmo u.2).mpr rfl
  have hfu : f u = u := Prod.ext hu₁ hu₂
  have houtside (x : Fin n × Fin m) : x ∉ S ↔ (queenGraph n m)ᶜ.Adj x u := by
    dsimp only [S]
    rw [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, SimpleGraph.compl_adj, not_or,
      (queenGraph n m).adj_comm u x]
  refine ⟨u, S, Set.mem_insert u _, subset_rfl, ?_⟩
  obtain ⟨g, hg, _⟩ := (exists_compatible_opposition_iff (S := S)
    (queenGraphHalfTurn_involutive n m)).mpr (fun x hx => by
      have hxu := (houtside x).mp hx
      refine ⟨(houtside (f x)).mpr ?_, queenGraph_compl_adj_iff.mpr ?_⟩
      · rw [← hfu, SimpleGraph.compl_adj]
        obtain ⟨hne, hnadj⟩ := (SimpleGraph.compl_adj _ _ _).mp hxu
        exact ⟨fun e => hne (f.injective e), fun e => hnadj (f.map_adj_iff.mp e)⟩
      · obtain ⟨hx₁, hx₂, hd⟩ := queenGraph_compl_adj_iff.mp hxu
        change x.1 ≠ x.1.rev ∧ x.2 ≠ x.2.rev ∧
          |(x.1 : ℤ) - x.1.rev| ≠ |(x.2 : ℤ) - x.2.rev|
        refine ⟨fun h => hx₁ (fin_eq_center_of_rev_eq_self rfl h.symm),
          fun h => hx₂ (fin_eq_center_of_rev_eq_self rfl h.symm), ?_⟩
        rw [abs_sub_finRev_of_center hu₁, abs_sub_finRev_of_center hu₂]
        omega)
  exact ⟨g, hg⟩

/-- **First player wins Peaceable Queens on boards with an odd side.** Let $n \ge 1$ and
$m \ge 1$ be natural numbers such that $n$ or $m$ is odd. Then the first player wins Snort on the
queen's graph of the $n \times m$ board (the Peaceable Queens game).

Source: Ashmore, Austin, Davies, Dyer, Kellough, *On Graph Automorphisms
Related to SNORT*, INTEGERS 26 (2026), Article G2, Theorem 12. -/
public theorem snortFirstPlayerWins_queenGraph (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (h : Odd n ∨ Odd m) : SnortFirstPlayerWins (queenGraph n m) := by
  apply snortFirstPlayerWins_of_isAlmostOpposable
  rcases h with hno | hmo
  · rcases Nat.even_or_odd m with hme | hmo
    · exact queenGraph_isAlmostOpposable_of_mixed hn hm (Or.inl ⟨hno, hme⟩)
    · exact queenGraph_isAlmostOpposable_of_odd hn hm hno hmo
  · rcases Nat.even_or_odd n with hne | hno
    · exact queenGraph_isAlmostOpposable_of_mixed hn hm (Or.inr ⟨hne, hmo⟩)
    · exact queenGraph_isAlmostOpposable_of_odd hn hm hno hmo

end MetaMathlibExt
