/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrincessAndRosesSimplification

/-!
# Four-pile Princess and the Roses reduces to P&R Helper

On sorted piles, subtract the third pile height from each of the two largest and add the
smallest. Together with the smallest pile these coordinates carry the seven simplified moves
to the seven helper moves, in both directions. Matching moves in the game sum proves equivalence.

## References

* Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*, INTEGERS 26 (2026),
  Article G4, Section 3.1, Theorem 12.
-/

namespace MetaMathlibExt

@[expose] public section

open SpragueGrundy

/-- **Moves of P&R Helper.** The list of the seven moves of P&R Helper on a position $[x, y, z]$,
each given as the triple of amounts removed from $(x, y, z)$: in order, $(1, 1, 1)$, $(1, 0, 0)$,
$(1, 2, 1)$, $(1, 1, 2)$, $(0, 1, 0)$, $(0, 1, 1)$ and $(0, 0, 1)$. As changes to the position
these are $(-1, -1, -1)$, $(-1, 0, 0)$, $(-1, -2, -1)$, $(-1, -1, -2)$, $(0, -1, 0)$,
$(0, -1, -1)$ and $(0, 0, -1)$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 3.1. -/
public def princessRosesHelperMoveList : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 1), (1, 0, 0), (1, 2, 1), (1, 1, 2), (0, 1, 0), (0, 1, 1), (0, 0, 1)]

/-- **Options in P&R Helper.** The P&R Helper game is played on triples of natural numbers with
the seven moves that subtract $(1, 1, 1)$, $(1, 0, 0)$, $(1, 2, 1)$, $(1, 1, 2)$, $(0, 1, 0)$,
$(0, 1, 1)$ or $(0, 0, 1)$. The options of a position $(x, y, z)$ are the triples
$(x - u, y - v, z - w)$ for those moves $(u, v, w)$ with $u \le x$, $v \le y$, $w \le z$ and
$x - u \le y - v \le z - w$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 3.1. -/
public def princessRosesHelperMoves (p : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (princessRosesHelperMoveList.toFinset.filter fun m =>
      m.1 ≤ p.1 ∧ m.2.1 ≤ p.2.1 ∧ m.2.2 ≤ p.2.2 ∧ p.1 - m.1 ≤ p.2.1 - m.2.1 ∧
        p.2.1 - m.2.1 ≤ p.2.2 - m.2.2).image
    fun m => (p.1 - m.1, p.2.1 - m.2.1, p.2.2 - m.2.2)

/-- **Characterization of P&R Helper options.** For natural numbers $x, y, z, x', y', z'$, the
position $[x', y', z']$ is an option of the P&R Helper position $[x, y, z]$ if and only if
$x' \le x$, $y' \le y$, $z' \le z$, $x' \le y' \le z'$, and the amounts removed
$(x - x', y - y', z - z')$ form one of the seven P&R Helper moves $(1, 1, 1)$, $(1, 0, 0)$,
$(1, 2, 1)$, $(1, 1, 2)$, $(0, 1, 0)$, $(0, 1, 1)$ and $(0, 0, 1)$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 3.1. -/
public theorem mem_princessRosesHelperMoves {x y z x' y' z' : ℕ} :
    (x', y', z') ∈ princessRosesHelperMoves (x, y, z) ↔
      x' ≤ x ∧ y' ≤ y ∧ z' ≤ z ∧ x' ≤ y' ∧ y' ≤ z' ∧
        (x - x', y - y', z - z') ∈ princessRosesHelperMoveList := by
  simp only [princessRosesHelperMoves, Finset.mem_image, Finset.mem_filter,
    List.mem_toFinset, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨m₁, m₂, m₃, ⟨hm, h₁, h₂, h₃, h₄, h₅⟩, rfl, rfl, rfl⟩
    rw [Nat.sub_sub_self h₁, Nat.sub_sub_self h₂, Nat.sub_sub_self h₃]
    exact ⟨by omega, by omega, by omega, h₄, h₅, hm⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, hm⟩
    exact ⟨x - x', y - y', z - z', ⟨hm, by omega⟩, by omega⟩

/-- **P&R Helper moves decrease the coordinate sum.** For all triples $(x, y, z)$ and
$(x', y', z')$ of natural numbers, if $(x', y', z')$ is an option of $(x, y, z)$ in the P&R Helper
game, then $x' + y' + z' < x + y + z$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 3.1. -/
public theorem princessRosesHelperMoves_rank_lt {p q : ℕ × ℕ × ℕ}
    (h : q ∈ princessRosesHelperMoves p) : q.1 + q.2.1 + q.2.2 < p.1 + p.2.1 + p.2.2 := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨x', y', z'⟩ := q
  have := mem_princessRosesHelperMoves.mp h
  simp only [princessRosesHelperMoveList, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at this
  change x' + y' + z' < x + y + z
  omega

/-- **The P&R Helper game.** For a triple $p$ of natural numbers, P&R Helper started at $p$ is
the impartial game whose positions are the triples $(x, y, z)$ of natural numbers, whose options
from $(x, y, z)$ are the triples $(x - u, y - v, z - w)$ for $(u, v, w)$ among $(1, 1, 1)$,
$(1, 0, 0)$, $(1, 2, 1)$, $(1, 1, 2)$, $(0, 1, 0)$, $(0, 1, 1)$ and $(0, 0, 1)$ with $u \le x$,
$v \le y$, $w \le z$ and $x - u \le y - v \le z - w$, whose rank is $x + y + z$, and which
starts at $p$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 3.1. -/
public def princessRosesHelper (p : ℕ × ℕ × ℕ) : ImpartialGame where
  Pos := ℕ × ℕ × ℕ
  eqDec := inferInstance
  moves := princessRosesHelperMoves
  rank := fun q => q.1 + q.2.1 + q.2.2
  rank_lt := fun _ _ h => princessRosesHelperMoves_rank_lt h
  start := p

-- Write the sorted piles as (z + n, y + n, x + n, x), where n is the gap
-- between the two smallest piles. The helper forgets precisely this gap.
private abbrev liftPiles (x y z n : ℕ) : ℕ × ℕ × ℕ × ℕ := (z + n, y + n, x + n, x)

-- If a move removes k and l from the two smallest piles, the forgotten gap
-- grows by l - k. Add this increment to each of the two largest removals.
private def helperStep (m : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let gap := m.2.2.2 - m.2.2.1
  (m.2.2.2, m.2.1 + gap, m.1 + gap)

private theorem third_le_fourth :
    ∀ m ∈ simplifiedPrincessRosesMoveList, m.2.2.1 ≤ m.2.2.2 := by decide

private theorem helperMoveList_iff (m : ℕ × ℕ × ℕ) :
    m ∈ princessRosesHelperMoveList ↔ ∃ r ∈ simplifiedPrincessRosesMoveList, helperStep r = m := by
  have h : princessRosesHelperMoveList.toFinset =
      simplifiedPrincessRosesMoveList.toFinset.image helperStep := by decide
  simpa only [Finset.mem_image, List.mem_toFinset] using Finset.ext_iff.mp h m

private theorem project_move {x y z n x' y' z' n' : ℕ} (hxy : x' ≤ y') (hyz : y' ≤ z')
    (h : liftPiles x' y' z' n' ∈ simplifiedPrincessRosesMoves (liftPiles x y z n)) :
    (x', y', z') ∈ princessRosesHelperMoves (x, y, z) := by
  obtain ⟨ha, hb, hc, hd, _, _, _, hm⟩ := mem_simplifiedPrincessRosesMoves.mp h
  have hk := third_le_fourth _ hm
  change x + n - (x' + n') ≤ x - x' at hk
  apply mem_princessRosesHelperMoves.mpr
  refine ⟨hd, by omega, by omega, hxy, hyz, (helperMoveList_iff _).mpr ⟨_, hm, ?_⟩⟩
  simp only [helperStep, Prod.mk.injEq, true_and]
  exact ⟨by omega, by omega⟩

private theorem lift_move {x y z x' y' z' : ℕ} (n : ℕ)
    (h : (x', y', z') ∈ princessRosesHelperMoves (x, y, z)) :
    ∃ n', liftPiles x' y' z' n' ∈ simplifiedPrincessRosesMoves (liftPiles x y z n) := by
  obtain ⟨hx, hy, hz, hxy, hyz, hm⟩ := mem_princessRosesHelperMoves.mp h
  obtain ⟨⟨i, j, k, l⟩, hr, heq⟩ := (helperMoveList_iff _).mp hm
  have hkl : k ≤ l := third_le_fourth _ hr
  simp only [helperStep, Prod.mk.injEq] at heq
  let n' := n + (l - k)
  have hstep : (z + n - (z' + n'), y + n - (y' + n'), x + n - (x' + n'), x - x') =
      (i, j, k, l) := by
    simp only [Prod.mk.injEq, n']
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hlegal := hstep.symm ▸ hr
  refine ⟨n', mem_simplifiedPrincessRosesMoves.mpr ⟨?_, ?_, ?_, hx, ?_, ?_, ?_, hlegal⟩⟩
  all_goals dsimp only [n']; omega

private theorem exists_liftPiles_of_move {x y z n : ℕ} {q : ℕ × ℕ × ℕ × ℕ}
    (hq : q ∈ simplifiedPrincessRosesMoves (liftPiles x y z n)) :
    ∃ x' y' z' n', x' ≤ y' ∧ y' ≤ z' ∧ q = liftPiles x' y' z' n' := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨_, _, _, _, hba, hcb, hdc, _⟩ := mem_simplifiedPrincessRosesMoves.mp hq
  refine ⟨d, b - (c - d), a - (c - d), c - d, by omega, by omega, ?_⟩
  simp only [liftPiles, Prod.mk.injEq, and_true]
  exact ⟨by omega, by omega, by omega⟩

-- In the sum of the two games, answer on the other board and restore the
-- correspondence. Fix the ambient games while inducting on the helper rank.
private theorem isP_liftPiles_sum (l : ℕ × ℕ × ℕ × ℕ) (r : ℕ × ℕ × ℕ)
    (x y z n : ℕ) :
    IsP (gameSum (simplifiedPrincessRoses l) (princessRosesHelper r))
      (liftPiles x y z n, (x, y, z)) := by
  let G := simplifiedPrincessRoses l
  let H := princessRosesHelper r
  refine (isP_iff _ _).mpr ?_
  intro v hv hP
  rcases (mem_gameSum_moves_iff G H _ _ v).mp hv with ⟨q, hq, rfl⟩ | ⟨⟨x', y', z'⟩, hm, rfl⟩
  · obtain ⟨x', y', z', n', hxy, hyz, rfl⟩ := exists_liftPiles_of_move hq
    have hm := project_move hxy hyz hq
    exact (isP_iff _ _).mp hP _ ((mem_gameSum_moves_iff G H _ _ _).mpr (.inr ⟨_, hm, rfl⟩))
      (isP_liftPiles_sum l r x' y' z' n')
  · obtain ⟨n', hq⟩ := lift_move n hm
    exact (isP_iff _ _).mp hP _ ((mem_gameSum_moves_iff G H _ _ _).mpr (.inl ⟨_, hq, rfl⟩))
      (isP_liftPiles_sum l r x' y' z' n')
termination_by x + y + z
decreasing_by all_goals exact princessRosesHelperMoves_rank_lt hm

/-- **Four-pile P&R reduces to P&R Helper.** For natural numbers $a \ge b \ge c \ge d$, the
Princess and the Roses position $(a, b, c, d)$ is equivalent to the P&R Helper position
$[d, b - c + d, a - c + d]$; that is, the two have the same Sprague–Grundy value.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Theorem 12 (`integers-2026-G4-thm-12`). -/
public theorem princessRoses_equiv_princessRosesHelper (a b c d : ℕ) (hab : b ≤ a)
    (hbc : c ≤ b) (hcd : d ≤ c) :
    Equiv (princessRoses ![a, b, c, d]) (princessRosesHelper (d, b - c + d, a - c + d)) := by
  have h₁ := princessRoses_equiv_simplifiedPrincessRoses a b c d 0 hab hbc hcd
  simp only [Nat.add_zero] at h₁
  have hlift : liftPiles d (b - c + d) (a - c + d) (c - d) = (a, b, c, d) := by
    simp only [liftPiles, Prod.mk.injEq, and_true]
    exact ⟨by omega, by omega, by omega⟩
  have h₂ : Equiv (simplifiedPrincessRoses (a, b, c, d))
      (princessRosesHelper (d, b - c + d, a - c + d)) := by
    apply (impartialGame_equiv_iff_isP_gameSum _ _).mpr
    change IsP (gameSum (simplifiedPrincessRoses (a, b, c, d))
      (princessRosesHelper (d, b - c + d, a - c + d))) ((a, b, c, d), (d, b - c + d, a - c + d))
    simpa only [hlift] using isP_liftPiles_sum (a, b, c, d) (d, b - c + d, a - c + d)
      d (b - c + d) (a - c + d) (c - d)
  exact fun K => (h₁ K).trans (h₂ K)

end

end MetaMathlibExt
