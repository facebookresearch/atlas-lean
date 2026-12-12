/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Games.Go.Rules

@[expose] public section

/-! Exact counting of stones and monochromatically bounded empty regions.
No life/death oracle is used: the input board is counted as it stands. -/
namespace Go
namespace Board
variable {rows cols : Nat}

/-- An empty region belongs to `c` precisely when its stone boundary is nonempty
and every boundary stone has color `c`. Board edges are not stones. -/
def territory (b : Board rows cols) (c : Color) : Finset (Point rows cols) :=
  Finset.univ.filter fun p => b p = none ∧
    (∃ q, b q = some c ∧ ∃ r ∈ b.component p, Adjacent r q) ∧
    (∀ q, (∃ r ∈ b.component p, Adjacent r q) → b q ≠ some c.other)

def stones (b : Board rows cols) (c : Color) : Finset (Point rows cols) :=
  Finset.univ.filter fun p => b p = some c

@[simp] theorem mem_territory (b : Board rows cols) (c : Color) (p : Point rows cols) :
    p ∈ b.territory c ↔ b p = none ∧
      (∃ q, b q = some c ∧ ∃ r ∈ b.component p, Adjacent r q) ∧
      (∀ q, (∃ r ∈ b.component p, Adjacent r q) → b q ≠ some c.other) := by
  simp [territory]

theorem territory_empty_point (b : Board rows cols) {c : Color} {p : Point rows cols}
    (h : p ∈ b.territory c) : b p = none := (b.mem_territory c p).mp h |>.1

theorem territory_disjoint (b : Board rows cols) (c : Color) :
    Disjoint (b.territory c) (b.territory c.other) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨_, _, only⟩ := (b.mem_territory c p).mp hp
  obtain ⟨_, ⟨q, color, boundary⟩, _⟩ := (b.mem_territory c.other p).mp hq
  exact only q boundary color

end Board

/-- Captured stones of each color, including pass stones and agreed dead stones.
`black` counts Black's prisoners, i.e. removed White stones. -/
structure Prisoners where
  black : Nat := 0
  white : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def Prisoners.add (p : Prisoners) (c : Color) (n : Nat) : Prisoners :=
  match c with
  | .black => { p with black := p.black + n }
  | .white => { p with white := p.white + n }

def Prisoners.get (p : Prisoners) : Color → Nat
  | .black => p.black
  | .white => p.white

/-- `neutral` is an explicit agreement parameter, used only for territory scoring
(e.g. seki eye points). It does not infer Japanese life/death. -/
def rawScore {rows cols : Nat} (r : Rules) (b : Board rows cols) (p : Prisoners)
    (neutral : Finset (Point rows cols)) (c : Color) : Nat :=
  match r.scoring with
  | .area => (b.stones c).card + (b.territory c).card
  | .territory => (b.territory c \ neutral).card + p.get c

/-- Twice Black's signed margin. Exact integer arithmetic, including half-point komi. -/
def margin2 {rows cols : Nat} (r : Rules) (b : Board rows cols) (p : Prisoners)
    (neutral : Finset (Point rows cols) := ∅) : Int :=
  2 * ((rawScore r b p neutral .black : Int) - rawScore r b p neutral .white) - r.komi2

end Go
