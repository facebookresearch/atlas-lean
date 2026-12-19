/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Fixed-turnout support counts for three pairwise contests -/

@[expose] public section
namespace MathlibExt.GameTheory.TriangleBallotCounts

/-- **Realizable cyclic support triple.** On three candidates count votes on the comparisons
$A>B$, $B>C$, and $C>A$, in that order. Each of the six strict rankings contributes one
or two of these comparisons. A profile consists of exactly $n$ such ballots, with repeats
allowed; the empty profile has three zero counts. The constructors distinguish all six
rankings, including cyclic rotations of the two possible ballot types.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 13.1, p. 216, exhibits a pairwise cycle.
This fixed-turnout count representation is defined here. -/
inductive Profile : ℕ → ℕ → ℕ → ℕ → Prop
  | empty : Profile 0 0 0 0
  | x {n a b c} : Profile n a b c → Profile (n + 1) (a + 1) b c
  | y {n a b c} : Profile n a b c → Profile (n + 1) a (b + 1) c
  | z {n a b c} : Profile n a b c → Profile (n + 1) a b (c + 1)
  | xy {n a b c} : Profile n a b c → Profile (n + 1) (a + 1) (b + 1) c
  | yz {n a b c} : Profile n a b c → Profile (n + 1) a (b + 1) (c + 1)
  | zx {n a b c} : Profile n a b c → Profile (n + 1) (a + 1) b (c + 1)

private def fits (n a b c : ℕ) := a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ n ≤ a + b + c ∧ a + b + c ≤ 2 * n

/-- **Exact integer criterion at a prescribed electorate size.** Nonnegative integer
supports $a,b,c$ around the directed triangle are realized by exactly $n$ strict ballots
if and only if no coordinate exceeds $n$ and $n≤a+b+c≤2n$. There is no parity restriction
on the support counts themselves. The test covers zero voters and every boundary face.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 13.1, p. 216, illustrates a strict cycle.
The fixed-size realization criterion is proved here. -/
theorem counts_iff (n a b c : ℕ) : Profile n a b c ↔
    a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ n ≤ a + b + c ∧ a + b + c ≤ 2 * n := by
  change _ ↔ fits n a b c; constructor
  · intro h; induction h <;> simp only [fits] at * <;> omega
  · induction n generalizing a b c with
    | zero => intro h; dsimp [fits] at h; obtain ⟨rfl, rfl, rfl⟩ : a=0 ∧ b=0 ∧ c=0 := by omega
              exact .empty
    | succ n ih =>
      intro h
      have options : (0 < a ∧ fits n (a - 1) b c) ∨ (0 < b ∧ fits n a (b - 1) c) ∨
          (0 < c ∧ fits n a b (c - 1)) ∨ (0 < a ∧ 0 < b ∧ fits n (a - 1) (b - 1) c) ∨
          (0 < b ∧ 0 < c ∧ fits n a (b - 1) (c - 1)) ∨
          (0 < a ∧ 0 < c ∧ fits n (a - 1) b (c - 1)) := by
        simp only [fits] at *; omega
      rcases options with ⟨p, e⟩|⟨p, e⟩|⟨p, e⟩|⟨p, q, e⟩|⟨p, q, e⟩|⟨p, q, e⟩
      · simpa [Nat.sub_add_cancel p] using (Profile.x (ih _ _ _ e))
      · simpa [Nat.sub_add_cancel p] using (Profile.y (ih _ _ _ e))
      · simpa [Nat.sub_add_cancel p] using (Profile.z (ih _ _ _ e))
      · simpa [Nat.sub_add_cancel p, Nat.sub_add_cancel q] using (Profile.xy (ih _ _ _ e))
      · simpa [Nat.sub_add_cancel p, Nat.sub_add_cancel q] using (Profile.yz (ih _ _ _ e))
      · simpa [Nat.sub_add_cancel p, Nat.sub_add_cancel q] using (Profile.zx (ih _ _ _ e))

/-- **Simultaneous lower quotas on three comparisons.** Given $n$ voters, there is a strict
profile meeting lower targets $u,v,w$ on the three cyclic orientations precisely when each
target is at most $n$ and their sum is at most $2n$. The inequality permits ties at the
targets. Strict majorities can be requested by setting the corresponding quota to one more
than half of $n$ rounded down.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Figure 13.1, p. 216, illustrates the three
contests. The quota-feasibility test is proved here. -/
theorem quotas (n u v w : ℕ) : (∃ a b c, Profile n a b c ∧ u ≤ a ∧ v ≤ b ∧ w ≤ c) ↔
    u ≤ n ∧ v ≤ n ∧ w ≤ n ∧ u + v + w ≤ 2 * n := by
  constructor
  · rintro ⟨a, b, c, h, i, j, k⟩; have := (counts_iff ..).1 h; omega
  · rintro ⟨i, j, k, s⟩
    refine ⟨u, v, max w (n - u - v), (counts_iff ..).2 ?_, by omega, by omega, le_max_left ..⟩
    simp only [max_def]; split_ifs <;> omega

end MathlibExt.GameTheory.TriangleBallotCounts
