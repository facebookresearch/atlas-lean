/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Deletion depth of a weakly defeated minimax winner -/

@[expose] public section
namespace MathlibExt.GameTheory.MinimaxLoserDepth

/-- **Signed majority margin for a central name and three blocs of clones.** For
$k≥1$ there are $k$ names in each bloc, plus a central candidate. Rotate the bloc order
$012$ through its three cyclic positions. For each rotation insert the center after the
first bloc on one ballot and after the second on two ballots. Duplicate every ballot
with the internal order of every bloc reversed. The two copies cancel within-bloc
comparisons, so those margins are zero. Across blocs the two copies agree. Here `none`
denotes the center, and a pair denotes a bloc and one of its names.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, defines voting
from rankings. The cyclic strict ballots and their margins are defined here. -/
def margin {k : ℕ} (i j : Option (Fin 3 × Fin k)) : ℤ :=
  let rank := fun (r : Fin 3) (late : Bool) (c : Option (Fin 3 × Fin k)) =>
    match c with
    | none => if late then 3 else 1
    | some (g, _) => 2 * ((g - r).val)
  let cmp := fun r late => if rank r late i<rank r late j then (2:ℤ)
    else if rank r late j<rank r late i then -2 else 0
  let votes := fun r => cmp r false + 2 * cmp r true
  votes 0 + votes 1 + votes 2

/-- **A unique minimax winner can lose every majority duel and resist arbitrary deletions.**
With $k≥1$ clones per bloc, the center loses by two votes to each rival. A rival loses
by six to each member of its preceding bloc and does not lose to anyone else. For any
nonempty surviving rival field, the center uniquely minimizes the maximum defeat margin
exactly when all three blocs still have a member. Deleting fewer than $k$ rivals cannot
dislodge it; deleting exactly the $k$ names of one bloc does. Natural subtraction in
the deleted count truncates at zero. The construction therefore
allows an arbitrarily large deletion budget even though every opponent beats the winner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns profile
aggregation. The robust minimax defeat of a Condorcet loser is proved here. -/
theorem depth (k : ℕ) (pos : 0 < k) :
    let wins := fun S : Fin 3 → Finset (Fin k) =>
      (∀ g,∀ i ∈ S g, margin (some (g, i)) none ≤ 2) ∧
      ∀ g,∀ i ∈ S g,∃ h,∃ j ∈ S h, 2<margin (some (h, j)) (some (g, i))
    let gone := fun S : Fin 3 → Finset (Fin k) => 3 * k - ((S 0).card + (S 1).card + (S 2).card)
    (∀ (g : Fin 3) (i : Fin k), margin (some (g, i)) none=2) ∧
      (∀ S : Fin 3 → Finset (Fin k), (∃ g, (S g).Nonempty) → (wins S ↔ ∀ g, (S g).Nonempty)) ∧
      (∀ S, gone S<k → wins S) ∧ ∃ S, gone S=k ∧ ¬wins S := by
  classical
  intro wins gone
  have center (g : Fin 3) (i : Fin k) : margin (some (g, i)) none=2 := by
    fin_cases g <;> rfl
  have duel (g h : Fin 3) (i j : Fin k) :
      (2<margin (some (h, j)) (some (g, i))) ↔ h=g - 1 := by
    change (2<margin (some (h, (0:Fin 1))) (some (g, (0:Fin 1)))) ↔ h=g - 1
    fin_cases g <;> fin_cases h <;> decide
  have law S (live : ∃ g, (S g).Nonempty) : wins S ↔ ∀ g, (S g).Nonempty := by
    constructor
    · intro w; have prev g (hg : (S g).Nonempty) : (S (g - 1)).Nonempty := by
        obtain ⟨i, mem⟩ := hg; obtain ⟨h, j, mj, lt⟩ := w.2 _ _ mem
        rw [(duel _ _ _ _).1 lt] at mj; exact ⟨j, mj⟩
      obtain ⟨g, hg⟩ := live; have back := prev _ hg; have twice := prev _ back
      intro h; fin_cases g <;> fin_cases h <;> assumption
    · intro all; refine ⟨fun g i _ => (center g i).le, ?_⟩; intro g i _
      obtain ⟨j, m⟩ := all (g - 1); exact ⟨_, j, m, (duel _ _ _ _).2 rfl⟩
  refine ⟨center, law, ?_, ?_⟩
  · intro S small; have bound (g : Fin 3) : (S g).card ≤ k := by simpa using (S g).card_le_univ
    have all g : (S g).Nonempty := by
      apply Finset.card_pos.mp; dsimp [gone] at small
      have a := bound 0; have b := bound 1; have c := bound 2
      have p0 : 0<(S 0).card := by omega
      have p1 : 0<(S 1).card := by omega
      have p2 : 0<(S 2).card := by omega
      fin_cases g <;> assumption
    exact (law _ ⟨0, all 0⟩).2 all
  · let S : Fin 3 → Finset (Fin k) := ![∅, Finset.univ, Finset.univ]
    have live : (S 1).Nonempty := ⟨⟨0, pos⟩, Finset.mem_univ _⟩
    refine ⟨S, ?_, ?_⟩
    · simp [gone, S]; omega
    · intro w; have h := (law _ ⟨1, live⟩).1 w 0; exact Finset.not_nonempty_empty h

end MathlibExt.GameTheory.MinimaxLoserDepth
