/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-!
# Consistency of full social rankings under pooling

Ballots form finite multisets; adding multisets pools disjoint electorates while retaining
all multiplicities. For instant runoff, first elect the winner, remove the **winner** and
hold a fresh election for the next rank. This is not the reverse of one elimination sequence.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, and Exercise 13.5, p. 231.
The remark describes the induced ranking and the exercise asks for the consistency results.
The fixed-priority formulation, additive proof and numerical counterexample are developed here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.PooledRankings

open MathlibExt.Order

/-- **Consistency under pooling of finite anonymous electorates.**
A rule assigning a complete ranking to each finite multiset of ballots is consistent when,
for any two such electorates with identical output rankings, their multiset sum has that same
output. Equality refers to the entire ranking, not just to which candidate comes first.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes p. 229 and Exercise 13.5, p. 231, give the ranking
criterion and ask about specific rules. The multiset formulation is defined here. -/
def Consistent {B R : Type*} (F : Multiset B → R) : Prop :=
  ∀ P Q, F P = F Q → F (P + Q) = F P

/-- **Complete ranking by score with a fixed tie order.**
For integer scores on a linearly ordered candidate set, rank $a$ above $b$ when its score is
larger or, at equal scores, when $a$ precedes $b$ in the fixed candidate order. This gives a
strict total order, including when all candidates have equal score.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.5, p. 231, asks about full rankings. The
particular deterministic convention for equal scores is defined here. -/
def byScore {C : Type*} [LinearOrder C] (s : C → ℤ) : StrictTotalOrder C where
  lt a b := s b < s a ∨ (s a = s b ∧ a < b)
  irrefl a := by simp
  trans := by
    rintro a b c (h | ⟨he, h⟩) (g | ⟨ge, g⟩)
    · exact .inl (g.trans h)
    · exact .inl (ge ▸ h)
    · exact .inl (he ▸ g)
    · exact .inr ⟨he.trans ge, h.trans g⟩
  total := by
    intro a b h
    rcases lt_trichotomy (s a) (s b) with hl | he | hg
    · exact .inr (.inl hl)
    · rcases lt_or_gt_of_ne h with hab | hba
      · exact .inl (.inr ⟨he, hab⟩)
      · exact .inr (.inr ⟨he.symm, hba⟩)
    · exact .inl (.inl hg)

/-- **Pooling preserves a common additive score ranking.**
Let two integer score vectors on the same linearly ordered candidate set determine identical
strict rankings when higher scores rank first and the fixed order resolves ties. Their
coordinatewise sum gives exactly the same full ranking. One electorate can have a numerical
tie where the other has a strict score gap, provided the resulting ranks agree.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.5, p. 231, asks for consistency of particular
voting rules. This additive integer-score criterion is proved here. -/
theorem byScore_add {C : Type*} [LinearOrder C] (s t : C → ℤ) (h : byScore s = byScore t) :
    byScore (fun a => s a + t a) = byScore s := by
  apply StrictTotalOrder.ext; funext a b; apply propext
  have hab : (byScore s).lt a b ↔ (byScore t).lt a b := by rw [h]
  change (s b < s a ∨ s a = s b ∧ a < b) ↔ (t b < t a ∨ t a = t b ∧ a < b) at hab
  change (s b + t b < s a + t a ∨ s a + t a = s b + t b ∧ a < b) ↔ _
  change _ ↔ (s b < s a ∨ s a = s b ∧ a < b)
  by_cases hp : a < b <;> simp [hp] at hab ⊢ <;> omega

/-- **Anonymous scoring from ballot contributions.**
Fix integer points for each ballot and candidate. For a finite multiset of ballots on a
linearly ordered candidate set, sum these points for every candidate and rank the entire set
by descending totals. Equal totals are resolved by the same candidate order on every profile.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.5, p. 231, asks about concrete scoring rules;
the common additive representation is defined here. -/
def scoring {B C : Type*} [LinearOrder C] (w : B → C → ℤ) (P : Multiset B) : StrictTotalOrder C :=
  byScore fun c => (P.map (fun b => w b c)).sum

private lemma scoring_consistent {B C : Type*} [LinearOrder C] (w : B → C → ℤ) :
    Consistent (scoring w) := by
  intro P Q h
  unfold scoring at h ⊢; simp only [Multiset.map_add, Multiset.sum_add]
  exact byScore_add _ _ h

/-- **Full-ranking consistency of plurality, Borda and approval.**
Consider any finite nonempty slate of $m+1$ labeled candidates. Plurality counts first ranks;
Borda gives $m+1$ points for first place down to one for last; approval counts one point for
each approved name. Rankings on ballots for the first two rules are strict, and an approval
ballot can be any subset. Each rule, sorting by descending score and then by increasing label,
preserves the whole ranking shared by any two anonymous electorates when they are pooled.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, pp. 216, 222–223, describe the scores, and Exercise 13.5,
p. 231, asks for consistency. The proofs for these fixed-priority rankings are given here. -/
theorem plurality_borda_approval (m : ℕ) :
    Consistent (scoring (fun (r : Equiv.Perm (Fin (m + 1))) c => if r c = 0 then 1 else 0)) ∧
    Consistent (scoring (fun (r : Equiv.Perm (Fin (m + 1))) c => (m : ℤ) + 1 - (r c).val)) ∧
    Consistent (scoring (fun (b : Finset (Fin (m + 1))) c => if c ∈ b then 1 else 0)) :=
  ⟨scoring_consistent _, scoring_consistent _, scoring_consistent _⟩

/-- **Three-candidate induced instant-runoff ranking.**
On a finite multiset of strict ballots for candidates $0,1,2$, elect the winner by removing
the candidate with fewest first preferences and comparing the other two head to head. Then
remove the winner from the original slate, restore both other candidates, and compare them
head to head to fill second and third place. The largest tied label is eliminated and the
smaller label wins a tied head-to-head comparison. The result lists all three from best to worst.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, and §13.6, p. 221, describe
successive winner removal and instant runoff. Exercise 13.5, p. 231, asks about consistency.
This three-candidate implementation and tie convention are defined here. -/
def runoffRanking (P : Multiset (Equiv.Perm (Fin 3))) : List (Fin 3) :=
  let first := fun c => P.countP (fun r => r c = 0)
  let keep := fun (a b : Fin 3) => P.countP (fun r => r b < r a) ≤ P.countP (fun r => r a < r b)
  let wins := fun (a b : Fin 3) => if keep a b then a else b
  let w := if first 2 ≤ first 0 ∧ first 2 ≤ first 1 then wins 0 1
    else if first 1 ≤ first 0 then wins 0 2 else wins 1 2
  let rest := fun (a b : Fin 3) => if keep a b then [a, b] else [b, a]
  w :: (if w = 0 then rest 1 2 else if w = 1 then rest 0 2 else rest 0 1)

/-- **The induced runoff list ranks every candidate exactly once.**
For any finite multiset of strict ballots on three labeled candidates, taking the runoff
winner and then running the comparison between the other two produces a permutation of the
three names. This includes profiles with tied tallies under the fixed label priority.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, describes successive winner removal.
Exercise 13.5, p. 231, asks about consistency. Completeness of this list is checked here. -/
theorem runoffRanking_perm (P : Multiset (Equiv.Perm (Fin 3))) :
    (runoffRanking P).Perm [0, 1, 2] := by
  let keep := fun (a b : Fin 3) => P.countP (fun r => r b < r a) ≤ P.countP (fun r => r a < r b)
  let rest := fun (a b : Fin 3) => if keep a b then [a, b] else [b, a]
  have h (w : Fin 3) :
      (w :: (if w = 0 then rest 1 2 else if w = 1 then rest 0 2 else rest 0 1)).Perm [0, 1, 2] := by
    fin_cases w
    · change (0 :: rest 1 2).Perm [0, 1, 2]; dsimp only [rest]; split <;> decide
    · change (1 :: rest 0 2).Perm [0, 1, 2]; dsimp only [rest]; split <;> decide
    · change (2 :: rest 0 1).Perm [0, 1, 2]; dsimp only [rest]; split <;> decide
  exact h _

/-- **Pooling can reverse induced instant-runoff rankings.**
This concerns the fixed-priority rule `runoffRanking` (the largest tied label is eliminated and
the smaller label wins a tied head-to-head comparison).
Write $ABC$ for the strict ballot preferring $A$ to $B$ to $C$, with labels $A=0,B=1,C=2$.
One profile has three $ABC$ and two $CBA$ ballots. A second has three $ABC$, three $BCA$ and
two $CAB$. On each profile `runoffRanking` ranks $A>B>C$, and on their union it ranks $C>A>B$.
Hence `runoffRanking` is not consistent under pooling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.5, p. 231, asks for an instant-runoff
failure of consistency. The two profiles and all their induced rankings are derived here. -/
theorem runoff_inconsistent :
    let abc := Equiv.refl (Fin 3)
    let cba := Equiv.swap (0 : Fin 3) 2
    let bca := (finRotate 3).symm
    let cab := finRotate 3
    let P := Multiset.replicate 3 abc + Multiset.replicate 2 cba
    let Q := Multiset.replicate 3 abc + Multiset.replicate 3 bca + Multiset.replicate 2 cab
    runoffRanking P = [0, 1, 2] ∧ runoffRanking Q = [0, 1, 2] ∧
      runoffRanking (P + Q) = [2, 0, 1] ∧ ¬ Consistent runoffRanking := by
  intro abc cba bca cab P Q
  have hp : runoffRanking P = [0, 1, 2] := by decide +revert
  have hq : runoffRanking Q = [0, 1, 2] := by decide +revert
  have hu : runoffRanking (P + Q) = [2, 0, 1] := by decide +revert
  refine ⟨hp, hq, hu, fun h => ?_⟩
  have e := h P Q (hp.trans hq.symm)
  rw [hu, hp] at e; contradiction

end MathlibExt.GameTheory.SocialChoice.PooledRankings
