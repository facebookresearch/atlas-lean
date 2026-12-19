/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.CondorcetCycle
public import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# A Condorcet-first rule can elect a strict pairwise loser

Each ballot assigns distinct positions to the candidates, zero for first place. The rule
checks for a strict pairwise winner before using first-place totals. A tie for the plurality
lead is allowed in the definition but is not involved in either counterexample.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, states the winner property and
asks for a four-candidate violation of the loser criterion. The ballots, counts and bounds on
the number of candidates and voters below are derived here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.PluralityFallback

open Finset

variable {V : Type*} [Fintype V] {k : ℕ}

/-- **First-place tally.**
With a finite electorate and $k+1$ labeled candidates, $k$ natural, each ballot is a bijection
from candidates to rank positions. A candidate's plurality score counts ballots giving it
position zero. No voter ties two candidates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, uses plurality as a fallback;
§13.1, p. 216, describes plurality. This rank-position tally is defined here. -/
def firsts (r : V → Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) : ℕ :=
  (univ.filter fun i => r i a = 0).card

/-- **Directed head-to-head count.**
For finite voters with strict complete rankings of $k+1$ candidates, count the voters placing
$a$ above $b$. The reverse entry counts the other side when the candidates differ, and every
diagonal entry is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.5, p. 220, gives the pairwise criteria used in
Exercise 13.7, p. 231; this directed table is defined here. -/
def duel (r : V → Equiv.Perm (Fin (k + 1))) (a b : Fin (k + 1)) : ℕ :=
  (univ.filter fun i => r i a < r i b).card

private lemma partition (r : V → Equiv.Perm (Fin (k + 1))) {a b : Fin (k + 1)} (hab : a ≠ b) :
    duel r a b + duel r b a = Fintype.card V := by
  have e : (univ.filter fun i => ¬ r i a < r i b) = univ.filter (fun i => r i b < r i a) := by
    apply filter_congr; intro i _
    exact ⟨fun h => (lt_or_gt_of_ne ((r i).injective.ne hab)).resolve_left h, fun h => h.not_gt⟩
  have h := card_filter_add_card_filter_not (s := univ) (fun i => r i a < r i b)
  rw [e, card_univ] at h; exact h

/-- **A strict head-to-head win is a strict majority.**
For a finite electorate, take two distinct members of a finite nonempty slate. If a profile
of strict orders agrees with the position rankings on every ballot, the first candidate wins
their head-to-head count exactly when strictly more than half the voters prefer that candidate.
This excludes equal counts and does not assume an odd electorate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, uses the pairwise criterion.
This equivalence for the two formal representations is verified here. -/
theorem duel_iff_majority (r : V → Equiv.Perm (Fin (k + 1)))
    (P : ArrowWanted.Profile (Fin (k + 1)) V)
    (agree : ∀ i a b, (P i).lt a b ↔ r i a < r i b) {a b : Fin (k + 1)} (hab : a ≠ b) :
    duel r b a < duel r a b ↔ CondorcetCycle.MajorityPrefers P a b := by
  classical
  have e : CondorcetCycle.supporters P a b = univ.filter (fun i => r i a < r i b) := by
    unfold CondorcetCycle.supporters; exact filter_congr fun i _ => agree i a b
  unfold CondorcetCycle.MajorityPrefers; rw [e]
  change _ ↔ Fintype.card V < 2 * duel r a b
  have := partition r hab; omega

/-- **Strict Condorcet winner for ranked ballots.**
For finite voters ranking $k+1$ candidates without ties, a strict Condorcet winner has more
support against every distinct rival than that rival has against it. An even split is not a win.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.5, p. 220, and Exercise 13.7, p. 231, give the
pairwise criterion. The predicate uses the strict count convention here. -/
def Champion (r : V → Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) : Prop :=
  ∀ b, b ≠ a → duel r b a < duel r a b

/-- **Condorcet first, plurality otherwise.**
For a finite electorate with complete strict ballots over $k+1$ candidates, select the
strict Condorcet winner if one exists. Otherwise any candidate attaining the greatest
first-place count may win. A strict plurality leader is thus the sole fallback selection.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, specifies the rule and asks for
a loser-criterion counterexample. Allowing all tied plurality leaders is our convention. -/
def Chosen (r : V → Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) : Prop :=
  Champion r a ∨ ((¬ ∃ c, Champion r c) ∧ ∀ b, firsts r b ≤ firsts r a)

/-- **A Condorcet winner is the only possible selection.**
For any finite strict-ranking electorate on a nonempty finite slate, if a candidate defeats
every rival head to head, then the hybrid rule selects that candidate and nobody else,
regardless of the first-place tallies or how plurality ties would have been resolved.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, explicitly notes satisfaction
of the winner criterion. Its uniqueness formulation is proved here. -/
theorem chosen_iff_of_champion {r : V → Equiv.Perm (Fin (k + 1))} {a : Fin (k + 1)}
    (ha : Champion r a) (b : Fin (k + 1)) : Chosen r b ↔ b = a := by
  constructor
  · rintro (hb | ⟨h, _⟩)
    · by_contra h; exact (ha b h).not_gt (hb a (Ne.symm h))
    · exact (h ⟨a, ha⟩).elim
  · rintro rfl; exact .inl ha

/-- **How many candidates are needed to select a strict loser?**
Suppose a finite strict-ranking electorate has at least two candidates. If the hybrid rule
selects a candidate beaten by every other candidate, there must be at least three candidates.
If every pair of distinct candidates has unequal head-to-head counts, at least four candidates
are necessary. The plurality comparison need not itself be strict for these lower bounds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, asks for a four-candidate example.
The lower bounds and distinction between pairwise ties and strict contests are proved here. -/
theorem candidates_needed {r : V → Equiv.Perm (Fin (k + 1))} {a : Fin (k + 1)} (hk : 2 ≤ k + 1)
    (hw : Chosen r a) (hl : ∀ b, b ≠ a → duel r a b < duel r b a) :
    3 ≤ k + 1 ∧ ((∀ x y, x ≠ y → duel r x y ≠ duel r y x) → 4 ≤ k + 1) := by
  classical
  have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨b, hba⟩ := exists_ne a
  have no : ¬ ∃ c, Champion r c := by
    rcases hw with h | h
    · exact ((hl b hba).not_gt (h b hba)).elim
    · exact h.1
  have rival (x : Fin (k + 1)) : ∃ y, y ≠ x ∧ duel r x y ≤ duel r y x := by
    by_contra! h; exact no ⟨x, fun y hy => h y hy⟩
  obtain ⟨c, hcb, hc⟩ := rival b
  have hca : c ≠ a := by rintro rfl; exact (hl b hba).not_ge hc
  have three := card_le_univ ({c, b, a} : Finset (Fin (k + 1)))
  have h3 : 3 ≤ k + 1 := by simpa [hca, hcb, hba] using three
  refine ⟨h3, fun ht => ?_⟩
  obtain ⟨d, hdc, hd⟩ := rival c
  have hda : d ≠ a := by rintro rfl; exact (hl c hca).not_ge hd
  have hdb : d ≠ b := by
    intro he; rw [he] at hd
    exact (lt_of_le_of_ne hc (ht b c hcb.symm)).not_ge hd
  have four := card_le_univ ({d, c, b, a} : Finset (Fin (k + 1)))
  simpa [hda, hdb, hdc, hca, hcb, hba] using four

/-- **Five voters are needed for a strict plurality lead by a strict loser.**
Suppose there are finitely many voters and at least two candidates, with one strict ranking
per voter. If a candidate has more first-place votes than each rival but loses every
head-to-head contest strictly, the electorate contains at least five voters. This bound does
not require the other contests to be decisive or the fallback actually to be invoked.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, asks for an example and sets
no minimum electorate size. This lower bound is proved here. -/
theorem voters_needed {r : V → Equiv.Perm (Fin (k + 1))} {a : Fin (k + 1)} (hk : 2 ≤ k + 1)
    (hp : ∀ b, b ≠ a → firsts r b < firsts r a) (hl : ∀ b, b ≠ a → duel r a b < duel r b a) :
    5 ≤ Fintype.card V := by
  have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨b, hb⟩ := exists_ne a
  have loss := hl b hb
  have limit := partition r hb.symm
  have le : firsts r a ≤ duel r a b := by
    apply card_le_card; intro i hi; obtain ⟨-, hz⟩ := mem_filter.mp hi
    have hn := (r i).injective.ne hb
    exact mem_filter.mpr ⟨mem_univ _, by rw [hz]; exact Fin.pos_iff_ne_zero.mpr (hz ▸ hn)⟩
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (univ.filter (fun i => r i b < r i a)).card by
    change 0 < duel r b a; omega)
  let d := (r v).symm 0
  have h0 : r v d = 0 := (r v).apply_symm_apply _
  have hd : d ≠ a := by
    rintro rfl; have h := (mem_filter.mp hv).2; rw [h0] at h; exact (not_lt_of_ge (Fin.zero_le _)) h
  have positive : 0 < firsts r d := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  have := hp d hd; omega

/-- **Five strict ballots on four candidates.**
With labels $A,B,C,D$ in that order, take one ballot of each type $ABCD,ADCB,BCDA,CDBA,DBCA$,
listing best first. Each ballot is a complete strict order; the profile assigns these five
orders to five abstract voters and has no exogenous weights.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, asks for a counterexample.
The ballots in this particular construction are ours. -/
noncomputable def fourProfile (i : Fin 5) : Equiv.Perm (Fin 4) :=
  let rows : Fin 5 → Fin 4 → Fin 4 :=
    ![![0, 1, 2, 3], ![0, 3, 2, 1], ![3, 0, 1, 2], ![3, 2, 0, 1], ![3, 1, 2, 0]]
  Equiv.ofBijective (rows i) (Finite.injective_iff_bijective.mp (by
    have h : ∀ v x y, rows v x = rows v y → x = y := by decide +revert
    exact h i))

/-- **A strict loser is the sole hybrid winner in a tie-free majority tournament.**
On the five ballots $ABCD,ADCB,BCDA,CDBA,DBCA$, the first-place counts in label order are
$(2,1,1,1)$. Candidate $A$ loses to each rival by $2$ to $3$; $B$ beats $C$, $C$ beats $D$,
and $D$ beats $B$ by $3$ to $2$. Hence no candidate wins every contest, and selecting by
plurality gives $A$ alone. No tie in a pairwise contest or at the plurality maximum occurs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, asks for a violation with four
candidates. This profile, its full tally matrix and its unique selection are verified here. -/
theorem four_results :
    (∀ a, firsts fourProfile a = ![2, 1, 1, 1] a) ∧
    (∀ a b, duel fourProfile a b =
      ![![0, 2, 2, 2], ![3, 0, 3, 2], ![3, 2, 0, 3], ![3, 3, 2, 0]] a b) ∧
    (¬ ∃ a, Champion fourProfile a) ∧ (∀ a, a ≠ 0 → duel fourProfile 0 a < duel fourProfile a 0) ∧
    (∀ a, Chosen fourProfile a ↔ a = 0) := by
  unfold Chosen Champion; decide

private noncomputable def tiedRivals (i : Fin 10) : Equiv.Perm (Fin 3) :=
  let rows : Fin 10 → Fin 3 → Fin 3 := fun v =>
    if v.val < 2 then ![0, 1, 2] else if v.val < 4 then ![0, 2, 1]
    else if v.val < 7 then ![2, 0, 1] else ![2, 1, 0]
  Equiv.ofBijective (rows i) (Finite.injective_iff_bijective.mp (by
    have h : ∀ v x y, rows v x = rows v y → x = y := by decide +revert
    exact h i))

/-- **A tie between rivals makes three candidates sufficient.**
For three labeled candidates $A,B,C$ there is a ten-voter profile with first-place counts
$(4,3,3)$. Both $B$ and $C$ beat $A$ by $6$ to $4$, but their mutual vote splits evenly.
There is no strict Condorcet winner, so the hybrid uniquely elects the strict loser $A$.
This relies on a pairwise tie, not on resolving a tie for the plurality lead.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.7, p. 231, asks for four candidates.
This three-candidate boundary example with tied rivals is constructed and verified here. -/
theorem three_with_pairwise_tie : ∃ r : Fin 10 → Equiv.Perm (Fin 3),
    (∀ a, firsts r a = ![4, 3, 3] a) ∧
    (∀ a b, duel r a b = ![![0, 4, 4], ![6, 0, 5], ![6, 5, 0]] a b) ∧
    (¬ ∃ a, Champion r a) ∧ (∀ a, a ≠ 0 → duel r 0 a < duel r a 0) ∧
    (∀ a, Chosen r a ↔ a = 0) := by
  refine ⟨tiedRivals, ?_⟩; unfold Chosen Champion; decide

end MathlibExt.GameTheory.SocialChoice.PluralityFallback
