/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Which rankings can be obtained by successively choosing winners?

After an election, removing a candidate erases the name from every ballot. The next choice
sees just the remaining slate and the restricted ballots, not the names already removed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, describes ranking by repeated
winner selection. Exercises 13.2 and 13.3, p. 231, ask for an obstruction and compare extracting
a winner by two different procedures. The criteria, formal procedures and examples are ours.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.WinnerRemoval

variable {C : Type*} [DecidableEq C]

/-- **An election restricted to its current slate.**
A state consists of a finite candidate set and a finite list of voters' strict ballots. Each
ballot lists precisely the current candidates, without repetitions, from best to worst. Both
the empty electorate and the terminal empty slate are admitted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, uses elections on progressively
smaller slates. This state representation for Exercises 13.2–13.3, p. 231, is defined here. -/
structure Election (C : Type*) where
  slate : Finset C
  ballots : List (List C)
  valid : ∀ b ∈ ballots, b.Nodup ∧ ∀ c, c ∈ b ↔ c ∈ slate

/-- **Delete one candidate from the election.**
For any election on a finite slate, erase the named candidate from that slate and from every
ballot. The order of the other names and the list of voters are unchanged. Deleting a name
already absent has no effect on the slate or ballots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, applies the voting rule to the
remaining candidates. The explicit profile restriction used here is our definition. -/
def Election.drop (E : Election C) (a : C) : Election C where
  slate := E.slate.erase a
  ballots := E.ballots.map (fun b => b.filter (· != a))
  valid := by
    intro b hb; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hb
    exact ⟨(E.valid l hl).1.filter _, fun c => by simp [(E.valid l hl).2 c, and_comm]⟩

/-- **An admissible ranking on a slate.**
A social ordering of a finite candidate set is represented by a list containing every member
exactly once and no other names. The empty list is the unique ordering of the empty slate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.2, p. 218, defines strict social rankings. This list
representation for the winner-removal questions on p. 231 is defined here. -/
abbrev OrderOn (S : Finset C) := {l : List C // l.Nodup ∧ ∀ c, c ∈ l ↔ c ∈ S}

/-- **Choice from every nonempty restricted election.**
A single deterministic choice function takes a finite slate with its restricted voter ballots
and, when the slate is nonempty, returns one of its members. It does not receive any history
of how the restricted state was reached.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, calls a voting rule on the
remaining candidates. This typed choice interface for Exercise 13.2 is defined here. -/
abbrev Choice (C : Type*) := (E : Election C) → E.slate.Nonempty → E.slate

private lemma tailLegal {S : Finset C} {a : C} {l : List C}
    (h : (a :: l).Nodup ∧ ∀ c, c ∈ a :: l ↔ c ∈ S) :
    a ∈ S ∧ l.Nodup ∧ ∀ c, c ∈ l ↔ c ∈ S.erase a := by
  obtain ⟨hn, ht⟩ := List.nodup_cons.mp h.1
  refine ⟨(h.2 a).mp (by simp), ht, fun c => ?_⟩
  by_cases he : c = a
  · subst c; simp [hn]
  · simp [← h.2 c, he]

/-- **The list induced by successive winners.**
Given a deterministic legal choice on every nonempty state, start with the supplied election,
record the chosen name, delete it from the slate and every ballot, and continue to exhaustion.
There is no step and no choice from an empty slate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, gives the winner-removal procedure;
this recursion formalizes it for the question in Exercise 13.2, p. 231. -/
def induced (f : Choice C) (E : Election C) : List C :=
  if h : E.slate.Nonempty then (f E h).val :: induced f (E.drop (f E h).val) else []
termination_by E.slate.card
decreasing_by exact Finset.card_erase_lt_of_mem (f E h).property

/-- **Every successive-winner list is a complete ranking.**
For any finite election and any deterministic rule that chooses a member of each nonempty
slate, the successive winners list has no repetitions and contains exactly the initial slate.
This holds even with no ballots, and the empty slate gives the empty list.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, describes an induced ranking.
This verification of completeness for the finite representation is proved here. -/
theorem induced_valid (f : Choice C) (E : Election C) :
    (induced f E).Nodup ∧ ∀ c, c ∈ induced f E ↔ c ∈ E.slate := by
  suffices ∀ n (Q : Election C), Q.slate.card = n →
      (induced f Q).Nodup ∧ ∀ c, c ∈ induced f Q ↔ c ∈ Q.slate by exact this _ E rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hc
    by_cases ne : Q.slate.Nonempty
    · let a := f Q ne
      have small : (Q.drop a.val).slate.card < n := hc ▸ Finset.card_erase_lt_of_mem a.property
      obtain ⟨nd, mem⟩ := ih _ small (Q.drop a.val) rfl
      rw [induced, dite_eq_left ne]
      change (a.val :: induced f (Q.drop a.val)).Nodup ∧ _
      constructor
      · exact List.nodup_cons.mpr ⟨fun hx => (Finset.mem_erase.mp ((mem _).mp hx)).1 rfl, nd⟩
      · intro c; change c ∈ a.val :: induced f (Q.drop a.val) ↔ c ∈ Q.slate
        rw [List.mem_cons, mem]; change _ ∨ c ∈ Q.slate.erase a.val ↔ _
        by_cases he : c = a.val
        · simp [he, a.property]
        · simp [he]
    · rw [induced, dite_eq_right ne]; simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- **Top choice extracted from a ranking rule.**
Given a complete strict ranking on every finite election, select its first-ranked candidate
on each nonempty slate. The selected candidate belongs to that slate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, describes taking the top name;
Exercise 13.3, p. 231, asks to compare a different extraction. This is the first procedure. -/
def headChoice (R : (E : Election C) → OrderOn E.slate) : Choice C := fun E h => by
  have hn : (R E).val ≠ [] := by
    obtain ⟨c, hc⟩ := h; exact List.ne_nil_of_mem ((R E).property.2 c |>.mpr hc)
  exact ⟨(R E).val.head hn, ((R E).property.2 _).mp (List.head_mem hn)⟩

omit [DecidableEq C] in
private lemma headChoice_eq (R : (E : Election C) → OrderOn E.slate) (E : Election C)
    (h : E.slate.Nonempty) {a : C} {t : List C} (hr : (R E).val = a :: t) :
    (headChoice R E h).val = a := by simp [headChoice, hr]

/-- **Winner inducibility is equivalent to consistency of the tail.**
Suppose a ranking rule supplies a complete strict ordering for every finite slate and every
finite profile on it. Some deterministic choice function on those states induces this rule
if and only if deleting the top name from the slate and all ballots always yields exactly
the tail of the old output. The condition applies after every possible restriction, not just
at one original election. No consistency between unrelated pairs of slates is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, gives the procedure and Exercise
13.2, p. 231, asks for a rule outside its image. This equivalence is proved here. -/
theorem exists_choice_iff (R : (E : Election C) → OrderOn E.slate) :
    (∃ f : Choice C, ∀ E, induced f E = (R E).val) ↔
    ∀ E a t, (R E).val = a :: t → (R (E.drop a)).val = t := by
  constructor
  · rintro ⟨f, hf⟩ E a t hrs
    have ha : a ∈ E.slate := ((R E).property.2 a).mp (by simp [hrs])
    have eq := (hf E).trans hrs
    rw [induced, dite_eq_left (show E.slate.Nonempty from ⟨a, ha⟩)] at eq
    obtain ⟨hx, ht⟩ := List.cons.inj eq
    rw [← hf, ← hx]; exact ht
  · intro law; refine ⟨headChoice R, ?_⟩
    suffices ∀ n (E : Election C), E.slate.card = n → induced (headChoice R) E = (R E).val by
      exact fun E => this _ E rfl
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hc
      cases eq : (R E).val with
      | nil =>
        have hn : ¬ E.slate.Nonempty := by
          rintro ⟨c, hm⟩; have := ((R E).property.2 c).mpr hm; simp [eq] at this
        rw [induced, dite_eq_right hn]
      | cons a t =>
        have ha : a ∈ E.slate := ((R E).property.2 a).mp (by simp [eq])
        have ne : E.slate.Nonempty := ⟨a, ha⟩
        rw [induced, dite_eq_left ne, headChoice_eq R E ne eq]
        rw [ih _ (hc ▸ Finset.card_erase_lt_of_mem ha) (E.drop a) rfl, law E a t eq]

/-- **Restricted election and proposed choice at each stage.**
For a finite election and a list of candidate names, pair each name with the state just before
it is deleted. For a complete ordering of the current slate these are precisely the nonempty
elections encountered along that ordering, in sequence.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Remark 13.2.3, p. 218, describes successive elections.
Exercise 13.2, p. 231, asks about inducibility. The explicit record of visits is defined here. -/
def visits (E : Election C) : List C → List (Election C × C)
  | [] => []
  | a :: t => (E, a) :: visits (E.drop a) t

private lemma trace_iff (f : Choice C) (E : Election C) (l : List C)
    (ok : l.Nodup ∧ ∀ c, c ∈ l ↔ c ∈ E.slate) : induced f E = l ↔
    ∀ (q : Election C) x (hx : x ∈ q.slate), (q, x) ∈ visits E l → (f q ⟨x, hx⟩).val = x := by
  induction l generalizing E with
  | nil =>
    have hn : ¬ E.slate.Nonempty := by
      rintro ⟨c, hc⟩; exact List.not_mem_nil ((ok.2 c).mpr hc)
    rw [induced, dite_eq_right hn]; simp [visits]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := tailLegal ok
    let h : E.slate.Nonempty := ⟨a, ha⟩
    rw [induced, dite_eq_left h, List.cons.injEq]
    constructor
    · rintro ⟨he, tail⟩ q x hx hm
      rcases List.mem_cons.mp hm with eq | hm
      · cases eq; exact he
      · rw [he] at tail
        exact (ih (E.drop a) ht).mp tail q x hx hm
    · intro all
      have he := all E a ha (List.mem_cons_self ..)
      refine ⟨he, ?_⟩; rw [he]; apply (ih (E.drop a) ht).mpr
      exact fun q x hx hm => all q x hx (List.mem_cons_of_mem _ hm)

/-- **Inducibility when only some elections prescribe a ranking.**
For a family of finite elections with prescribed complete rankings, follow each list in order,
deleting each listed name from its slate and ballots. A single deterministic choice on all
nonempty states realizes every prescription exactly when two visits to an identical remaining
slate and restricted profile never demand different next names. States not visited impose no
constraint. The condition includes a family consisting only of full-slate profiles.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.2, p. 231, asks for one noninducible ranking
rule. This exact compatibility criterion for partial prescriptions is derived here. -/
theorem partial_inducibility (D : Election C → Prop) (R : (E : Election C) → OrderOn E.slate) :
    (∃ f : Choice C, ∀ E, D E → induced f E = (R E).val) ↔
      ∀ (E : Election C) x y, x ∈ E.slate → y ∈ E.slate →
        (∃ P, D P ∧ (E, x) ∈ visits P (R P).val) →
        (∃ Q, D Q ∧ (E, y) ∈ visits Q (R Q).val) → x = y := by
  classical
  constructor
  · rintro ⟨f, hf⟩ E x y hx hy ⟨P, hp, hpx⟩ ⟨Q, hq, hqy⟩
    have a := (trace_iff f P _ (R P).property).mp (hf P hp) E x hx hpx
    have b := (trace_iff f Q _ (R Q).property).mp (hf Q hq) E y hy hqy
    exact a.symm.trans b
  · intro unique
    let need (E : Election C) (a : E.slate) := ∃ P, D P ∧ (E, a.val) ∈ visits P (R P).val
    let f : Choice C := fun E he => if h : ∃ a : E.slate, need E a then Classical.choose h
      else ⟨he.choose, he.choose_spec⟩
    refine ⟨f, fun P hp => (trace_iff f P _ (R P).property).mpr ?_⟩
    intro E x hx seen
    have nx : need E ⟨x, hx⟩ := ⟨P, hp, seen⟩
    have ex : ∃ a : E.slate, need E a := ⟨⟨x, hx⟩, nx⟩
    simp only [f, dite_eq_left ex]
    exact unique E _ _ (Classical.choose ex).property hx (Classical.choose_spec ex) nx


/-- **Lowest-ranked choice on a nonempty slate.**
For a complete ranking rule on finite slates with restricted strict ballots, select the
last-listed candidate in a nonempty election. This is the candidate to remove, not the winner.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.3, p. 231, calls for removing the lowest name;
this legal choice implements that step. -/
def bottomChoice (R : (E : Election C) → OrderOn E.slate) : Choice C := fun E h => by
  have hn : (R E).val ≠ [] := by
    obtain ⟨c, hc⟩ := h; exact List.ne_nil_of_mem (((R E).property.2 c).mpr hc)
  exact ⟨(R E).val.getLast hn, ((R E).property.2 _).mp (List.getLast_mem hn)⟩

/-- **Last survivor under repeated bottom deletion.**
Use a complete ranking rule to delete the current lowest-ranked candidate, recomputing the
ranking on the remaining slate and restricted ballots each time. Return the last name in the
deletion order, or none when the original slate is empty. The last name is the survivor when
the procedure instead stops with one candidate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.3, p. 231, describes eliminating the lowest
name until one remains. This last-deletion implementation and empty case are our conventions. -/
def survivor (R : (E : Election C) → OrderOn E.slate) (E : Election C) : Option C :=
  (induced (bottomChoice R) E).getLast?

section Count

variable {n : ℕ}

/-- **Counting first choices on the remaining slate.**
In a finite election with strict ballots, a candidate's count is the number of current ballots
whose first remaining name is that candidate. Counts are recomputed after restriction; an
empty ballot contributes no first choice.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.1, p. 216, describes plurality, and Exercise 13.3,
p. 231, asks about vote counting. This restricted first-choice tally is defined here. -/
def firstVotes {A : Type*} [DecidableEq A] (E : Election A) (a : A) : ℕ :=
  E.ballots.countP fun b => b.head? = some a

/-- **Full vote-counting order on each restricted profile.**
For any slate of candidates from a fixed finite label set and any finite list of strict
ballots on it, rank by descending current first-place counts. Order equal counts by increasing
candidate label. The result lists each remaining candidate once, including any with zero votes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.3, p. 231, asks what the two ways of selecting
a winner give for vote counting. This complete listing and its tie priority are defined here. -/
def countRanking (E : Election (Fin n)) : OrderOn E.slate :=
  let cmp := fun a b => firstVotes E b < firstVotes E a ∨ firstVotes E a = firstVotes E b ∧ a ≤ b
  let l := (List.finRange n).filter (fun c => c ∈ E.slate)
  ⟨List.insertionSort cmp l, (List.perm_insertionSort cmp l).nodup_iff.mpr
    ((List.nodup_finRange _).filter _), fun _ => by simp [l]⟩

private lemma countSorted (E : Election (Fin n)) : (countRanking E).val.Pairwise
    (fun a b => firstVotes E b < firstVotes E a ∨ firstVotes E a = firstVotes E b ∧ a ≤ b) := by
  dsimp only [countRanking]
  let r := fun (a b : Fin n) =>
    firstVotes E b < firstVotes E a ∨ firstVotes E a = firstVotes E b ∧ a ≤ b
  have tr : ∀ a b c, r a b → r b c → r a c := by
    intro a b c hab hbc
    rcases hab with h | ⟨h, hle⟩ <;> rcases hbc with g | ⟨g, gle⟩
    · exact .inl (g.trans h)
    · exact .inl (g ▸ h)
    · exact .inl (h ▸ g)
    · exact .inr ⟨h.trans g, hle.trans gle⟩
  have tot (a b : Fin n) : r a b ∨ r b a := by
    rcases lt_trichotomy (firstVotes E a) (firstVotes E b) with h | h | h
    · exact .inr (.inl h)
    · rcases le_total a b with le | le
      · exact .inl (.inr ⟨h, le⟩)
      · exact .inr (.inr ⟨h.symm, le⟩)
    · exact .inl (.inl h)
  let : DecidableRel r := fun a b => inferInstanceAs (Decidable (_ ∨ _))
  have : IsTrans (Fin n) r := ⟨tr⟩
  have : Std.Total r := ⟨tot⟩
  exact List.pairwise_insertionSort r _

/-- **The top and bottom of the vote count.**
In every finite restricted election ranked by first-place counts with a fixed label priority,
the first name maximizes the current count and the last name minimizes it. Thus taking the
top name gives plurality; iterating bottom deletion eliminates a current plurality minimum
and redistributes each ballot to its next surviving name, the instant-runoff procedure.
With two candidates left the larger first-place count is the head-to-head majority.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §13.6, p. 221, defines instant runoff. Exercise 13.3,
p. 231, asks for the two rules; the extrema for this fixed-priority model are proved here. -/
theorem counting_extrema (E : Election (Fin n)) (a : Fin n) (t : List (Fin n)) :
    ((countRanking E).val = a :: t → ∀ c ∈ E.slate, firstVotes E c ≤ firstVotes E a) ∧
    ((countRanking E).val = t ++ [a] → ∀ c ∈ E.slate, firstVotes E a ≤ firstVotes E c) := by
  constructor <;> intro eq c hc
  · have hm := ((countRanking E).property.2 c).mpr hc
    rw [eq] at hm; rcases List.mem_cons.mp hm with rfl | ht
    · exact le_rfl
    · have h := countSorted E; rw [eq, List.pairwise_cons] at h
      exact (h.1 c ht).elim (fun hl => hl.le) (fun he => he.1.ge)
  · have hm := ((countRanking E).property.2 c).mpr hc
    rw [eq, List.mem_append] at hm; rcases hm with ht | he
    · have h := countSorted E; rw [eq, List.pairwise_append] at h
      exact (h.2.2 c ht a (by simp)).elim (fun hl => hl.le) (fun he => he.1.ge)
    · simpa using (List.mem_singleton.mp he ▸ le_rfl : firstVotes E a ≤ firstVotes E c)

/-- **Plurality selection versus instant-runoff elimination.**
In a nonempty finite election with complete strict ballots, taking the first name of the
current vote-count ranking selects a plurality maximizer. In contrast, every step in the
bottom-deletion run removes a candidate of minimum first-place count in that step's restricted
election, not according to any previous count. The final survivor is the instant-runoff winner
with the fixed label tie convention. A last-place deletion from a singleton simply records
that survivor and ends the run.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.3, p. 231, asks which rules the extractions
give for vote counting. This stepwise connection to plurality and §13.6's instant runoff
(p. 221) is proved here. -/
theorem counting_procedures (E : Election (Fin n)) (h : E.slate.Nonempty) :
    (∀ c ∈ E.slate, firstVotes E c ≤ firstVotes E (headChoice countRanking E h).val) ∧
    ∀ (Q : Election (Fin n)) a, a ∈ Q.slate →
      (Q, a) ∈ visits E (induced (bottomChoice countRanking) E) →
      ∀ c ∈ Q.slate, firstVotes Q a ≤ firstVotes Q c := by
  constructor
  · have hn := List.ne_nil_of_mem (((countRanking E).property.2 h.choose).mpr h.choose_spec)
    exact (counting_extrema E _ _).1 (List.cons_head_tail hn).symm
  · intro Q a ha visit
    have choice := (trace_iff (bottomChoice countRanking) E _ (induced_valid _ E)).mp rfl
      Q a ha visit
    have hn := List.ne_nil_of_mem (((countRanking Q).property.2 a).mpr ha)
    change (countRanking Q).val.getLast hn = a at choice
    exact (counting_extrema Q _ _).2 (choice ▸ (List.dropLast_append_getLast hn).symm)

end Count

private def p₁ : Election (Fin 3) where
  slate := Finset.univ
  ballots := [[1, 0, 2], [0, 1, 2], [0, 2, 1]]
  valid := by decide

private def p₂ : Election (Fin 3) where
  slate := Finset.univ
  ballots := [[0, 1, 2], [0, 1, 2], [2, 0, 1]]
  valid := by decide

private lemma remaining {f : Choice C} (E : Election C) (hne : E.slate.Nonempty)
    {a : C} {t : List C} (h : induced f E = a :: t) : induced f (E.drop a) = t := by
  rw [induced, dite_eq_left hne] at h
  obtain ⟨he, ht⟩ := List.cons.inj h
  simpa only [he] using ht

/-- **Two full vote-count rankings that no deterministic winner removal can reproduce.**
Take profiles $(BAC,ABC,ACB)$ and $(ABC,ABC,CAB)$ on $A,B,C$, writing each ballot best first.
Their full plurality orders are $A>B>C$ and $A>C>B$, respectively, with no tied counts.
Their restricted ballots after removing
$A$ are identical, voter by voter. No choice function seeing only the remaining slate and
ballots can generate both of the specified rankings, even if its other choices are unrestricted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.2, p. 231, asks for a noninducible ranking
rule. The profiles, identical restrictions and contradiction are constructed and proved here. -/
theorem count_not_inducible : ∃ P Q : Election (Fin 3),
    P.ballots = [[1, 0, 2], [0, 1, 2], [0, 2, 1]] ∧ Q.ballots = [[0, 1, 2], [0, 1, 2], [2, 0, 1]] ∧
    (countRanking P).val = [0, 1, 2] ∧ (countRanking Q).val = [0, 2, 1] ∧
    P.drop 0 = Q.drop 0 ∧ ¬ ∃ f : Choice (Fin 3),
      induced f P = (countRanking P).val ∧ induced f Q = (countRanking Q).val := by
  have range : List.finRange 3 = [0, 1, 2] := by decide
  have h₁ : (countRanking p₁).val = [0, 1, 2] := by simp [countRanking, range, firstVotes, p₁]
  have h₂ : (countRanking p₂).val = [0, 2, 1] := by simp [countRanking, range, firstVotes, p₂]
  have same : p₁.drop 0 = p₂.drop 0 := rfl
  refine ⟨p₁, p₂, rfl, rfl, h₁, h₂, same, ?_⟩
  rintro ⟨f, hf, hg⟩
  have a := remaining p₁ (by decide) (hf.trans h₁)
  have b := remaining p₂ (by decide) (hg.trans h₂)
  rw [same, b] at a; contradiction

end MathlibExt.GameTheory.SocialChoice.WinnerRemoval
