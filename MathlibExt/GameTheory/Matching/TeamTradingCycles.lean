/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TopTradingCycles
public import Mathlib.Data.Finset.Card
import MathlibExt.GameTheory.Matching.ManyToOneDemandTypes
import Mathlib.Tactic

/-!
# Trading cycles among teams with lexicographic roster preferences

**Cloning each endowed player into a trading seat gives a stable allocation of whole rosters.**
A team owns the players initially in its seats. Every seat of that team points using the
same strict individual ranking. We compare unordered rosters lexicographically: the team
prefers the roster containing the best player on whom they differ. A coalition may only
redistribute its own endowments; each member must keep its roster size. No coalition can
weakly improve every member's roster and strictly improve at least one. Players have no
preferences. This concerns the specified bundle extension, not arbitrary bundle utilities.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, asks for a stability definition
and an adaptation of trading cycles for owners of ten players. The lexicographic extension,
unequal-capacity formulation and coalition proof are given here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.TeamTradingCycles

open MathlibExt.Order Finset

variable {I T : Type*}

/-- **Compare rosters by the highest-ranked difference.**
For a strict total order $p$ over players, roster $Y$ is better than roster $X$ if some
player gained in $Y$ strictly outranks every player lost from $X$. On finite rosters this
means the best differing player lies in $Y$. Shared players do not enter the comparison.
One prized gain can therefore outweigh several losses; seats are not compared separately.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, supplies rankings of players
but leaves the stability notion open. This lexicographic extension is defined here. -/
def Better (p : StrictTotalOrder I) (Y X : Finset I) : Prop :=
  ∃ g ∈ Y, g ∉ X ∧ ∀ l ∈ X, l ∉ Y → p.lt g l

private theorem irrefl (p : StrictTotalOrder I) (X : Finset I) : ¬ Better p X X :=
  fun ⟨_, hx, notx, _⟩ => notx hx

private theorem trans {p : StrictTotalOrder I} {X Y Z : Finset I} (h : Better p X Y)
    (k : Better p Y Z) : Better p X Z := by
  classical
  obtain ⟨a, ax, ay, aw⟩ := h
  obtain ⟨b, by', bz, bw⟩ := k
  rcases p.total (show a ≠ b by rintro rfl; exact ay by') with ab | ba
  · have az : a ∉ Z := fun z => p.irrefl _ (p.trans ab (bw a z ay))
    refine ⟨a, ax, az, ?_⟩
    intro l lz lx; by_cases ly : l ∈ Y
    · exact aw l ly lx
    · exact p.trans ab (bw l lz ly)
  · have bx : b ∈ X := by by_contra no; exact p.irrefl _ (p.trans ba (aw b by' no))
    refine ⟨b, bx, bz, ?_⟩
    intro l lz lx; by_cases ly : l ∈ Y
    · exact p.trans ba (aw l ly lx)
    · exact bw l lz ly

/-- **Individual rankings induce a strict total order on finite rosters.**
For any player type with a strict total order $p$, the best-difference comparison is
irreflexive and transitive and compares every two different finite rosters. In particular
it compares owners' equal-size bundles without imposing an ordering of their seats.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, leaves the roster extension to
the solver. Strict totality of the chosen extension is proved here. -/
def rosterOrder (p : StrictTotalOrder I) : StrictTotalOrder (Finset I) where
  lt := Better p
  irrefl := by exact irrefl p
  trans := by exact trans
  total := by
    classical
    intro X Y ne
    let D := (X \ Y) ∪ (Y \ X)
    have nonempty : D.Nonempty := by
      by_contra! h; apply ne; ext i; constructor <;> intro mem <;> by_contra no
      · exact (notMem_empty i) (h ▸ (show i ∈ D by simp [D, mem, no]))
      · exact (notMem_empty i) (h ▸ (show i ∈ D by simp [D, mem, no]))
    obtain ⟨g, hg, best⟩ := ManyToOne.exists_greatest p nonempty
    rcases mem_union.mp hg with x | y
    · obtain ⟨gx, gy⟩ := mem_sdiff.mp x
      exact Or.inl ⟨g, gx, gy, fun l ly lx => best l (mem_union_right _ (mem_sdiff.mpr ⟨ly, lx⟩))
        (fun eq => gy (eq ▸ ly))⟩
    · obtain ⟨gy, gx⟩ := mem_sdiff.mp y
      exact Or.inr ⟨g, gy, gx, fun l lx ly => best l (mem_union_left _ (mem_sdiff.mpr ⟨lx, ly⟩))
        (fun eq => gx (eq ▸ lx))⟩

variable [Fintype I]

/-- **The players assigned to one team.**
Each player label also labels its original seat. The owner map specifies initial teams,
and a permutation $x$ sends each seat to its newly assigned player. The roster of team
$t$ is the unordered image of its initial seats; it has that team's original cardinality.
Teams with no initial players keep an empty roster.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, asks about teams of size ten.
This variable-quota representation of assignments by seat permutations is defined here. -/
noncomputable def roster (owner : I → T) (x : Equiv.Perm I) (t : T) : Finset I := by
  classical exact (univ.filter fun i => owner i = t).map x.toEmbedding

/-- **Roster membership is determined by the receiving seat.**
For any allocation permutation of a finite player pool, a player belongs to a given team's
roster exactly when the inverse permutation sends the player to a seat owned by that team.
In particular the rosters partition all players, regardless of whether some teams are empty.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, poses the team allocation problem.
The membership criterion for the chosen seat representation is proved here. -/
theorem mem_roster (owner : I → T) (x : Equiv.Perm I) (t : T) (y : I) :
    y ∈ roster owner x t ↔ owner (x.symm y) = t := by
  classical
  simp only [roster, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨i, hi, he⟩ => (he ▸ x.symm_apply_apply i) ▸ hi,
    fun h => ⟨x.symm y, h, x.apply_symm_apply _⟩⟩

/-- **Every team keeps its quota.**
For a finite player pool, any ownership map and any allocation permutation, the number of
players assigned to each team equals its number of initial seats. A single permutation
also ensures no player is duplicated or omitted.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, poses a ten-player roster
problem. Preservation of arbitrary initial roster sizes in this model is proved here. -/
theorem roster_card (owner : I → T) (x : Equiv.Perm I) (t : T) :
    (roster owner x t).card = (roster owner (Equiv.refl _) t).card := by classical simp [roster]

/-- **A weak coalition block by whole owners.**
In a finite pool let $C$ be a set of teams. A blocking reallocation is a permutation $y$
that fills the coalition's seats only from its own initial endowments. All member rosters
must be unchanged or lexicographically better than at $x$, with at least one strictly
better. The strict improvement forces the coalition to be nonempty. Seats of nonmembers
only complete the permutation and their welfare is not tested.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, asks the reader to define
stability. This endowment-based whole-team blocking notion is chosen here. -/
def Blocks (owner : I → T) (p : T → StrictTotalOrder I) (x : Equiv.Perm I) (C : Set T) : Prop :=
  ∃ y : Equiv.Perm I, (∀ i, owner i ∈ C → owner (y i) ∈ C) ∧
    (∀ t ∈ C, roster owner y t = roster owner x t ∨ Better (p t) (roster owner y t)
      (roster owner x t)) ∧ ∃ t ∈ C, Better (p t) (roster owner y t) (roster owner x t)

/-- **Trading seats inherit their owner's ranking.**
Use the finite nonempty player pool itself as the initial seat set. Seat $i$ starts with
player $i$ and points using the order reported by its owner. Running ordinary housing TTC
on this market removes a seat with its traded player rather than removing the whole team.
The team can continue acquiring its remaining roster in later rounds.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, requests an adaptation of TTC.
This seat market is the construction used here. -/
def seats [Nonempty I] (owner : I → T) (p : T → StrictTotalOrder I) : HousingMarket I I where
  endowment := Equiv.refl _
  pref i := p (owner i)

/-- **Run seat trading cycles and regroup the assigned players into teams.**
For finite players with ownership map $o$ and complete strict individual rankings $p$,
the result is a permutation of the players. Team $t$ receives the image of its original
seats; if there are no players the empty permutation is returned. Players make no choices.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, asks for an algorithm.
This use of one endowed trading seat per player and the empty case are defined here. -/
noncomputable def allocation (owner : I → T) (p : T → StrictTotalOrder I) : Equiv.Perm I := by
  classical exact if h : Nonempty I then (seats owner p).ttcAllocation else Equiv.refl _

private theorem stable_of_rounds (owner : I → T) (p : T → StrictTotalOrder I) (x : Equiv.Perm I)
    (r : I → ℕ) (sync : ∀ i, r (x i) = r i)
    (earlier : ∀ i j, (p (owner i)).lt j (x i) → r j < r i) (C : Set T) :
    ¬ Blocks owner p x C := by
  classical
  rintro ⟨y, pool, weak, t, ht, gain⟩
  let X := roster owner x
  let Y := roster owner y
  have lost : ∃ j, owner j ∈ C ∧ x j ∉ Y (owner j) := by
    by_contra! no
    have sub : X t ⊆ Y t := by
      intro a ha
      have eq := (mem_roster ..).mp ha
      simpa [eq] using no (x.symm a) (eq ▸ ht)
    have eq : X t = Y t := eq_of_subset_of_card_le sub (by
      dsimp [X, Y]; rw [roster_card owner x, roster_card owner y])
    change Better (p t) (Y t) (X t) at gain
    rw [eq] at gain; exact irrefl (p t) _ gain
  let L := univ.filter fun j => owner j ∈ C ∧ x j ∉ Y (owner j)
  obtain ⟨i, hi, first⟩ := exists_min_image L r (by
    obtain ⟨j, hj⟩ := lost; exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
  obtain ⟨ci, miss⟩ := (mem_filter.mp hi).2
  have xi : x i ∈ X (owner i) := (mem_roster ..).mpr (by simp)
  have better : Better (p (owner i)) (Y (owner i)) (X (owner i)) :=
    (weak _ ci).resolve_left (fun eq => miss (by change x i ∈ roster owner y _; rw [eq]; exact xi))
  obtain ⟨g, gy, gx, best⟩ := better
  have early := earlier i g (best (x i) xi miss)
  have gteam := (mem_roster ..).mp gy
  have gc : owner g ∈ C := by simpa using pool (y.symm g) (gteam ▸ ci)
  -- All coalition receipts before the first loss were retained. Their original donors
  -- are therefore in the coalition. Round preservation makes the map a permutation of E.
  let E := univ.filter fun j => owner j ∈ C ∧ r j < r i
  have maps : Set.MapsTo x E E := by
    intro j hj
    obtain ⟨cj, lt⟩ := (mem_filter.mp hj).2
    have keep : x j ∈ Y (owner j) := by
      by_contra no; exact lt.not_ge (first j (mem_filter.mpr ⟨mem_univ _, cj, no⟩))
    have same := (mem_roster ..).mp keep
    exact mem_filter.mpr ⟨mem_univ _, by simpa using pool (y.symm (x j)) (same ▸ cj),
      (sync j) ▸ lt⟩
  obtain ⟨j, je, jg⟩ := surjOn_of_injOn_of_card_le x maps x.injective.injOn le_rfl
    (mem_filter.mpr ⟨mem_univ g, gc, early⟩ : g ∈ E)
  obtain ⟨cj, lt⟩ := (mem_filter.mp je).2
  have keep : x j ∈ Y (owner j) := by
    by_contra no; exact lt.not_ge (first j (mem_filter.mpr ⟨mem_univ _, cj, no⟩))
  rw [jg] at keep
  have same := (mem_roster ..).mp keep
  exact gx ((mem_roster ..).mpr (by rw [← jg, Equiv.symm_apply_apply]; exact same.symm.trans gteam))

/-- **Team trading cycles rule out weak endowment-coalition blocks.**
For a finite set of players, any initial ownership and strict player orders by owners,
the seat-TTC assignment admits no coalition that can weakly improve all its unordered
rosters and strictly improve one by trading its own initial players. The comparison is
lexicographic, so individually improving every replaced seat is not required. There is
no claim of strategyproofness or stability for arbitrary preferences over player sets.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, asks for an appropriate stable
allocation via adapted trading cycles. The whole-team lexicographic core theorem and its
first-lost-player argument are proved here. -/
theorem allocation_stable (owner : I → T) (p : T → StrictTotalOrder I) (C : Set T) :
    ¬ Blocks owner p (allocation owner p) C := by
  classical
  cases isEmpty_or_nonempty I with
  | inl empty =>
    rintro ⟨y, _, _, t, _, g, hg, _⟩; exact isEmptyElim g
  | inr inhabited =>
    simp only [allocation, dite_eq_left inhabited]
    let M := seats owner p
    apply stable_of_rounds owner p M.ttcAllocation M.ttcRound _ _ C
    · intro i; rw [M.ttcAllocation_apply]; exact M.ttcRound_ttcTrade i
    · intro i j better
      have anti : Antitone M.ttcRemaining := antitone_nat_of_succ_le fun k => by
        rw [M.ttcRemaining_succ]; exact Set.sdiff_subset
      by_contra! le
      have avail : j ∈ M.ttcRemaining (M.ttcRound i) := anti le (M.mem_topCycleAgents_ttcRound j).1
      rw [M.ttcAllocation_apply] at better
      have ne : j ≠ M.ttcTrade i := by
        rintro rfl; exact (p (owner i)).irrefl _ better
      exact (p (owner i)).irrefl _ ((p (owner i)).trans better (M.ttcAssign_best i avail ne).1)

/-- **Voluntary participation at roster level.**
For any finite team endowments and strict player orders, each team regards the TTC roster
as equal to or lexicographically better than its original roster. The outside option is
the team's entire initial bundle, not a list of separately labeled seat comparisons.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, asks for stable allocations;
this owner-level consequence of singleton-coalition stability is proved here. -/
theorem respects_endowment (owner : I → T) (p : T → StrictTotalOrder I) (t : T) :
    let x := roster owner (allocation owner p) t
    let e := roster owner (Equiv.refl _) t
    x = e ∨ Better (p t) x e := by
  classical
  intro x e; by_cases eq : x = e
  · exact Or.inl eq
  · right; apply ((rosterOrder (p t)).total eq).resolve_right
    intro bad; apply allocation_stable owner p {t}
    refine ⟨Equiv.refl _, fun _ h => h, ?_, t, rfl, bad⟩
    intro u hu; obtain rfl : u = t := hu; exact Or.inr bad

/-- **No simultaneous roster improvement, even with unrestricted pooling.**
Consider any rival permutation of a finite player pool. If each owner's rival roster is
equal to or lexicographically better than its roster from seat TTC, then all the rosters
are unchanged. This addresses unlabeled bundles: two permutations can assign different
seats of one team without changing its roster.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, asks for a stability notion;
this grand-coalition efficiency statement about the chosen bundle order is proved here. -/
theorem no_joint_gain (owner : I → T) (p : T → StrictTotalOrder I) (y : Equiv.Perm I)
    (all : ∀ t, roster owner y t = roster owner (allocation owner p) t ∨
      Better (p t) (roster owner y t) (roster owner (allocation owner p) t)) (t : T) :
    roster owner y t = roster owner (allocation owner p) t := by
  apply (all t).resolve_right; intro strict
  exact allocation_stable owner p Set.univ ⟨y, fun _ _ => trivial, fun u _ => all u,
    t, trivial, strict⟩

/-- **Ten-player teams admit quota-preserving lexicographically stable rosters.**
Given any finite number of teams and any strict total player order for each owner, label
players by their original team and an index from zero to nine. The cloned-seat TTC rule
allocates all players, leaves every team with exactly ten, and admits no weakly improving
coalition with one strictly improved roster under the chosen lexicographic extension.
This also covers zero teams, when all assertions about a particular team are vacuous.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.14, p. 192, gives the ten-player setting
and requests a stable allocation after choosing a definition. This specialization of the
lexicographic coalition theorem is proved here. -/
theorem ten_player_teams [Fintype T] (p : T → StrictTotalOrder (T × Fin 10)) :
    let x := allocation Prod.fst p
    (∀ t : T, (roster Prod.fst x t).card = 10) ∧ ∀ C, ¬ Blocks Prod.fst p x C := by
  classical
  intro x
  refine ⟨?_, allocation_stable _ _⟩
  intro t; rw [roster_card]; unfold roster; simp only [card_map]
  have eq : (univ.filter fun i : T × Fin 10 => i.1 = t) = ({t} : Finset T) ×ˢ univ := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
  simp [eq]

end MathlibExt.GameTheory.Matching.TeamTradingCycles
