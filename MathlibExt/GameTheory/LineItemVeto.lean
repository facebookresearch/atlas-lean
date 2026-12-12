/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SubgamePerfectEquilibrium
import Mathlib.Tactic

/-!
# Line-item veto and commitment

**More choices can lower the responder's payoff.** A legislature proposes one of four packages;
the executive observes it and chooses what to enact. When the executive can remove a single
item from the joint package, all pure subgame-perfect profiles yield the empty package rather
than the joint package under the ordinary veto. The comparison assumes the specified strict
rankings and does not apply to arbitrary preferences.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Example 6.1.3 and Figure 6.2, pp. 115–117, for the
menus, preferences and payoff loss. The caption names military spending as the result; with the
payoffs shown, a military-only proposal is vetoed. The full ordinal correspondence is proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LineItemVeto

open PerfectInfoGame

/-- **Strict legislative and executive preferences.** Packages $0,1,2,3$ denote neither item,
military only, jobs only and both items, respectively. Player false is the legislature and prefers
military to both to neither to jobs. Player true is the executive and interchanges military and
jobs in that ordering. Larger ranks denote preferred enacted packages.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Example 6.1.3, p. 115, for the payoff ordering. -/
def rank (player : Bool) (bill : Fin 4) : ℕ :=
  if bill = 0 then 1 else if bill = 3 then 2
  else if (player = true ∧ bill = 2) ∨ (player = false ∧ bill = 1) then 3 else 0

/-- **Ordinal payoff hypothesis.** For each of the two players and every pair of enacted packages,
real utility $u$ orders the packages exactly as the specified ranks do. The magnitudes and units
of utility may differ between players.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Example 6.1.3, p. 115, for the numerical table;
its ordinal generalization is used here. -/
def RespectsRanks (u : Fin 4 → Bool → ℝ) : Prop :=
  ∀ player x y, u x player ≤ u y player ↔ rank player x ≤ rank player y

/-- **Executive response menu.** The number of legal dispositions minus one is zero for an
empty proposal, three for the joint proposal under line-item veto, and one otherwise. Thus a
menu has respectively $1$, $4$ or $2$ actions; no action adds an unproposed item.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Figure 6.2, p. 117; this indexing is defined here. -/
def menuExtra (lineItem : Bool) (proposal : Fin 4) : ℕ :=
  if proposal = 0 then 0 else if lineItem = true ∧ proposal = 3 then 3 else 1

/-- **Enacted package.** For a joint proposal under line-item veto, the executive chooses any
of the four subsets, indexed by the resulting package. Otherwise action zero enacts nothing and
the other available action signs the proposal unchanged. Codes $0,1,2,3$ mean neither, military,
jobs and both, in that order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, §6.1, Example 6.1.3 and Figure 6.2, pp. 115–117, for the
packages available at each proposal. The numeric package and action labels are defined here. -/
def enact (lineItem : Bool) (b : Fin 4) (k : Fin (menuExtra lineItem b + 1)) : Fin 4 :=
  if h : lineItem = true ∧ b = 3 then
    ⟨k.val, by simpa [menuExtra, h.1, h.2] using k.isLt⟩
  else if k = 0 then 0 else b

/-- **Veto game tree.** At the root the legislature proposes any of the four packages. The
executive then chooses from the menu for that proposal, observed in full. Each leaf pays the
utility vector $u$ of the enacted package. The Boolean rule flag selects ordinary (false) or
line-item (true) veto; there is no chance move.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, §6.1, Example 6.1.3 and Figure 6.2, pp. 115–117, give the
ordinary and item-veto trees with numerical payoffs. The Boolean encoding and the tree
parameterized by an arbitrary real utility function are defined here. -/
def tree (u : Fin 4 → Bool → ℝ) (lineItem : Bool) : PerfectInfoGame Bool :=
  .node false fun b : Fin 4 => .node true fun k => .leaf (u (enact lineItem b k))

/-- **Complete pure profile.** Choose a proposal $a$ and prescribe a legal response $d(b)$
after every proposal $b$, including ones not made. The resulting profile is on the two-stage
tree for the indicated veto rule and payoff function.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Figure 6.2, p. 117; this encoding is defined here. -/
def plan (u : Fin 4 → Bool → ℝ) (v : Bool) (a : Fin 4) (d : ∀ b, Fin (menuExtra v b + 1)) :
    Profile (tree u v) :=
  .node false _ a fun b => .node true _ (d b) fun _ => .leaf _

/-- **Optimal executive actions.** Under the stated rankings, a military-only proposal is
vetoed and a jobs-only proposal is signed. Both items together are signed under ordinary veto;
under line-item veto only jobs survive. An empty proposal has a single disposition.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Example 6.1.3 and Figure 6.2, pp. 115–117;
the continuation rule for all four proposals is derived here. -/
def executiveReply (v : Bool) (b : Fin 4) : Fin (menuExtra v b + 1) :=
  if b = 0 ∨ b = 1 then 0 else if v = true ∧ b = 3 then 2 else 1

private theorem last_stage : ∀ v b (a : Fin (menuExtra v b + 1)),
    (∀ k, rank true (enact v b k) ≤ rank true (enact v b a)) ↔ a = executiveReply v b := by
  decide

private theorem first_stage : ∀ (v : Bool) (a : Fin 4),
    (∀ b, rank false (enact v b (executiveReply v b)) ≤
      rank false (enact v a (executiveReply v a))) ↔
      (if v then a = 0 ∨ a = 1 else a = 3) := by decide

private theorem leaf_profile {pay : Bool → ℝ} (p : Profile (.leaf pay)) : p = .leaf pay := by
  cases p; rfl

private theorem last_form {n : ℕ} (V : Fin (n + 1) → Bool → ℝ)
    (p : Profile (.node true fun k => .leaf (V k))) :
    ∃ a, p = .node true (fun k => .leaf (V k)) a (fun k => .leaf (V k)) := by
  cases p with
  | node _ _ a sub =>
    exact ⟨a, congrArg (Profile.node true _ a) (funext fun k => leaf_profile (sub k))⟩

private theorem complete (u : Fin 4 → Bool → ℝ) (v : Bool) (p : Profile (tree u v)) :
    ∃ a d, p = plan u v a d := by
  cases p with
  | node _ _ a sub =>
    choose d hd using fun b => last_form (fun k => u (enact v b k)) (sub b)
    exact ⟨a, d, congrArg (Profile.node false _ a) (funext hd)⟩

private theorem plan_iff (u : Fin 4 → Bool → ℝ) (hu : RespectsRanks u) (v : Bool) (a : Fin 4)
    (d : ∀ b, Fin (menuExtra v b + 1)) :
    (plan u v a d).IsSubgamePerfect ↔
      (if v then a = 0 ∨ a = 1 else a = 3) ∧ d = executiveReply v := by
  rw [Profile.isSubgamePerfect_iff_isBackwardInduction]
  constructor
  · intro h
    cases h with
    | node opt subs =>
      have replies (b : Fin 4) : d b = executiveReply v b := by
        apply (last_stage v b (d b)).mp
        cases subs b with
        | node hresp _ => exact fun k => (hu true _ _).mp (hresp k)
      have eq := funext replies
      refine ⟨(first_stage v a).mp (fun b => ?_), eq⟩
      rw [← eq]
      exact (hu false _ _).mp (opt b)
  · rintro ⟨ha, rfl⟩
    apply Profile.IsBackwardInduction.node
    · exact fun b => (hu false _ _).mpr ((first_stage v a).mpr ha b)
    · intro b
      exact Profile.IsBackwardInduction.node
        (fun k => (hu true _ _).mpr ((last_stage v b _).mpr rfl k)) (fun _ => .leaf _)

/-- **Full pure subgame-perfect correspondence.** Write $M,J,B,0$ for military only, jobs only,
both and neither. Suppose the legislature ranks $M>B>0>J$ and the executive ranks $J>B>0>M$.
The complete pure equilibria have these replies on and off path: enact nothing after $0$ or
$M$, enact $J$ after $J$, and after $B$ enact $B$ under ordinary veto or $J$ under item veto.
The sole ordinary equilibrium proposal is $B$. The possible item-veto openings are $0$ and $M$;
both leave nothing enacted. Each listed opening with the listed replies is subgame perfect.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Example 6.1.3 and Figure 6.2, pp. 115–117, for the
payoffs and game rules; the exact pure correspondence, including tied openings, is proved here. -/
theorem subgamePerfect_iff (u : Fin 4 → Bool → ℝ) (hu : RespectsRanks u)
    (v : Bool) (p : Profile (tree u v)) :
    p.IsSubgamePerfect ↔ ∃ a : Fin 4, (if v then a = 0 ∨ a = 1 else a = 3) ∧
      p = plan u v a (executiveReply v) := by
  obtain ⟨a, d, rfl⟩ := complete u v p
  constructor
  · intro hp
    obtain ⟨ha, rfl⟩ := (plan_iff u hu v a d).mp hp
    exact ⟨a, ha, rfl⟩
  · rintro ⟨k, hk, eq⟩
    exact eq ▸ (plan_iff u hu v k (executiveReply v)).mpr ⟨hk, rfl⟩

/-- **Line-item veto lowers executive utility here.** Let $M,J,B,0$ be military only, jobs only,
both and neither. Assume the legislature ranks $M>B>0>J$ and the executive ranks $J>B>0>M$,
with arbitrary real utilities giving those orders. Every pure subgame-perfect profile pays the
vector for $B$ under ordinary veto and the vector for $0$ under line-item veto. Thus every
comparison between the two rules' pure subgame-perfect outcomes is a strict executive loss.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §6.1, Example 6.1.3 and Figure 6.2, pp. 115–117, for the
payoff-loss example. The enacted outcomes and strict ordinal comparison follow from the payoff
entries rather than the figure caption and are proved here. -/
theorem line_item_veto_lowers_payoff (u : Fin 4 → Bool → ℝ) (hu : RespectsRanks u)
    (ordinary : Profile (tree u false)) (item : Profile (tree u true))
    (h₁ : ordinary.IsSubgamePerfect) (h₂ : item.IsSubgamePerfect) :
    ordinary.outcome = u 3 ∧ item.outcome = u 0 ∧ item.outcome true < ordinary.outcome true := by
  obtain ⟨a, ha, rfl⟩ := (subgamePerfect_iff u hu false ordinary).mp h₁
  obtain ⟨b, hb, rfl⟩ := (subgamePerfect_iff u hu true item).mp h₂
  change a = 3 at ha
  change b = 0 ∨ b = 1 at hb
  subst a
  have hlt : u 0 true < u 3 true := lt_of_not_ge fun h =>
    (by decide : ¬ rank true 3 ≤ rank true 0) ((hu true 3 0).mp h)
  rcases hb with rfl | rfl <;> exact ⟨rfl, rfl, hlt⟩

end MathlibExt.GameTheory.LineItemVeto
