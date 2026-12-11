/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matching.GaleShapley
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-!
# Following a stable partner in the descending bichromatic point game

**A matched reply wins from either opening color when incident distances are strict.**
The first point is unrestricted, as is the first reply of the opposite color. Each later
move must switch color and strictly shorten the preceding edge. From any opening, replying
with the chosen point's stable partner always gives a legal reply and forces a finite
win if incident distances are distinct, or if the matching is unique even with ties.
No rule deletes visited points. Equal distances on disjoint edges are allowed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, proposes using the unique stable
partner. The strict incident-distance hypothesis, finite strategy certificate and exact
criterion in the presence of ties are established here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.DescendingPartners

open MathlibExt.Combinatorics.Matching.GaleShapley Finset

variable {A B D : Type*} [LinearOrder D]

/-- **A fixed reply rule forces a finite win.**
For two color classes and a linearly ordered cross-color cost $d$, fix a response $s(a)$ of
the opposite color for each point $a$. After the first player chooses $a$, a previous edge
limit $t$ constrains the reply to have cost strictly below $t$; at the opening there is no
limit. After that reply, every $z$ with $d(z, s(a))<d(a, s(a))$ is a legal first-player move.
The same reply rule must force a finite win after each such choice under the new limit
$d(z, s(a))$. A reply leaving no legal first move wins immediately.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, gives the strict-decrease rule.
This inductive strategy predicate and its no-limit opening are defined here. -/
inductive Forces (d : A → B → D) (s : A → B) : A → Option D → Prop
  | reply {a : A} {t : Option D} (legal : ∀ u, t = some u → d a (s a) < u)
      (next : ∀ z, d z (s a) < d a (s a) → Forces d s z (some (d z (s a)))) : Forces d s a t

/-- **A matching with no strictly blocking pair of points.**
Given two color classes, a linearly ordered cost $d$ and a partner bijection $M$, call the
matching weakly stable when no red $a$ and blue $b$ both strictly reduce their assigned
costs by pairing together. This definition admits ties. If every row and every column is
injective, it is ordinary stability for the two strict distance-based preference lists.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.1, p. 180, defines blocking, and Exercise 10.9,
p. 190, orders partners by proximity. The no-strict-blocking formulation allowing ties is
used here; it does not by itself ensure a winning reply in a tied market. -/
def PairStable (d : A → B → D) (M : A ≃ B) : Prop :=
  ∀ a b, ¬ (d a b < d a (M a) ∧ d a b < d (M.symm b) b)

private theorem rank_drop [Fintype A] (w : A → D) {x y : A} (lt : w x < w y) :
    (univ.filter (fun z => w z < w x)).card < (univ.filter (fun z => w z < w y)).card := by
  refine card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨?_, ?_⟩)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2).trans lt⟩
  · intro back
    have h := back (mem_filter.mpr ⟨mem_univ x, lt⟩)
    exact (lt_irrefl _) (mem_filter.mp h).2

/-- **Exact legality criterion for a winning response from every opening.**
Let the first color class A be finite, the second arbitrary, and $d$ linearly ordered. A
rule $s$ forces a finite win from every initial point of A if and only if whenever $z$ can
follow the reply $s(a)$ by a strict decrease, $s(z)$ strictly decreases the cost again.
No metric, injectivity of $s$, or absence of ties is required. Termination uses the number
of response costs strictly below the current one, not a rule against revisiting a point.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, proposes a partner strategy for
plane points. The necessary and sufficient condition for a general finite first color
and fixed response rule is proved here. -/
theorem forces_iff [Finite A] (d : A → B → D) (s : A → B) :
    (∀ a, Forces d s a none) ↔ ∀ a z, d z (s a) < d a (s a) → d z (s z) < d z (s a) := by
  constructor
  · intro all a z lower
    obtain ⟨_, next⟩ := all a
    obtain ⟨legal, _⟩ := next z lower
    exact legal _ rfl
  · intro answer
    let := Fintype.ofFinite A
    let w (a : A) := d a (s a)
    let rank (a : A) := (univ.filter (fun z => w z < w a)).card
    have go (a : A) (t : Option D) (legal : ∀ u, t = some u → w a < u) : Forces d s a t := by
      induction a using (measure rank).wf.induction generalizing t with
      | h a ih =>
        refine .reply legal (fun z hz => ?_)
        have hnext := answer a z hz
        exact ih z (rank_drop w (hnext.trans hz)) _ (fun u hu => (Option.some_inj.mp hu) ▸ hnext)
    exact fun a => go a none (by simp)

private theorem swapped {d : A → B → D} {M : A ≃ B} (s : PairStable d M) :
    PairStable (Function.swap d) M.symm := fun b a h => s a b h.symm

private theorem beats {d : A → B → D} {M : A ≃ B} (s : PairStable d M)
    (rows : ∀ a, Function.Injective (d a)) {a : A} {b : B}
    (shorter : d a b < d (M.symm b) b) : d a (M a) < d a b := by
  apply lt_of_le_of_ne (le_of_not_gt (fun lt => s a b ⟨lt, shorter⟩))
  intro e
  have same := rows a e
  have h : M.symm b = a := M.symm_apply_eq.mpr same.symm
  exact shorter.ne (congrArg (fun z => d z b) h.symm)

/-- **Stable partners give legal winning play for both opening colors.**
Take finite sides, a linearly ordered cost $d$, and a bijection $M$ with no strictly
blocking pair. Each participant's incident costs must be distinct; costs elsewhere may
tie. From any red opening, replying with $M$ forces a finite win; from any blue opening,
replying with its inverse does the same. These guarantees cover every legal sequence of
strictly descending moves, not only the first two edges.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, asks for these winning replies
from either opening color. The explicit row and column no-tie conditions and finite
strategy-tree proof are supplied here. -/
theorem partner_wins [Finite A] [Finite B] (d : A → B → D) (M : A ≃ B) (stable : PairStable d M)
    (rows : ∀ a, Function.Injective (d a)) (cols : ∀ b, Function.Injective (fun a => d a b)) :
    (∀ a, Forces d M a none) ∧ ∀ b, Forces (Function.swap d) M.symm b none := by
  constructor
  · apply (forces_iff ..).mpr; intro a z hz
    exact beats stable rows (b := M a) (by simpa using hz)
  · apply (forces_iff ..).mpr; intro b z hz
    exact beats (swapped stable) cols (b := M.symm b) (by simpa [Function.swap] using hz)

-- If one stable matching were strictly cheaper than another somewhere on side A,
-- take the least such matched cost. Stability at the B endpoint and then at the A
-- endpoint produces another strict improvement at a still lower cost.
private theorem not_cheaper [Finite A] {d : A → B → D} {M N : A ≃ B}
    (sm : PairStable d M) (sn : PairStable d N) (rows : ∀ a, Function.Injective (d a))
    (cols : ∀ b, Function.Injective (fun a => d a b)) (a : A) : ¬ d a (M a) < d a (N a) := by
  classical
  intro h
  let := Fintype.ofFinite A
  let S := univ.filter fun i => d i (M i) < d i (N i)
  obtain ⟨i, hi, least⟩ := exists_min_image S (fun z => d z (M z))
    ⟨a, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have improve := (mem_filter.mp hi).2
  let z := N.symm (M i)
  have lower : d z (M i) < d i (M i) := beats (swapped sn) cols improve
  have next : d z (M z) < d z (M i) := beats sm rows (by simpa using lower)
  have member : z ∈ S := mem_filter.mpr ⟨mem_univ _, by simpa [z] using next⟩
  exact (next.trans lower).not_ge (least z member)

private def order {X : Type*} (f : X → D) (inj : Function.Injective f) : StrictTotalOrder X :=
  ⟨fun x y => f x < f y, fun _ => lt_irrefl _, lt_trans, fun h => lt_or_gt_of_ne (inj.ne h)⟩

/-- **Existence and uniqueness of the stable responding bijection.**
For equally large finite color classes with complete cross-color choices, let $d$ have
linearly ordered values, distinct in each row and in each column. There is exactly one
stable partner bijection. It yields a winning response rule in both opening orientations.
This includes empty sides, when the empty bijection is unique and there is no opening.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §10.3.1 and Lemma 10.3.4, p. 184, give bipartite
uniqueness for strict shared scores; Exercise 10.9, p. 190, proposes the game strategy.
The cost-order formulation, uniqueness proof by descent, and game certificate are given here. -/
theorem exists_unique_partner [Fintype A] [Fintype B] (equal : Fintype.card A = Fintype.card B)
    (d : A → B → D) (rows : ∀ a, Function.Injective (d a))
    (cols : ∀ b, Function.Injective (fun a => d a b)) :
    ∃! M : A ≃ B, PairStable d M ∧ (∀ a, Forces d M a none) ∧
      ∀ b, Forces (Function.swap d) M.symm b none := by
  let p := fun a => order (d a) (rows a)
  let q := fun b => order (fun a => d a b) (cols b)
  obtain ⟨M, sm⟩ := gale_shapley_exists_stable_matching_general equal p q
  have s : PairStable d M := sm
  refine ⟨M, ⟨s, partner_wins d M s rows cols⟩, ?_⟩
  rintro N ⟨sn, _⟩
  exact Equiv.ext (fun a => rows a (le_antisymm (le_of_not_gt (not_cheaper s sn rows cols a))
    (le_of_not_gt (not_cheaper sn s rows cols a))))

private theorem unique_one_side [Finite A] [Finite B] {d : A → B → D} {M : A ≃ B}
    (unique : ∀ N, PairStable d N → N = M) (a z : A) (step : d z (M a) < d a (M a)) :
    d z (M z) < d z (M a) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  -- Refine all ties, favoring the proposed edge over every other edge at its distance.
  let target : A × B := (z, M a)
  let key (e : A × B) : ℕ := if e = target then 0 else (Fintype.equivFin _ e).val + 1
  have inj : Function.Injective key := by
    intro e f eq; unfold key at eq; split_ifs at eq with h h' h' <;> try omega
    · exact h.trans h'.symm
    · exact (Fintype.equivFin _).injective (Fin.ext (by omega))
  let d' (i : A) (j : B) := toLex (d i j, key (i, j))
  have row (i : A) : Function.Injective (d' i) := by
    intro j k h; exact congrArg Prod.snd (inj (congrArg Prod.snd (toLex.injective h)))
  have col (j : B) : Function.Injective (fun i => d' i j) := by
    intro i k h; exact congrArg Prod.fst (inj (congrArg Prod.snd (toLex.injective h)))
  obtain ⟨N, ⟨hs, _⟩, _⟩ := exists_unique_partner (Fintype.card_congr M) d' row col
  have less {i j k l} (h : d i j < d k l) : d' i j < d' k l := Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  have hn : PairStable d N := fun i j h => hs i j ⟨less h.1, less h.2⟩
  obtain rfl := unique N hn
  have hne : z ≠ a := by rintro rfl; exact step.false
  by_contra! notBetter
  apply hs z (N a)
  refine ⟨?_, less (by simpa using step)⟩
  rcases lt_or_eq_of_le notBetter with lt | eq
  · exact less lt
  · apply Prod.Lex.toLex_lt_toLex.mpr; right
    refine ⟨eq, ?_⟩
    have ne : (z, N z) ≠ target := fun h => hne (N.injective (congrArg Prod.snd h))
    simp [key, ne, target] at *

/-- **Uniqueness suffices even when some incident distances tie.**
In a balanced finite two-color market, suppose the given bijection is the only matching
without a pair of strict improvements for the linearly ordered costs. Then its partner
rule wins from either color, without any no-tie assumption. If a possible move shortens
one edge but only ties the required reply, breaking that tie in favor of the new edge
would give another weakly stable matching. Arbitrary tie-breaking without uniqueness is
not asserted to work in the original strict-decrease game.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, proposes the unique partner
rule. The result for a literally unique weakly stable matching with ties and the argument
using a targeted refinement are proved here. -/
theorem unique_partner_wins [Finite A] [Finite B] (d : A → B → D) (M : A ≃ B)
    (unique : ∀ N, PairStable d N ↔ N = M) :
    (∀ a, Forces d M a none) ∧ ∀ b, Forces (Function.swap d) M.symm b none := by
  refine ⟨(forces_iff ..).mpr (unique_one_side (fun N => (unique N).mp)), (forces_iff ..).mpr ?_⟩
  apply unique_one_side
  intro N hs
  exact congrArg Equiv.symm ((unique N.symm).mp (swapped hs))

/-- **A winning reply rule permits at most one round per first-color point.**
Let A be finite, let costs be linearly ordered, and suppose the fixed opposite-color rule
$s$ wins from every A opening. In any finite list of first-player choices, assume each
successive choice strictly shortens the edge to the preceding reply. Then no A point occurs
twice, and the list has length at most $|A|$. This is a consequence of the replies, not a
restriction on the opponent. It applies to prefixes as well as completed games.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, requires successively closer
points. The no-repeat conclusion and round bound under a winning rule are proved here. -/
theorem round_bound [Fintype A] {d : A → B → D} {s : A → B} (win : ∀ a, Forces d s a none)
    (l : List A) (legal : l.IsChain (fun a z => d z (s a) < d a (s a))) :
    l.Nodup ∧ l.length ≤ Fintype.card A := by
  let R (a z : A) := d z (s z) < d a (s a)
  let : Trans R R R := ⟨fun ha hb => lt_trans hb ha⟩
  have chain : l.IsChain R := legal.imp (fun {a z} h => ((forces_iff d s).mp win a z h).trans h)
  have neq {a z : A} (h : R a z) : a ≠ z := by rintro rfl; exact (lt_irrefl _) h
  have nodup : l.Nodup := chain.pairwise.imp (fun h => neq h)
  exact ⟨nodup, nodup.length_le_card⟩

/-- **Descending bichromatic distances in a metric space.**
Take two equally large finite labeled families of points in a metric space, in particular
the Euclidean plane. For each red point assume the distances to distinct blue labels differ,
and impose the reverse condition for each blue point. Then a stable bijection exists whose
partner response wins the strict-distance game from either color, including every opening
and every legal continuation. Equal lengths for edges with no common endpoint are allowed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, asks about plane distances.
The metric-space conclusion with explicit local strictness and both orientations is proved here. -/
theorem metric_partner [Fintype A] [Fintype B] {X : Type*} [MetricSpace X]
    (red : A → X) (blue : B → X) (equal : Fintype.card A = Fintype.card B)
    (rows : ∀ a, Function.Injective (fun b => dist (red a) (blue b)))
    (cols : ∀ b, Function.Injective (fun a => dist (blue b) (red a))) :
    ∃ M : A ≃ B, PairStable (fun a b => dist (red a) (blue b)) M ∧
      (∀ a, Forces (fun i j => dist (red i) (blue j)) M a none) ∧
      ∀ b, Forces (fun j i => dist (blue j) (red i)) M.symm b none := by
  have hc (b : B) : Function.Injective (fun a => dist (red a) (blue b)) := by
    simpa only [dist_comm (blue b)] using cols b
  obtain ⟨M, ⟨stable, left, right⟩, _⟩ := exists_unique_partner equal _ rows hc
  refine ⟨M, stable, left, ?_⟩
  simpa only [Function.swap, dist_comm (blue _)] using right

/-- **An incident distance tie can defeat every response.**
Put red points at real coordinates $0, 4$ and blue points at $-1, 1$, labeled `false, true`
in each color. These four points may equally be placed on a line in the plane. Pairing
equal labels gives no strictly blocking pair. Nevertheless, if the first player opens at
$4$, after either blue reply it can move to $0$. Both blue points are then exactly one
unit away, so no strict blue response exists, regardless of the strategy.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.9, p. 190, uses strictly closer moves and
a unique stable matching. The tied collinear counterexample is derived here. -/
theorem tied_line : let red (a : Bool) : ℝ := if a then 4 else 0
    let blue (b : Bool) : ℝ := if b then 1 else -1
    let d (a b : Bool) := dist (red a) (blue b)
    PairStable d (Equiv.refl Bool) ∧
      (∀ b, d false b < d true b ∧ ∀ b', ¬ d false b' < d false b) ∧
      ∀ s : Bool → Bool, ¬ Forces d s true none := by
  intro red blue d
  have stop (b : Bool) : d false b < d true b ∧ ∀ b', ¬ d false b' < d false b := by
    constructor
    · cases b <;> norm_num [d, red, blue, Real.dist_eq]
    · intro b'; cases b <;> cases b' <;> norm_num [d, red, blue, Real.dist_eq]
  refine ⟨?_, stop, ?_⟩
  · intro a b; cases a <;> cases b <;> norm_num [d, red, blue, Real.dist_eq]
  · rintro s ⟨_, next⟩
    obtain ⟨legal, _⟩ := next false (stop (s true)).1
    exact (stop (s true)).2 (s false) (legal _ rfl)

end MathlibExt.GameTheory.Matching.DescendingPartners
