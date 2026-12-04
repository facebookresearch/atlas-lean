/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Rank-based complementation of Büchi automata
-/
module

public import Cslib.Computability.Automata.NA.BuchiEquiv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Rank-based complementation of Büchi automata

Kupferman and Vardi complement a nondeterministic Büchi automaton `a` with `n` states by an
automaton that reads a word while guessing, level by level, a ranking of the run DAG of `a` on
it: ranks in `{0, …, 2n}` that never increase along edges and are even on accepting states. The
word is rejected by `a` exactly when such a ranking exists in which every infinite path gets
trapped in an odd rank, and a breakpoint construction (the states reached since the last
breakpoint along paths of even rank) turns this into a Büchi condition.

## Main definitions

* `Cslib.Automata.NA.Buchi.RankState`: the states of the complement for a rank bound `N`: a
  support, an obligation set and a level ranking with values in `{0, …, N}`.
* `Cslib.Automata.NA.Buchi.rankComplement`: the complement automaton for a rank bound `N`.

## Main results

* `Cslib.Automata.NA.Buchi.language_rankComplement`: if the states of `a` form a finite type
  with `n` elements and `2 * n ≤ N`, then `rankComplement a N` accepts exactly the infinite words
  that `a` rejects.
* `Cslib.Automata.NA.Buchi.buchi_complement_bounded`: there is a constant `c` such that every
  Büchi automaton with states `Fin n` over an alphabet `Fin k` has a complement with states
  `Fin m` for some `m ≤ 2 ^ (c * n * (Nat.log2 (n + 1) + 1))`; the proof takes `c = 4`.

## Implementation notes

If the complement accepts a word, then along every run of `a` the guessed ranks never increase,
so they are eventually constant, and the constant is even if the run visits accepting states
infinitely often; the run then stays in the obligation sets from the next breakpoint on, so no
later breakpoint is reached.

If `a` rejects the word, the ranks come from Kupferman and Vardi's pruning of the run DAG
(vertices `(q, l)`, a state reachable at time `l`): it removes alternately the finite vertices
(all vertices they reach lie below some level) and the safe ones (they reach no accepting vertex),
and the rank of a vertex is the step at which it is removed. A vertex that is not finite has a
successor that is not finite (a finitely branching König step), so if vertices remain after
removing the finite ones but none of them is safe, `a` accepts the word. Hence, while vertices
remain, each round of two steps removes a vertex from every level beyond some point, and ranks
`0, …, 2n` suffice. The ranks and the induced obligation sets form an accepting run of the
complement: if the obligation sets were eventually never empty, the largest rank in them would be
eventually constant and even, and the vertices of that rank would form arbitrarily long chains
from finitely many finite vertices.

## References

* O. Kupferman and M. Y. Vardi, "Weak alternating automata are not that weak", *ACM Transactions
  on Computational Logic* 2 (2001), 408-429, Sections 3 and 5.2.
* S. Schewe, "Büchi complementation made tight", *STACS 2009*, LIPIcs 3 (2009), 661-672,
  Section 2.
-/

@[expose] public section

namespace Cslib.Automata.NA.Buchi

open Filter ωAcceptor

variable {State Symbol : Type*}

/-- **States of the rank-based Büchi complement.** For a type `State` and a rank bound `N`, a
state consists of a finite set `support` of elements of `State`, a finite set `owing` of elements
of `State`, and a level ranking `rank` that assigns to every element of `State` a value in
`Fin (N + 1)`, that is a number in `{0, …, N}`.

Source: O. Kupferman and M. Y. Vardi, "Weak alternating automata are not that weak", *ACM
Transactions on Computational Logic* 2 (2001), 408-429, Section 5.2, where a state is a level
ranking with values in `{0, …, 2n}` or undefined, together with a set of states; here the states
with a defined rank form the separate set `support`, as in S. Schewe, "Büchi complementation
made tight", *STACS 2009*, LIPIcs 3 (2009), 661-672, Proposition 2.2. -/
structure RankState (State : Type*) (N : ℕ) where
  /-- The support. -/
  support : Finset State
  /-- The obligation set. -/
  owing : Finset State
  /-- The level ranking. -/
  rank : State → Fin (N + 1)

instance {N : ℕ} [Fintype State] [DecidableEq State] : Fintype (RankState State N) :=
  Fintype.ofEquiv (Finset State × Finset State × (State → Fin (N + 1)))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun x => (x.support, x.owing, x.rank)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

-- The number of states of the complement: `2 ^ n * 2 ^ n * (N + 1) ^ n`.
theorem card_rankState [Fintype State] [DecidableEq State] (N : ℕ) :
    Fintype.card (RankState State N) =
      2 ^ Fintype.card State * 2 ^ Fintype.card State * (N + 1) ^ Fintype.card State := by
  rw [Fintype.card_congr (β := Finset State × Finset State × (State → Fin (N + 1)))
    { toFun := fun x => (x.support, x.owing, x.rank)
      invFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
    Fintype.card_fin, mul_assoc]

/-- **Rank-based complement of a Büchi automaton.** For a nondeterministic Büchi automaton `a`
with states `State` over `Symbol` and a rank bound `N`, this is the nondeterministic Büchi
automaton with states `RankState State N` over `Symbol` such that:

* it moves from `x` to `y` reading `σ` exactly when (1) every `σ`-successor `q'` of every
  `q ∈ x.support` lies in `y.support`, with `y.rank q' ≤ x.rank q`; (2) every accepting state of
  `a` in `y.support` has an even rank in `y`; and (3) `y.owing` is the set of the states of
  `y.support` with an even rank in `y` that are `σ`-successors of states of `x.owing`, or of all
  states of `y.support` with an even rank in `y` if `x.owing` is empty;
* its start states are the states whose support contains every start state of `a` and whose
  obligation set `owing` is empty;
* its accepting states are the states whose obligation set is empty.

Source: a variant of the complement of O. Kupferman and M. Y. Vardi, "Weak alternating automata
are not that weak", *ACM Transactions on Computational Logic* 2 (2001), 408-429, Section 5.2,
whose states are a level ranking into `{0, …, 2n}` or undefined, even on accepting states, and a
set of states owing a visit to an odd rank, with a single start state. S. Schewe, "Büchi
complementation made tight", *STACS 2009*, LIPIcs 3 (2009), 661-672, Proposition 2.2, keeps the
states with a defined rank as a separate support, which there is exactly the set of successors of
the previous support. Here the rank bound `N` is a parameter, the support may contain more states
than those successors, every state whose support contains the start states of `a` and whose
obligation set is empty is a start state, and even ranks on accepting states are required of the
target of each transition. -/
def rankComplement (a : Buchi State Symbol) (N : ℕ) : Buchi (RankState State N) Symbol where
  Tr x σ y :=
    (∀ q ∈ x.support, ∀ q', a.Tr q σ q' → q' ∈ y.support ∧ y.rank q' ≤ x.rank q) ∧
    (∀ q ∈ y.support, q ∈ a.accept → Even (y.rank q : ℕ)) ∧
    (∀ q', q' ∈ y.owing ↔
      q' ∈ y.support ∧ Even (y.rank q' : ℕ) ∧ (x.owing = ∅ ∨ ∃ q ∈ x.owing, a.Tr q σ q'))
  start := {x | (∀ q ∈ a.start, q ∈ x.support) ∧ x.owing = ∅}
  accept := {x | x.owing = ∅}

-- The transitions, start states and accepting states of the complement, unfolded.
theorem rankComplement_tr {a : Buchi State Symbol} {N : ℕ} {x y : RankState State N}
    {σ : Symbol} :
    (a.rankComplement N).Tr x σ y ↔
      (∀ q ∈ x.support, ∀ q', a.Tr q σ q' → q' ∈ y.support ∧ y.rank q' ≤ x.rank q) ∧
      (∀ q ∈ y.support, q ∈ a.accept → Even (y.rank q : ℕ)) ∧
      (∀ q', q' ∈ y.owing ↔
        q' ∈ y.support ∧ Even (y.rank q' : ℕ) ∧ (x.owing = ∅ ∨ ∃ q ∈ x.owing, a.Tr q σ q')) :=
  Iff.rfl

theorem mem_rankComplement_start {a : Buchi State Symbol} {N : ℕ} {x : RankState State N} :
    x ∈ (a.rankComplement N).start ↔ (∀ q ∈ a.start, q ∈ x.support) ∧ x.owing = ∅ :=
  Iff.rfl

theorem mem_rankComplement_accept {a : Buchi State Symbol} {N : ℕ} {x : RankState State N} :
    x ∈ (a.rankComplement N).accept ↔ x.owing = ∅ :=
  Iff.rfl

-- If the complement accepts a word, the automaton rejects it.
private theorem notMem_language_of_mem_rankComplement (a : Buchi State Symbol) (N : ℕ)
    {xs : ωSequence Symbol} (hB : xs ∈ language (a.rankComplement N)) : xs ∉ language a := by
  rintro ⟨rs, ⟨hr0, hrtr⟩, hracc⟩
  obtain ⟨ys, ⟨hy0, hytr⟩, hyacc⟩ := hB
  have hy0' := mem_rankComplement_start.1 hy0
  have hytr' : ∀ i, _ := fun i => rankComplement_tr.1 (hytr i)
  -- the run of `a` stays in the supports
  have hS : ∀ i, rs i ∈ (ys i).support := by
    intro i
    induction i with
    | zero => exact hy0'.1 _ hr0
    | succ i ih => exact ((hytr' i).1 _ ih _ (hrtr i)).1
  -- its ranks never increase, so they are eventually constant
  have hmono : ∀ i, ((ys (i + 1)).rank (rs (i + 1)) : ℕ) ≤ (ys i).rank (rs i) :=
    fun i => ((hytr' i).1 _ (hS i) _ (hrtr i)).2
  obtain ⟨i₀, hi₀⟩ := WellFoundedLT.antitone_chain_condition
    (antitone_nat_of_succ_le (f := fun i => ((ys i).rank (rs i) : ℕ)) hmono)
  -- the eventual rank is even, as the run visits accepting states infinitely often
  obtain ⟨i, hi, hacc⟩ := Filter.frequently_atTop.1 hracc (i₀ + 1)
  have heven : Even ((ys i₀).rank (rs i₀) : ℕ) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hi₀ (j + 1) (by omega)]
    exact (hytr' j).2.1 _ (hS (j + 1)) hacc
  -- after a breakpoint past `i₀`, the run stays in the obligation sets
  obtain ⟨i₁, hi₁, hempty⟩ := Filter.frequently_atTop.1 hyacc i₀
  have hown : ∀ j ≥ i₁ + 1, rs j ∈ (ys j).owing := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      refine ((hytr' i₁).2.2 _).2 ⟨hS _, ?_, Or.inl (mem_rankComplement_accept.1 hempty)⟩
      rw [← hi₀ (i₁ + 1) (by omega)]
      exact heven
    | succ j hj ih =>
      refine ((hytr' j).2.2 _).2 ⟨hS _, ?_, Or.inr ⟨_, ih, hrtr _⟩⟩
      rw [← hi₀ (j + 1) (by omega)]
      exact heven
  -- so no later breakpoint is reached
  obtain ⟨i₂, hi₂, hempty₂⟩ := Filter.frequently_atTop.1 hyacc (i₁ + 1)
  have hmem := hown i₂ hi₂
  rw [mem_rankComplement_accept.1 hempty₂] at hmem
  simp at hmem

/-! ### The run DAG and its ranks -/

namespace RankComplement

variable (a : Buchi State Symbol) (xs : ωSequence Symbol)

-- The vertex `(q, l)` of the run DAG of `a` on `xs`: some run prefix is at `q` at time `l`.
private def Reachable (v : State × ℕ) : Prop :=
  ∃ p : ℕ → State, p 0 ∈ a.start ∧ (∀ i < v.2, a.Tr (p i) (xs i) (p (i + 1))) ∧ p v.2 = v.1

-- An edge of the run DAG between two vertices of `G`.
private def Edge (G : Set (State × ℕ)) (u v : State × ℕ) : Prop :=
  u ∈ G ∧ v ∈ G ∧ v.2 = u.2 + 1 ∧ a.Tr u.1 (xs u.2) v.1

-- Reachability inside `G`.
private abbrev Reach (G : Set (State × ℕ)) : State × ℕ → State × ℕ → Prop :=
  Relation.ReflTransGen (Edge a xs G)

-- Kupferman and Vardi's finite (endangered) vertices: all vertices reachable inside `G` lie
-- below some level.
private def IsFin (G : Set (State × ℕ)) (v : State × ℕ) : Prop :=
  ∃ L, ∀ u, Reach a xs G v u → u.2 < L

-- Kupferman and Vardi's safe vertices: no vertex reachable inside `G` is accepting.
private def IsFree (G : Set (State × ℕ)) (v : State × ℕ) : Prop :=
  ∀ u, Reach a xs G v u → u.1 ∉ a.accept

private def pruneFin (G : Set (State × ℕ)) : Set (State × ℕ) :=
  {v | v ∈ G ∧ ¬IsFin a xs G v}

private def pruneFree (G : Set (State × ℕ)) : Set (State × ℕ) :=
  {v | v ∈ G ∧ ¬IsFree a xs G v}

-- The dags `G₀ ⊇ G₁ ⊇ ⋯`: remove the finite vertices at even steps and the safe ones at odd
-- steps.
private def stage : ℕ → Set (State × ℕ)
  | 0 => {v | Reachable a xs v}
  | r + 1 => if Even r then pruneFin a xs (stage r) else pruneFree a xs (stage r)

variable {a xs}

private theorem Reachable.succ {v : State × ℕ} (hv : Reachable a xs v) {q' : State}
    (h : a.Tr v.1 (xs v.2) q') : Reachable a xs (q', v.2 + 1) := by
  obtain ⟨p, hp0, hpt, hpv⟩ := hv
  refine ⟨Function.update p (v.2 + 1) q', ?_, fun i hi => ?_, by simp⟩
  · rw [Function.update_of_ne (by omega)]
    exact hp0
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hpt i hi
    · rw [Function.update_of_ne (by omega), Function.update_self, hpv]
      exact h

private theorem reachable_zero {q : State} (hq : q ∈ a.start) : Reachable a xs (q, 0) :=
  ⟨fun _ => q, hq, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩

private theorem Reach.mem {G : Set (State × ℕ)} {u v : State × ℕ} (hu : u ∈ G)
    (h : Reach a xs G u v) : v ∈ G := by
  induction h with
  | refl => exact hu
  | tail _ hbc _ => exact hbc.2.1

private theorem Reach.level_le {G : Set (State × ℕ)} {u v : State × ℕ}
    (h : Reach a xs G u v) : u.2 ≤ v.2 := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => rw [hbc.2.2.1]; omega

private theorem Reach.eq_of_level_eq {G : Set (State × ℕ)} {u v : State × ℕ}
    (h : Reach a xs G u v) (hl : v.2 = u.2) : v = u := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨w, huw, hwv⟩
  · rfl
  · have := Reach.level_le hwv
    rw [huw.2.2.1] at this
    omega

private theorem IsFin.of_edge {G : Set (State × ℕ)} {v w : State × ℕ} (hv : IsFin a xs G v)
    (h : Edge a xs G v w) : IsFin a xs G w := by
  obtain ⟨L, hL⟩ := hv
  exact ⟨L, fun u hu => hL u (Relation.ReflTransGen.head h hu)⟩

private theorem IsFree.of_reach {G : Set (State × ℕ)} {v w : State × ℕ} (hv : IsFree a xs G v)
    (h : Reach a xs G v w) : IsFree a xs G w :=
  fun u hu => hv u (h.trans hu)

-- König's step, for finitely many states: a vertex that is not finite in `G` has a successor in
-- `G` that is not finite in `G`.
private theorem exists_edge_not_isFin [Finite State] {G : Set (State × ℕ)} {v : State × ℕ}
    (h : ¬IsFin a xs G v) : ∃ w, Edge a xs G v w ∧ ¬IsFin a xs G w := by
  have := Fintype.ofFinite State
  by_contra hcon
  push Not at hcon
  apply h
  have hb : ∀ q : State, ∃ L, Edge a xs G v (q, v.2 + 1) →
      ∀ u, Reach a xs G (q, v.2 + 1) u → u.2 < L := by
    intro q
    by_cases hq : Edge a xs G v (q, v.2 + 1)
    · obtain ⟨L, hL⟩ := hcon _ hq
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' hq⟩
  choose b hb using hb
  refine ⟨max (v.2 + 1) (Finset.univ.sup b), fun u hu => ?_⟩
  rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨⟨q, l⟩, hvw, hwu⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  · obtain rfl : l = v.2 + 1 := hvw.2.2.1
    exact lt_of_lt_of_le (hb q hvw u hwu)
      (le_trans (Finset.le_sup (Finset.mem_univ q)) (le_max_right _ _))

private theorem exists_edge_pruneFin [Finite State] {G : Set (State × ℕ)} {v : State × ℕ}
    (hv : v ∈ pruneFin a xs G) : ∃ w, Edge a xs (pruneFin a xs G) v w := by
  obtain ⟨w, hvw, hw⟩ := exists_edge_not_isFin hv.2
  exact ⟨w, hv, ⟨hvw.2.1, hw⟩, hvw.2.2⟩

-- For finitely many states, a vertex that is not finite in `G` has descendants at every later
-- level among the vertices that are not finite in `G`.
private theorem exists_reach_pruneFin [Finite State] {G : Set (State × ℕ)} {v : State × ℕ}
    (hv : v ∈ pruneFin a xs G) (k : ℕ) :
    ∃ u, Reach a xs (pruneFin a xs G) v u ∧ u.2 = v.2 + k := by
  induction k with
  | zero => exact ⟨v, Relation.ReflTransGen.refl, rfl⟩
  | succ k ih =>
    obtain ⟨u, hvu, hu⟩ := ih
    obtain ⟨w, hw⟩ := exists_edge_pruneFin (Reach.mem hv hvu)
    exact ⟨w, hvu.tail hw, by rw [hw.2.2.1, hu]; omega⟩

-- If every vertex of `H` has a successor in `H` and reaches an accepting vertex inside `H`,
-- then `a` accepts `xs`.
private theorem mem_language_of_forall_not_isFree {H : Set (State × ℕ)}
    (hH : ∀ v ∈ H, Reachable a xs v) (hsucc : ∀ v ∈ H, ∃ w, Edge a xs H v w)
    (hnf : ∀ v ∈ H, ¬IsFree a xs H v) {v₀ : State × ℕ} (hv₀ : v₀ ∈ H) : xs ∈ language a := by
  classical
  have hex : ∀ v ∈ H, ∃ k, ∃ u, Reach a xs H v u ∧ u.2 = v.2 + k ∧ u.1 ∈ a.accept := by
    intro v hv
    have := hnf v hv
    simp only [IsFree, not_forall, not_not] at this
    obtain ⟨u, hvu, hu⟩ := this
    exact ⟨u.2 - v.2, u, hvu, by have := Reach.level_le hvu; omega, hu⟩
  -- the distance to an accepting vertex
  let dist : State × ℕ → ℕ := fun v => if hv : v ∈ H then Nat.find (hex v hv) else 0
  have hdist0 : ∀ v ∈ H, dist v = 0 → v.1 ∈ a.accept := by
    intro v hv h0
    have hd : dist v = Nat.find (hex v hv) := dite_eq_left hv
    obtain ⟨u, hvu, hul, hacc⟩ := Nat.find_spec (hex v hv)
    rw [← hd, h0, add_zero] at hul
    rwa [← Reach.eq_of_level_eq hvu hul]
  have hnext : ∀ v ∈ H, ∃ w, Edge a xs H v w ∧ (dist v = 0 ∨ dist w < dist v) := by
    intro v hv
    by_cases h0 : dist v = 0
    · obtain ⟨w, hw⟩ := hsucc v hv
      exact ⟨w, hw, Or.inl h0⟩
    · have hd : dist v = Nat.find (hex v hv) := dite_eq_left hv
      obtain ⟨u, hvu, hul, hacc⟩ := Nat.find_spec (hex v hv)
      rcases Relation.ReflTransGen.cases_head hvu with rfl | ⟨w, hvw, hwu⟩
      · omega
      · refine ⟨w, hvw, Or.inr ?_⟩
        have hdw : dist w = Nat.find (hex w hvw.2.1) := dite_eq_left hvw.2.1
        have hlev := hvw.2.2.1
        rw [hdw, hd]
        have hle : Nat.find (hex w hvw.2.1) ≤ Nat.find (hex v hv) - 1 :=
          Nat.find_min' _ ⟨u, hwu, by omega, hacc⟩
        omega
  have : Nonempty (State × ℕ) := ⟨v₀⟩
  choose! nxt hnxt using hnext
  -- the path `v₀, nxt v₀, nxt (nxt v₀), …`
  let seq : ℕ → State × ℕ := fun j => nxt^[j] v₀
  have hseq_succ : ∀ j, seq (j + 1) = nxt (seq j) := fun j =>
    Function.iterate_succ_apply' nxt j v₀
  have hseq_mem : ∀ j, seq j ∈ H := by
    intro j
    induction j with
    | zero => exact hv₀
    | succ j ih => rw [hseq_succ]; exact (hnxt _ ih).1.2.1
  have hseq_edge : ∀ j, Edge a xs H (seq j) (seq (j + 1)) := fun j => by
    rw [hseq_succ]; exact (hnxt _ (hseq_mem j)).1
  have hseq_level : ∀ j, (seq j).2 = v₀.2 + j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [(hseq_edge j).2.2.1, ih]; omega
  have hseq_acc : ∀ d j, dist (seq j) ≤ d → ∃ j' ≥ j, (seq j').1 ∈ a.accept := by
    intro d
    induction d with
    | zero => exact fun j hj => ⟨j, le_rfl, hdist0 _ (hseq_mem j) (by omega)⟩
    | succ d ih =>
      intro j hj
      rcases (hnxt _ (hseq_mem j)).2 with h0 | hlt
      · exact ⟨j, le_rfl, hdist0 _ (hseq_mem j) h0⟩
      · obtain ⟨j', hj', hacc⟩ := ih (j + 1) (by rw [hseq_succ]; omega)
        exact ⟨j', by omega, hacc⟩
  -- prepend a run prefix reaching `v₀`
  obtain ⟨p, hp0, hpt, hpv⟩ := hH v₀ hv₀
  let rs : ℕ → State := fun i => if i < v₀.2 then p i else (seq (i - v₀.2)).1
  refine ⟨⟨rs⟩, ⟨?_, fun i => ?_⟩, ?_⟩
  · change rs 0 ∈ a.start
    by_cases h : 0 < v₀.2
    · rw [show rs 0 = p 0 from ite_eq_left h]
      exact hp0
    · have h0 : v₀.2 = 0 := by omega
      rw [show rs 0 = (seq (0 - v₀.2)).1 from ite_eq_right h, Nat.zero_sub]
      change v₀.1 ∈ a.start
      rw [← hpv, h0]
      exact hp0
  · change a.Tr (rs i) (xs i) (rs (i + 1))
    by_cases h1 : i + 1 < v₀.2
    · rw [show rs i = p i from ite_eq_left (show i < v₀.2 by omega),
        show rs (i + 1) = p (i + 1) from ite_eq_left h1]
      exact hpt i (by omega)
    · by_cases h2 : i + 1 = v₀.2
      · have hri1 : rs (i + 1) = p (i + 1) := by
          rw [show rs (i + 1) = (seq (i + 1 - v₀.2)).1 from ite_eq_right h1,
            show i + 1 - v₀.2 = 0 by omega, h2, hpv]
          rfl
        rw [show rs i = p i from ite_eq_left (show i < v₀.2 by omega), hri1]
        exact hpt i (by omega)
      · rw [show rs i = (seq (i - v₀.2)).1 from ite_eq_right (show ¬i < v₀.2 by omega),
          show rs (i + 1) = (seq (i + 1 - v₀.2)).1 from ite_eq_right h1]
        have e := (hseq_edge (i - v₀.2)).2.2.2
        rw [hseq_level, show v₀.2 + (i - v₀.2) = i by omega,
          show i - v₀.2 + 1 = i + 1 - v₀.2 by omega] at e
        exact e
  · rw [Filter.frequently_atTop]
    intro i
    obtain ⟨j', hj', hacc⟩ := hseq_acc _ i le_rfl
    refine ⟨v₀.2 + j', by omega, ?_⟩
    change rs (v₀.2 + j') ∈ a.accept
    rw [show rs (v₀.2 + j') = (seq (v₀.2 + j' - v₀.2)).1 from
      ite_eq_right (show ¬v₀.2 + j' < v₀.2 by omega), Nat.add_sub_cancel_left]
    exact hacc

-- The states of level `l` of a set of vertices.
open Classical in
private noncomputable def level [Fintype State] (G : Set (State × ℕ)) (l : ℕ) : Finset State :=
  Finset.univ.filter fun q => (q, l) ∈ G

private theorem mem_level [Fintype State] {G : Set (State × ℕ)} {l : ℕ} {q : State} :
    q ∈ level G l ↔ (q, l) ∈ G := by
  simp [level]

private theorem stage_succ_of_even {r : ℕ} (hr : Even r) :
    stage a xs (r + 1) = pruneFin a xs (stage a xs r) := by
  rw [stage, ite_eq_left hr]

private theorem stage_succ_of_not_even {r : ℕ} (hr : ¬Even r) :
    stage a xs (r + 1) = pruneFree a xs (stage a xs r) := by
  rw [stage, ite_eq_right hr]

private theorem stage_succ_subset (r : ℕ) : stage a xs (r + 1) ⊆ stage a xs r := by
  by_cases hr : Even r
  · rw [stage_succ_of_even hr]
    exact fun v hv => hv.1
  · rw [stage_succ_of_not_even hr]
    exact fun v hv => hv.1

private theorem stage_antitone : Antitone (stage a xs) :=
  antitone_nat_of_succ_le stage_succ_subset

private theorem reachable_of_mem_stage {r : ℕ} {v : State × ℕ} (hv : v ∈ stage a xs r) :
    Reachable a xs v :=
  stage_antitone (Nat.zero_le r) hv

-- For a set `G` of vertices of the run DAG: if `a` rejects `xs` and some vertex of `G` is not
-- finite in `G`, then some vertex that is not finite in `G` is safe in the dag of those vertices.
private theorem exists_isFree [Finite State] (hrej : xs ∉ language a) {G : Set (State × ℕ)}
    (hG : ∀ v ∈ G, Reachable a xs v) {v : State × ℕ} (hv : v ∈ pruneFin a xs G) :
    ∃ u ∈ pruneFin a xs G, IsFree a xs (pruneFin a xs G) u := by
  by_contra hcon
  push Not at hcon
  exact hrej (mem_language_of_forall_not_isFree (fun u (hu : u ∈ pruneFin a xs G) => hG u hu.1)
    (fun u hu => exists_edge_pruneFin hu) hcon hv)

-- Kupferman and Vardi's Lemma 3.2: if `a` rejects `xs`, then beyond some level the levels of
-- `G_{2i}` have at most `n - i` vertices.
private theorem card_level_stage_le [Fintype State] (hrej : xs ∉ language a) (i : ℕ) :
    ∃ l₀, ∀ l ≥ l₀, (level (stage a xs (2 * i)) l).card ≤ Fintype.card State - i := by
  induction i with
  | zero => exact ⟨0, fun l _ => by simpa using Finset.card_le_univ _⟩
  | succ i ih =>
    obtain ⟨l₀, hl₀⟩ := ih
    have hK : stage a xs (2 * (i + 1)) = pruneFree a xs (pruneFin a xs (stage a xs (2 * i))) := by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring,
        stage_succ_of_not_even (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one i),
        stage_succ_of_even (even_two_mul i)]
    by_cases hne : ∃ v, v ∈ pruneFin a xs (stage a xs (2 * i))
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨u, hu, hfree⟩ := exists_isFree hrej (fun _ => reachable_of_mem_stage) hv
      refine ⟨max l₀ u.2, fun l hl => ?_⟩
      obtain ⟨w, huw, hw⟩ := exists_reach_pruneFin hu (l - u.2)
      have hwl : (w.1, l) = w := Prod.ext rfl (by simp only; omega)
      have hwH : w ∈ pruneFin a xs (stage a xs (2 * i)) := Reach.mem hu huw
      have hsub : level (stage a xs (2 * (i + 1))) l ⊆ level (stage a xs (2 * i)) l := by
        intro q hq
        rw [mem_level, hK] at hq
        rw [mem_level]
        exact hq.1.1
      have hnot : w.1 ∉ level (stage a xs (2 * (i + 1))) l := by
        rw [mem_level, hK, hwl]
        exact fun h => h.2 (hfree.of_reach huw)
      have hin : w.1 ∈ level (stage a xs (2 * i)) l := by
        rw [mem_level, hwl]
        exact hwH.1
      have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨w.1, hin, hnot⟩)
      have := hl₀ l (le_trans (le_max_left _ _) hl)
      omega
    · push Not at hne
      refine ⟨0, fun l _ => ?_⟩
      have : level (stage a xs (2 * (i + 1))) l = ∅ := by
        ext q
        simp only [mem_level, hK, Finset.notMem_empty, iff_false]
        exact fun h => hne _ h.1
      simp [this]

-- Kupferman and Vardi's Corollary 3.3: if `a` rejects `xs`, then `G_{2n+1}` is empty.
private theorem stage_eq_empty [Fintype State] (hrej : xs ∉ language a) :
    stage a xs (2 * Fintype.card State + 1) = ∅ := by
  obtain ⟨l₀, hl₀⟩ := card_level_stage_le hrej (Fintype.card State)
  have hlow : ∀ v ∈ stage a xs (2 * Fintype.card State), v.2 < l₀ := by
    intro v hv
    by_contra h
    push Not at h
    have hcard := hl₀ v.2 h
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at hcard
    have hv' : v.1 ∈ level (stage a xs (2 * Fintype.card State)) v.2 := by
      rw [mem_level]
      exact hv
    rw [hcard] at hv'
    simp at hv'
  rw [stage_succ_of_even (even_two_mul _)]
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hv, hfin⟩
  exact hfin ⟨l₀, fun u hu => hlow u (Reach.mem hv hu)⟩

-- The rank of a vertex: the least `r` with `v ∉ G_{r+1}` (`0` if there is none).
variable (a xs) in
open Classical in
private noncomputable def rank (v : State × ℕ) : ℕ :=
  if h : ∃ r, v ∉ stage a xs (r + 1) then Nat.find h else 0

private theorem exists_notMem_stage [Finite State] (hrej : xs ∉ language a)
    (v : State × ℕ) : ∃ r, v ∉ stage a xs (r + 1) := by
  have := Fintype.ofFinite State
  exact ⟨2 * Fintype.card State, by rw [stage_eq_empty hrej]; exact Set.notMem_empty v⟩

private theorem notMem_stage_rank [Finite State] (hrej : xs ∉ language a) (v : State × ℕ) :
    v ∉ stage a xs (rank a xs v + 1) := by
  classical
  have h := exists_notMem_stage hrej v
  rw [rank, dite_eq_left h]
  exact Nat.find_spec h

private theorem mem_stage_of_le_rank [Finite State] (hrej : xs ∉ language a)
    {v : State × ℕ} (hv : Reachable a xs v) {r : ℕ} (hr : r ≤ rank a xs v) :
    v ∈ stage a xs r := by
  classical
  have h := exists_notMem_stage hrej v
  cases r with
  | zero => exact hv
  | succ r =>
    have hr' : r < Nat.find h := by
      rw [rank, dite_eq_left h] at hr
      omega
    exact not_not.1 (Nat.find_min h hr')

private theorem rank_le [Fintype State] (hrej : xs ∉ language a) (v : State × ℕ) :
    rank a xs v ≤ 2 * Fintype.card State := by
  classical
  have h := exists_notMem_stage hrej v
  rw [rank, dite_eq_left h]
  exact Nat.find_min' h (by rw [stage_eq_empty hrej]; exact Set.notMem_empty v)

-- If `a` rejects `xs`, odd ranks go to safe vertices, which are not accepting.
private theorem notMem_accept_of_not_even_rank [Finite State] (hrej : xs ∉ language a)
    {v : State × ℕ} (hv : Reachable a xs v) (hodd : ¬Even (rank a xs v)) : v.1 ∉ a.accept := by
  have h1 := mem_stage_of_le_rank hrej hv le_rfl
  have h2 := notMem_stage_rank hrej v
  rw [stage_succ_of_not_even hodd] at h2
  have hfree : IsFree a xs (stage a xs (rank a xs v)) v := by
    by_contra hnf
    exact h2 ⟨h1, hnf⟩
  exact hfree v Relation.ReflTransGen.refl

-- If `a` rejects `xs`, a vertex of even rank `r` is finite in `G_r`.
private theorem isFin_of_even_rank [Finite State] (hrej : xs ∉ language a)
    {v : State × ℕ} (hv : Reachable a xs v) (heven : Even (rank a xs v)) :
    IsFin a xs (stage a xs (rank a xs v)) v := by
  have h1 := mem_stage_of_le_rank hrej hv le_rfl
  have h2 := notMem_stage_rank hrej v
  rw [stage_succ_of_even heven] at h2
  by_contra hnf
  exact h2 ⟨h1, hnf⟩

-- Kupferman and Vardi's Lemma 3.5: if `a` rejects `xs`, ranks never increase along edges.
private theorem rank_succ_le [Finite State] (hrej : xs ∉ language a) {v : State × ℕ}
    (hv : Reachable a xs v) {q' : State} (h : a.Tr v.1 (xs v.2) q') :
    rank a xs (q', v.2 + 1) ≤ rank a xs v := by
  by_contra hlt
  push Not at hlt
  have hw : Reachable a xs (q', v.2 + 1) := hv.succ h
  have hv1 := mem_stage_of_le_rank hrej hv le_rfl
  have hv2 := notMem_stage_rank hrej v
  have hw1 : (q', v.2 + 1) ∈ stage a xs (rank a xs v + 1) := mem_stage_of_le_rank hrej hw hlt
  have hedge : Edge a xs (stage a xs (rank a xs v)) v (q', v.2 + 1) :=
    ⟨hv1, stage_succ_subset _ hw1, rfl, h⟩
  by_cases heven : Even (rank a xs v)
  · rw [stage_succ_of_even heven] at hv2 hw1
    have hfin : IsFin a xs (stage a xs (rank a xs v)) v := by
      by_contra hnf
      exact hv2 ⟨hv1, hnf⟩
    exact hw1.2 (hfin.of_edge hedge)
  · rw [stage_succ_of_not_even heven] at hv2 hw1
    have hfree : IsFree a xs (stage a xs (rank a xs v)) v := by
      by_contra hnf
      exact hv2 ⟨hv1, hnf⟩
    exact hw1.2 (hfree.of_reach (Relation.ReflTransGen.single hedge))

-- The obligation sets of the accepting run of the complement built from the ranks.
variable (a xs) in
open Classical in
private noncomputable def owingSeq [Fintype State] : ℕ → Finset State
  | 0 => ∅
  | l + 1 => Finset.univ.filter fun q' =>
      Reachable a xs (q', l + 1) ∧ Even (rank a xs (q', l + 1)) ∧
        (owingSeq l = ∅ ∨ ∃ q ∈ owingSeq l, a.Tr q (xs l) q')

private theorem mem_owingSeq_succ [Fintype State] {l : ℕ} {q' : State} :
    q' ∈ owingSeq a xs (l + 1) ↔ Reachable a xs (q', l + 1) ∧ Even (rank a xs (q', l + 1)) ∧
      (owingSeq a xs l = ∅ ∨ ∃ q ∈ owingSeq a xs l, a.Tr q (xs l) q') := by
  simp [owingSeq]

-- If `a` rejects `xs`, the obligation sets become empty infinitely often: otherwise the largest
-- rank `μ` in them is eventually constant and even, and the vertices of rank `μ` form arbitrarily
-- long chains inside `G_μ` from finitely many vertices that are finite in `G_μ`.
private theorem frequently_owingSeq_eq_empty [Fintype State] (hrej : xs ∉ language a) :
    ∃ᶠ l in atTop, owingSeq a xs l = ∅ := by
  classical
  by_contra hcon
  rw [Filter.not_frequently, Filter.eventually_atTop] at hcon
  obtain ⟨l₀, hl₀⟩ := hcon
  have hpred : ∀ l ≥ l₀, ∀ q' ∈ owingSeq a xs (l + 1),
      ∃ q ∈ owingSeq a xs l, a.Tr q (xs l) q' := by
    intro l hl q' hq'
    rcases (mem_owingSeq_succ.1 hq').2.2 with h | h
    · exact absurd h (hl₀ l hl)
    · exact h
  have hmem : ∀ l, ∀ q ∈ owingSeq a xs l, Reachable a xs (q, l) ∧ Even (rank a xs (q, l)) := by
    intro l q hq
    cases l with
    | zero => simp [owingSeq] at hq
    | succ l => exact ⟨(mem_owingSeq_succ.1 hq).1, (mem_owingSeq_succ.1 hq).2.1⟩
  -- the largest rank in the obligation set
  let M : ℕ → ℕ := fun l => (owingSeq a xs l).sup fun q => rank a xs (q, l)
  have hle_M : ∀ l, ∀ q ∈ owingSeq a xs l, rank a xs (q, l) ≤ M l :=
    fun l q hq => Finset.le_sup (f := fun q => rank a xs (q, l)) hq
  have hM : ∀ l ≥ l₀, M (l + 1) ≤ M l := by
    intro l hl
    refine Finset.sup_le fun q' hq' => ?_
    obtain ⟨q, hq, htr⟩ := hpred l hl q' hq'
    exact le_trans (rank_succ_le hrej (hmem l q hq).1 htr) (hle_M l q hq)
  obtain ⟨i₀, hi₀⟩ := WellFoundedLT.antitone_chain_condition
    (antitone_nat_of_succ_le (f := fun i => M (l₀ + i)) fun i => hM (l₀ + i) (by omega))
  set l₂ := l₀ + i₀ with hl₂
  set μ := M l₂ with hμ
  have hMl : ∀ l ≥ l₂, M l = μ := by
    intro l hl
    have := hi₀ (l - l₀) (by omega)
    rw [show l₀ + (l - l₀) = l by omega] at this
    exact this.symm
  have hex : ∀ l ≥ l₂, ∃ q ∈ owingSeq a xs l, rank a xs (q, l) = μ := by
    intro l hl
    have hne : (owingSeq a xs l).Nonempty := Finset.nonempty_iff_ne_empty.2 (hl₀ l (by omega))
    obtain ⟨q, hq, hqM⟩ := Finset.exists_mem_eq_sup _ hne (fun q => rank a xs (q, l))
    exact ⟨q, hq, by rw [← hMl l hl]; exact hqM.symm⟩
  have hμeven : Even μ := by
    obtain ⟨q, hq, hqμ⟩ := hex l₂ le_rfl
    rw [← hqμ]
    exact (hmem _ q hq).2
  -- the vertices of rank `μ` in the obligation sets form chains inside `G_μ`
  have hchain : ∀ k, ∀ q ∈ owingSeq a xs (l₂ + k), rank a xs (q, l₂ + k) = μ →
      ∃ q₀ ∈ owingSeq a xs l₂, rank a xs (q₀, l₂) = μ ∧
        Reach a xs (stage a xs μ) (q₀, l₂) (q, l₂ + k) := by
    intro k
    induction k with
    | zero => exact fun q hq hqμ => ⟨q, hq, hqμ, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro q' hq' hq'μ
      obtain ⟨q, hq, htr⟩ := hpred (l₂ + k) (by omega) q' hq'
      have hle : rank a xs (q', l₂ + k + 1) ≤ rank a xs (q, l₂ + k) :=
        rank_succ_le hrej (hmem _ q hq).1 htr
      have hqle : rank a xs (q, l₂ + k) ≤ μ := by
        rw [← hMl (l₂ + k) (by omega)]
        exact hle_M _ q hq
      have hqμ : rank a xs (q, l₂ + k) = μ := by
        rw [← add_assoc] at hq'μ
        omega
      obtain ⟨q₀, hq₀, hq₀μ, hreach⟩ := ih q hq hqμ
      refine ⟨q₀, hq₀, hq₀μ, hreach.tail ⟨?_, ?_, rfl, htr⟩⟩
      · exact mem_stage_of_le_rank hrej (hmem _ q hq).1 hqμ.ge
      · exact mem_stage_of_le_rank hrej (hmem _ q' hq').1 hq'μ.ge
  -- vertices of even rank `μ` are finite in `G_μ`
  have hbound : ∀ q₀ : State, ∃ L, (q₀ ∈ owingSeq a xs l₂ ∧ rank a xs (q₀, l₂) = μ) →
      ∀ u, Reach a xs (stage a xs μ) (q₀, l₂) u → u.2 < L := by
    intro q₀
    by_cases h : q₀ ∈ owingSeq a xs l₂ ∧ rank a xs (q₀, l₂) = μ
    · have hfin := isFin_of_even_rank hrej (hmem _ q₀ h.1).1 (h.2 ▸ hμeven)
      rw [h.2] at hfin
      obtain ⟨L, hL⟩ := hfin
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose L hL using hbound
  obtain ⟨q, hq, hqμ⟩ := hex (l₂ + Finset.univ.sup L) (by omega)
  obtain ⟨q₀, hq₀, hq₀μ, hreach⟩ := hchain _ q hq hqμ
  have h1 := hL q₀ ⟨hq₀, hq₀μ⟩ _ hreach
  have h2 := Finset.le_sup (f := L) (Finset.mem_univ q₀)
  simp only at h1
  omega

-- For finitely many states `n` and `2 * n ≤ N`: if `a` rejects `xs`, the complement accepts it.
private theorem mem_language_rankComplement [Fintype State] {N : ℕ}
    (hN : 2 * Fintype.card State ≤ N) (hrej : xs ∉ language a) :
    xs ∈ language (a.rankComplement N) := by
  classical
  let ys : ℕ → RankState State N := fun l =>
    { support := Finset.univ.filter fun q => Reachable a xs (q, l)
      owing := owingSeq a xs l
      rank := fun q => ⟨rank a xs (q, l), by have := rank_le hrej (q, l); omega⟩ }
  refine ⟨⟨ys⟩, ⟨?_, fun l => ?_⟩, ?_⟩
  · refine mem_rankComplement_start.2 ⟨fun q hq => ?_, rfl⟩
    change q ∈ Finset.univ.filter fun q => Reachable a xs (q, 0)
    simpa using reachable_zero hq
  · refine rankComplement_tr.2 ⟨fun q hq q' htr => ?_, fun q hq hacc => ?_, fun q' => ?_⟩
    · have hq : Reachable a xs (q, l) := by simpa [ys] using hq
      refine ⟨?_, ?_⟩
      · change q' ∈ Finset.univ.filter fun q => Reachable a xs (q, l + 1)
        simpa using hq.succ htr
      · change rank a xs (q', l + 1) ≤ rank a xs (q, l)
        exact rank_succ_le hrej hq htr
    · have hq : Reachable a xs (q, l + 1) := by simpa [ys] using hq
      by_contra hodd
      exact notMem_accept_of_not_even_rank hrej hq hodd hacc
    · change q' ∈ owingSeq a xs (l + 1) ↔
        q' ∈ (Finset.univ.filter fun q => Reachable a xs (q, l + 1)) ∧
          Even (rank a xs (q', l + 1)) ∧
            (owingSeq a xs l = ∅ ∨ ∃ q ∈ owingSeq a xs l, a.Tr q (xs l) q')
      simpa using mem_owingSeq_succ
  · exact (frequently_owingSeq_eq_empty hrej).mono fun l hl => mem_rankComplement_accept.2 hl

end RankComplement

/-- **The rank-based complement accepts exactly the rejected words.** Let `a` be a
nondeterministic Büchi automaton whose states form a finite type with `n` elements, and let
`2 * n ≤ N`. Then `rankComplement a N` accepts exactly the infinite words that `a` does not
accept: `language (rankComplement a N) = (language a)ᶜ`.

Source: O. Kupferman and M. Y. Vardi, "Weak alternating automata are not that weak", *ACM
Transactions on Computational Logic* 2 (2001), 408-429, Section 5.2: Lemma 5.2 (a word is
rejected exactly when the run DAG has an odd ranking with ranks in `{0, …, 2n}`) and the
complementing automaton built on it, with the rank bound of Lemma 3.2 and Corollary 3.3. -/
theorem language_rankComplement [Fintype State] (a : Buchi State Symbol) {N : ℕ}
    (hN : 2 * Fintype.card State ≤ N) : language (a.rankComplement N) = (language a)ᶜ :=
  ωLanguage.mem_ext fun _ =>
    ⟨notMem_language_of_mem_rankComplement a N, RankComplement.mem_language_rankComplement hN⟩

-- `4 ^ n * (2 * n + 1) ^ n ≤ 2 ^ (4 * n * (Nat.log2 (n + 1) + 1))`.
private theorem card_bound (n : ℕ) :
    2 ^ n * 2 ^ n * (2 * n + 1) ^ n ≤ 2 ^ (4 * n * (Nat.log2 (n + 1) + 1)) := by
  have hlog : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
  have h2n : 2 * n + 1 ≤ 2 ^ (Nat.log2 (n + 1) + 2) := by
    rw [pow_succ]
    omega
  calc 2 ^ n * 2 ^ n * (2 * n + 1) ^ n
      ≤ 2 ^ n * 2 ^ n * (2 ^ (Nat.log2 (n + 1) + 2)) ^ n := by gcongr
    _ = 2 ^ ((Nat.log2 (n + 1) + 4) * n) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ 2 ^ (4 * n * (Nat.log2 (n + 1) + 1)) := by
      apply Nat.pow_le_pow_right (by norm_num)
      nlinarith

/-- **State bound for complementing Büchi automata.** There is a constant `c ∈ ℕ` such that for
all `n k : ℕ` and every nondeterministic Büchi automaton `a` with states `Fin n` over the alphabet
`Fin k`, there are a number `m ≤ 2 ^ (c * n * (Nat.log2 (n + 1) + 1))` and a nondeterministic
Büchi automaton `b` with states `Fin m` over `Fin k` whose ω-language is the complement of that of
`a`. Here `Fin n` is `{0, …, n - 1}` and `Nat.log2 (n + 1)` is `⌊log₂ (n + 1)⌋`, so Büchi automata
can be complemented with `2^O(n log n)` states, with one constant for all alphabet sizes and
state counts. The proof takes `c = 4` and for `b` the automaton `rankComplement a (2 * n)`, which
has `4 ^ n * (2 * n + 1) ^ n` states, with its states numbered.

Source: O. Kupferman and M. Y. Vardi, "Weak alternating automata are not that weak", *ACM
Transactions on Computational Logic* 2 (2001), 408-429, Section 5 (rank-based complementation
with `2^O(n log n)` states; the direct construction is in Section 5.2); S. Schewe, "Büchi
complementation made tight", *STACS 2009*, LIPIcs 3 (2009), 661-672 (a tight bound). -/
theorem buchi_complement_bounded :
    ∃ c : ℕ, ∀ (n k : ℕ) (a : Buchi (Fin n) (Fin k)),
      ∃ m : ℕ, m ≤ 2 ^ (c * n * (Nat.log2 (n + 1) + 1)) ∧
        ∃ b : Buchi (Fin m) (Fin k), language b = (language a)ᶜ := by
  refine ⟨4, fun n k a => ⟨Fintype.card (RankState (Fin n) (2 * n)), ?_,
    (a.rankComplement (2 * n)).reindex (Fintype.equivFin _), ?_⟩⟩
  · rw [card_rankState, Fintype.card_fin]
    exact card_bound n
  · rw [reindex_language_eq]
    exact language_rankComplement a (by rw [Fintype.card_fin])

end Cslib.Automata.NA.Buchi
