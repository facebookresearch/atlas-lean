/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.Pebbling
public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Order.WellFounded

/-!
# The black-white pebble game

Let $G$ be a directed graph on a set $V$; a vertex $u$ is an immediate predecessor of $v$ if $G$
has an edge from $u$ to $v$. A configuration is a pair $(B, W)$ of disjoint finite sets of
vertices, those carrying a black pebble and those carrying a white pebble. A move places a black
pebble on an empty vertex whose immediate predecessors all carry pebbles, removes a black
pebble, places a white pebble on an empty vertex, or removes a white pebble from a vertex whose
immediate predecessors all carry pebbles. A complete black-white pebbling with target $z$ is a
sequence of configurations from $(\emptyset, \emptyset)$ to $(\{z\}, \emptyset)$, one move per
step; its time is the number of moves and its space the largest number of pebbles in one of its
configurations. The black-white pebbling price $\mathit{BW}\text{-}\mathit{Peb}(G)$ is the least
space of a complete black-white pebbling, and the black pebbling price $\mathit{Peb}(G)$ the
least space of a complete black pebbling, one with no white pebble. On a finite directed acyclic
graph, placing black pebbles in topological order and then removing all but the one on $z$ is a
complete black pebbling, so both prices are minima of nonempty sets.

## Main definitions

* `PebbleConfiguration V`: a configuration $(B, W)$.
* `PebbleMove G P Q`: `Q` follows from `P` by one move.
* `BlackWhitePebbling G z`: a complete black-white pebbling of `G` with target `z`, with its
  time; `BlackWhitePebbling.space` is its space and `BlackWhitePebbling.IsBlack` says that it
  uses black pebbles only.
* `bwPebblingPrice G z` and `blackPebblingPrice G z`: the two prices.

## Main results

* `isLeast_bwPebblingPrice_and_blackPebblingPrice`: on a finite directed acyclic graph
  (`Digraph.IsAcyclic`), the black-white pebbling price is the least space of a complete
  black-white pebbling, and the black pebbling price the least space of a complete black
  pebbling.

## Implementation notes

Nordström states the game for a directed acyclic graph $G$ with a unique sink $z$ (Definition
2.10). Here the graph is any Mathlib `Digraph` on a type `V`, the target any vertex `z`, and the
prices are defined for every such pair: the price of a pair with no complete pebbling is `0`,
the infimum of the empty set. Acyclicity enters only the main result, as the repository's
`Digraph.IsAcyclic` (no vertex reaches itself by a directed walk of positive length), together
with the finiteness of `V`; on a finite vertex type it is well-foundedness of `G.Adj`
(`Digraph.isAcyclic_iff_wellFounded`), which the proof uses. The structure `Dag n` of
pebbling contradictions (`CSLibExt.Logics.Propositional.CNF.Pebbling`) is not used for the
game, as it also bounds the number of immediate predecessors of each vertex by two, which the
game does not need; `Dag.toDigraph` turns a `Dag n` into an acyclic digraph
(`Dag.isAcyclic_toDigraph`), so the prices of the graphs of pebbling contradictions are covered.

A complete black-white pebbling stores its time `τ` and the configurations `P_0, …, P_τ`, indexed
by `Fin (τ + 1)`; its space is the supremum over these indices. A black pebbling is a complete
black-white pebbling with no white pebble in any of its configurations.

## References

* J. Nordström, *Pebble games, proof complexity, and time-space trade-offs*, Logical Methods in
  Computer Science 9(3:15) (2013), pp. 1–63, read in its published version as arXiv:1307.3913v3:
  Section 2.3, Definition 2.10, pp. 14–15.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.Pebbling

variable {V : Type*}

/-- **Configuration of the black-white pebble game.** For a set $V$ of vertices, a configuration
is a pair $(B, W)$ of disjoint finite subsets of $V$: $B$ is the set of vertices carrying a black
pebble and $W$ the set of vertices carrying a white pebble.

Source: introduced here, for the configurations of the black-white pebble game of J. Nordström,
*Pebble games, proof complexity, and time-space trade-offs*, Logical Methods in Computer Science
9(3:15) (2013), read as arXiv:1307.3913v3 (Section 2.3, Definition 2.10, p. 14), which are stated
there for the vertices of a directed acyclic graph with a unique sink (p. 14). -/
structure PebbleConfiguration (V : Type*) where
  /-- The vertices carrying a black pebble. -/
  black : Finset V
  /-- The vertices carrying a white pebble. -/
  white : Finset V
  /-- No vertex carries two pebbles. -/
  disjoint : Disjoint black white

variable [DecidableEq V]

/-- **Moves of the black-white pebble game.** Let $G$ be a directed graph on a set $V$, and call
$u$ an immediate predecessor of $v$ if $G$ has an edge from $u$ to $v$. A configuration $Q$
follows from a configuration $P = (B, W)$ by one move if, for some vertex $v$, one of the
following holds:

1. $v \notin B \cup W$, every immediate predecessor of $v$ is in $B \cup W$, and
   $Q = (B \cup \{v\}, W)$: a black pebble is placed on $v$;
2. $v \in B$ and $Q = (B \setminus \{v\}, W)$: the black pebble on $v$ is removed;
3. $v \notin B \cup W$ and $Q = (B, W \cup \{v\})$: a white pebble is placed on $v$;
4. $v \in W$, every immediate predecessor of $v$ is in $B \cup W$, and
   $Q = (B, W \setminus \{v\})$: the white pebble on $v$ is removed.

Source: introduced here, for the moves of the black-white pebble game of J. Nordström, *Pebble
games, proof complexity, and time-space trade-offs*, Logical Methods in Computer Science 9(3:15)
(2013), read as arXiv:1307.3913v3 (Section 2.3, Definition 2.10, rules (1)–(4), p. 15), which are
stated there for a directed acyclic graph with a unique sink (p. 14). -/
def PebbleMove (G : Digraph V) (P Q : PebbleConfiguration V) : Prop :=
  ∃ v : V,
    (v ∉ P.black ∪ P.white ∧ (∀ u, G.Adj u v → u ∈ P.black ∪ P.white) ∧
        Q.black = insert v P.black ∧ Q.white = P.white) ∨
      (v ∈ P.black ∧ Q.black = P.black.erase v ∧ Q.white = P.white) ∨
      (v ∉ P.black ∪ P.white ∧ Q.black = P.black ∧ Q.white = insert v P.white) ∨
      (v ∈ P.white ∧ (∀ u, G.Adj u v → u ∈ P.black ∪ P.white) ∧ Q.black = P.black ∧
        Q.white = P.white.erase v)

/-- **Complete black-white pebbling.** Let $G$ be a directed graph on a set $V$ and $z \in V$. A
complete black-white pebbling of $G$ with target $z$ is a sequence $P_0, \dots, P_\tau$ of
configurations $P_t = (B_t, W_t)$ with $P_0 = (\emptyset, \emptyset)$ and
$P_\tau = (\{z\}, \emptyset)$ such that $P_t$ follows from $P_{t-1}$ by one move for every $t$
with $1 \le t \le \tau$. Its time is $\tau$.

Source: introduced here, for the complete black-white pebblings of J. Nordström, *Pebble games,
proof complexity, and time-space trade-offs*, Logical Methods in Computer Science 9(3:15) (2013),
read as arXiv:1307.3913v3 (Section 2.3, Definition 2.10, p. 15), which are stated there for a
directed acyclic graph with a unique sink $z$ (p. 14). -/
structure BlackWhitePebbling (G : Digraph V) (z : V) where
  /-- The time `τ`, the number of moves. -/
  time : ℕ
  /-- The configurations `P_0, …, P_τ`. -/
  config : Fin (time + 1) → PebbleConfiguration V
  /-- `P_0` has no black pebble. -/
  config_zero_black : (config 0).black = ∅
  /-- `P_0` has no white pebble. -/
  config_zero_white : (config 0).white = ∅
  /-- `P_τ` has one black pebble, on `z`. -/
  config_last_black : (config (Fin.last time)).black = {z}
  /-- `P_τ` has no white pebble. -/
  config_last_white : (config (Fin.last time)).white = ∅
  /-- `P_{t+1}` follows from `P_t` by one move. -/
  move : ∀ t : Fin time, PebbleMove G (config t.castSucc) (config t.succ)

namespace BlackWhitePebbling

variable {G : Digraph V} {z : V}

/-- **Space of a complete black-white pebbling.** The space of a complete black-white pebbling
$P_0, \dots, P_\tau$, $P_t = (B_t, W_t)$, is $\max_{0 \le t \le \tau} |B_t \cup W_t|$, the
largest number of pebbles in one of its configurations.

Source: introduced here, for the space of a complete black-white pebbling of J. Nordström,
*Pebble games, proof complexity, and time-space trade-offs*, Logical Methods in Computer Science
9(3:15) (2013), read as arXiv:1307.3913v3 (Section 2.3, Definition 2.10, p. 15), which is stated
there for a directed acyclic graph with a unique sink (p. 14). -/
def space (P : BlackWhitePebbling G z) : ℕ :=
  Finset.univ.sup fun t : Fin (P.time + 1) => ((P.config t).black ∪ (P.config t).white).card

/-- **Black pebbling.** A complete black-white pebbling $P_0, \dots, P_\tau$,
$P_t = (B_t, W_t)$, is a (complete) black pebbling if $W_t = \emptyset$ for every $t$ with
$0 \le t \le \tau$: it uses black pebbles only.

Source: introduced here, for the black pebblings of J. Nordström, *Pebble games, proof
complexity, and time-space trade-offs*, Logical Methods in Computer Science 9(3:15) (2013), read
as arXiv:1307.3913v3 (Section 2.3, Definition 2.10, p. 15), which are stated there for a directed
acyclic graph with a unique sink (p. 14). -/
def IsBlack (P : BlackWhitePebbling G z) : Prop :=
  ∀ t, (P.config t).white = ∅

-- The number of pebbles in each configuration is at most the space.
theorem card_le_space (P : BlackWhitePebbling G z) (t : Fin (P.time + 1)) :
    ((P.config t).black ∪ (P.config t).white).card ≤ P.space :=
  Finset.le_sup (f := fun t : Fin (P.time + 1) => ((P.config t).black ∪ (P.config t).white).card)
    (Finset.mem_univ t)

end BlackWhitePebbling

/-- **Black-white pebbling price.** For a directed graph $G$ on a set $V$ and $z \in V$, the
black-white pebbling price $\mathit{BW}\text{-}\mathit{Peb}(G)$ is the minimum space of a
complete black-white pebbling of $G$ with target $z$, read as $0$ if there is none.

Source: introduced here, for the black-white pebbling price $\mathit{BW}\text{-}\mathit{Peb}(G)$
of J. Nordström, *Pebble games, proof complexity, and time-space trade-offs*, Logical Methods in
Computer Science 9(3:15) (2013), read as arXiv:1307.3913v3 (Section 2.3, Definition 2.10, p. 15),
which is stated there for a directed acyclic graph $G$ with a unique sink (p. 14). -/
noncomputable def bwPebblingPrice (G : Digraph V) (z : V) : ℕ :=
  sInf (Set.range fun P : BlackWhitePebbling G z => P.space)

/-- **Black pebbling price.** For a directed graph $G$ on a set $V$ and $z \in V$, the black
pebbling price $\mathit{Peb}(G)$ is the minimum space of a complete black pebbling of $G$ with
target $z$, a complete black-white pebbling with no white pebble, read as $0$ if there is none.

Source: introduced here, for the black pebbling price $\mathit{Peb}(G)$ of J. Nordström, *Pebble
games, proof complexity, and time-space trade-offs*, Logical Methods in Computer Science 9(3:15)
(2013), read as arXiv:1307.3913v3 (Section 2.3, Definition 2.10, p. 15), which is stated there
for a directed acyclic graph $G$ with a unique sink (p. 14). -/
noncomputable def blackPebblingPrice (G : Digraph V) (z : V) : ℕ :=
  sInf ((fun P : BlackWhitePebbling G z => P.space) '' {P | P.IsBlack})

/-! ### Existence of a complete black pebbling -/

section Existence

variable {G : Digraph V}

-- The configuration with black pebbles on `S` and no white pebble.
private def blackConfig (S : Finset V) : PebbleConfiguration V :=
  ⟨S, ∅, Finset.disjoint_empty_right S⟩

-- A move to a configuration with no white pebble.
private def BlackStep (G : Digraph V) (P Q : PebbleConfiguration V) : Prop :=
  PebbleMove G P Q ∧ Q.white = ∅

-- Placing black pebbles on minimal vertices, from a set closed under immediate predecessors,
-- reaches the configuration with a black pebble on every vertex.
private theorem reach_univ [Fintype V] (hG : WellFounded G.Adj) (k : ℕ) :
    ∀ T : Finset V, (Finset.univ \ T).card = k → (∀ v ∈ T, ∀ u, G.Adj u v → u ∈ T) →
      Relation.ReflTransGen (BlackStep G) (blackConfig T) (blackConfig Finset.univ) := by
  induction k with
  | zero =>
    intro T hk _
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
    rw [Finset.univ_subset_iff.mp hk]
  | succ k ih =>
    intro T hk hT
    have hne : ((Finset.univ \ T : Finset V) : Set V).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, hk]
      exact Nat.succ_pos k
    obtain ⟨v, hv, hmin⟩ := hG.has_min _ hne
    have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
    have hpred : ∀ u, G.Adj u v → u ∈ T := fun u hu => by
      by_contra h
      exact hmin u (by simp [h]) hu
    have hstep : BlackStep G (blackConfig T) (blackConfig (insert v T)) :=
      ⟨⟨v, Or.inl ⟨by simpa [blackConfig] using hvT, fun u hu => by
        simpa [blackConfig] using hpred u hu, rfl, rfl⟩⟩, rfl⟩
    refine Relation.ReflTransGen.head hstep (ih _ ?_ ?_)
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hv, hk]
      rfl
    · intro w hw u hu
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_insert_of_mem (hpred u hu)
      · exact Finset.mem_insert_of_mem (hT w hw u hu)

-- Removing black pebbles one at a time reaches the configuration with one black pebble, on `z`.
private theorem reach_target (z : V) (k : ℕ) :
    ∀ S : Finset V, S.card = k + 1 → z ∈ S →
      Relation.ReflTransGen (BlackStep G) (blackConfig S) (blackConfig {z}) := by
  induction k with
  | zero =>
    intro S hS hz
    rw [(Finset.card_eq_one.mp hS).choose_spec] at hz ⊢
    rw [Finset.mem_singleton.mp hz]
  | succ k ih =>
    intro S hS hz
    obtain ⟨x, hx, hxz⟩ : ∃ x ∈ S, x ≠ z := by
      by_contra! h
      have : S ⊆ {z} := fun x hx => Finset.mem_singleton.mpr (h x hx)
      have := Finset.card_le_card this
      simp at this
      omega
    have hstep : BlackStep G (blackConfig S) (blackConfig (S.erase x)) :=
      ⟨⟨x, Or.inr (Or.inl ⟨hx, rfl, rfl⟩)⟩, rfl⟩
    refine Relation.ReflTransGen.head hstep (ih _ ?_ (Finset.mem_erase.mpr ⟨hxz.symm, hz⟩))
    rw [Finset.card_erase_of_mem hx, hS]
    rfl

-- A path of a relation as a sequence indexed by `0, …, τ`.
private theorem exists_seq {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ (τ : ℕ) (c : ℕ → α), c 0 = a ∧ c τ = b ∧ ∀ t < τ, r (c t) (c (t + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨τ, f, hf0, hfτ, hf⟩ := ih
    refine ⟨τ + 1, fun t => if t ≤ τ then f t else c, by simp [hf0], by simp, fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · simpa [ht.le, Nat.succ_le_of_lt ht] using hf t ht
    · simpa [hfτ] using hbc

-- On a finite graph with a well-founded edge relation, a complete black pebbling exists.
private theorem exists_isBlack [Finite V] (hG : WellFounded G.Adj) (z : V) :
    ∃ P : BlackWhitePebbling G z, P.IsBlack := by
  have := Fintype.ofFinite V
  have h1 := reach_univ hG _ ∅ rfl (by simp)
  obtain ⟨k, hk⟩ : ∃ k, (Finset.univ : Finset V).card = k + 1 :=
    Nat.exists_eq_add_one.mpr (Finset.card_pos.mpr ⟨z, Finset.mem_univ z⟩)
  have h2 := reach_target (G := G) z k Finset.univ hk (Finset.mem_univ z)
  obtain ⟨τ, c, hc0, hcτ, hc⟩ := exists_seq (h1.trans h2)
  have hwhite : ∀ t ≤ τ, (c t).white = ∅ := by
    intro t ht
    cases t with
    | zero => rw [hc0]; rfl
    | succ t => exact (hc t ht).2
  refine ⟨⟨τ, fun t => c t, by simp [hc0, blackConfig], by simp [hc0, blackConfig],
    by simp [hcτ, blackConfig], by simp [hcτ, blackConfig], fun t => (hc t t.isLt).1⟩,
    fun t => hwhite t (Nat.lt_succ_iff.mp t.isLt)⟩

/-- **The pebbling prices are minima.** Let $G$ be a directed acyclic graph on a finite set $V$
(no vertex reaches itself by a directed walk of positive length), and let $z \in V$. Then $G$ has
a complete black pebbling with target $z$, and $\mathit{BW}\text{-}\mathit{Peb}(G)$ is the least
space of a complete black-white pebbling of $G$ with target $z$, and $\mathit{Peb}(G)$ the least
space of a complete black pebbling of $G$ with target $z$: each is the space of such a pebbling,
and at most the space of every such pebbling.

Source: derived here. J. Nordström, *Pebble games, proof complexity, and time-space trade-offs*,
Logical Methods in Computer Science 9(3:15) (2013), read as arXiv:1307.3913v3: Section 2.3,
Definition 2.10, p. 15, defines both prices as these minima, for a directed acyclic graph $G$
with a unique sink $z$. -/
theorem isLeast_bwPebblingPrice_and_blackPebblingPrice [Finite V] (hG : G.IsAcyclic) (z : V) :
    IsLeast (Set.range fun P : BlackWhitePebbling G z => P.space) (bwPebblingPrice G z) ∧
      IsLeast ((fun P : BlackWhitePebbling G z => P.space) '' {P | P.IsBlack})
        (blackPebblingPrice G z) := by
  obtain ⟨P, hP⟩ := exists_isBlack (Digraph.isAcyclic_iff_wellFounded.mp hG) z
  refine ⟨⟨?_, fun _ hs => Nat.sInf_le hs⟩, ⟨?_, fun _ hs => Nat.sInf_le hs⟩⟩
  · exact Nat.sInf_mem (s := Set.range fun P : BlackWhitePebbling G z => P.space) ⟨_, P, rfl⟩
  · exact Nat.sInf_mem (s := (fun P : BlackWhitePebbling G z => P.space) '' {P | P.IsBlack})
      ⟨_, P, hP, rfl⟩

end Existence

/-! ### The directed graph of a pebbling contradiction -/

-- The directed graph of a `Dag n`: an edge from `u` to `v` for each immediate predecessor `u`
-- of `v`.
def Dag.toDigraph {n : ℕ} (G : Dag n) : Digraph (Fin n) where
  Adj u v := u ∈ G.pred v

-- Its edge relation is well-founded, as the rank increases along edges.
theorem Dag.wellFounded_toDigraph_adj {n : ℕ} (G : Dag n) : WellFounded G.toDigraph.Adj :=
  Subrelation.wf (fun h => G.rank_lt h) (InvImage.wf G.rank wellFounded_lt)

-- So it is acyclic.
theorem Dag.isAcyclic_toDigraph {n : ℕ} (G : Dag n) : G.toDigraph.IsAcyclic :=
  Digraph.isAcyclic_iff_wellFounded.mpr G.wellFounded_toDigraph_adj

end Cslib.Logic.LegacyPL.Pebbling
