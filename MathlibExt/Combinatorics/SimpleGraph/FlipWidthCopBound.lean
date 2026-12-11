/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.ENat.Basic
public import MathlibExt.Combinatorics.Graph.GraphMinor
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

/-!
# Simulating helicopter cops by partition flips

A partition can be specified by labels: only nonempty label fibers count as parts. To isolate a
set, give each member a singleton part and group other vertices by their neighborhoods in the set.
Each winning cop strategy then gives a winning flip strategy. The game predicates are inductive:
a strategy may depend on every move so far, but cannot count an infinite evasion as a win.
-/

namespace SimpleGraph

variable {V : Type*}

/-- **Partition flip.** Given a labelling of the vertices, choose a symmetric set of pairs of
labels, including pairs of equal labels. A flip toggles adjacency for distinct vertices exactly
when their label pair is chosen. The nonempty fibers of the labelling form the partition.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§2 and §2.1, p. 3](https://arxiv.org/pdf/2306.15206v3#page=3),
for flips of a finite simple graph relative to a partition. The labelling formulation on an
arbitrary vertex type is not stated there. -/
@[expose] public def IsPartitionFlip (G H : SimpleGraph V) {P : Type*} (part : V → P) : Prop :=
  ∃ t : P → P → Prop, Std.Symm t ∧ ∀ x y,
    H.Adj x y ↔ x ≠ y ∧ ¬(G.Adj x y ↔ t (part x) (part y))

/-- **Flip using at most a given number of parts.** A $k$-flip of $G$ toggles adjacency between
chosen unordered pairs of parts of a partition into at most $k$ parts. Within a chosen diagonal
pair, only adjacency between distinct vertices is toggled.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§2 and §2.1, p. 3](https://arxiv.org/pdf/2306.15206v3#page=3),
for finite simple graphs and positive $k$. The formulation permits unused labels and also covers
$k=0$ and arbitrary vertex types; these conventions are not stated there. -/
@[expose] public def IsKFlip (G H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ part : V → Fin k, G.IsPartitionFlip H part

private lemma of_partition {G H : SimpleGraph V} {P : Type*} [Fintype P] (part : V → P)
    (h : G.IsPartitionFlip H part) {k : ℕ} (hk : Fintype.card P ≤ k) : G.IsKFlip H k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card P ≤ Fintype.card (Fin k) by simpa using hk)
  obtain ⟨t, hsym, hf⟩ := h
  let t' (i j : Fin k) := ∃ a b, e a = i ∧ e b = j ∧ t a b
  refine ⟨e ∘ part, t', ⟨fun i j ⟨a, b, ha, hb, ht⟩ => ⟨b, a, hb, ha, hsym.symm _ _ ht⟩⟩, ?_⟩
  have h' (a b) : t' (e a) (e b) ↔ t a b := by simp [t', e.injective.eq_iff]
  intro x y; simpa only [Function.comp_apply, h'] using hf x y

-- Delete the vertices and then view the result as a spanning graph, retaining them as isolates.
private abbrev isolated (G : SimpleGraph V) (S : Finset V) :=
  ((⊤ : G.Subgraph).induce (↑S : Set V)ᶜ).spanningCoe

private lemma isolated_adj (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (isolated G S).Adj u v ↔ u ∉ S ∧ v ∉ S ∧ G.Adj u v := Iff.rfl

private lemma isolate_finset (G : SimpleGraph V) (S : Finset V) {k : ℕ} (hk : S.card ≤ k) :
    G.IsKFlip (isolated G S) (k + 2 ^ k) := by
  classical
  let part (v : V) : S ⊕ (S → Bool) := if h : v ∈ S then Sum.inl ⟨v, h⟩
    else Sum.inr fun a => decide (G.Adj a.val v)
  let toggle : S ⊕ (S → Bool) → S ⊕ (S → Bool) → Prop
    | .inl a, .inl b => G.Adj a.val b.val
    | .inl a, .inr f | .inr f, .inl a => f a = true
    | .inr _, .inr _ => False
  apply of_partition part _ (by
    simpa [Fintype.card_sum, Fintype.card_fun] using
      Nat.add_le_add hk (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
  refine ⟨toggle, ⟨fun a b => ?_⟩, ?_⟩
  · cases a <;> cases b <;> simp [toggle, G.adj_comm]
  · intro x y; rw [isolated_adj]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [hx, hy, part, toggle]
    · simp [hx, hy, part, toggle]
    · simp [hx, hy, part, toggle, G.adj_comm y x]
    · simpa [hx, hy, part, toggle] using (fun h : G.Adj x y => h.ne)

/-- **Isolating vertices by a flip.** For a finite simple graph $G$ and a set $S$ of at most $k$
vertices, removing precisely the edges incident to $S$, on the original vertex set, produces a
$(k+2^k)$-flip of $G$.

Source: H. Buffière, R. Campbell, K. Hendrey and S. Oum, *Blind cop-width and balanced minors of
graphs*,
[§5.1, proof of Lemma 5.3, p. 15](https://arxiv.org/pdf/2511.22278v1#page=15),
for isolating the occupied vertices using singleton parts and at most $2^k$ other parts, without
adding edges. The lemma concerns a blind game; only its single-position construction is used
here. -/
public theorem isKFlip_isolate [Finite V] (G : SimpleGraph V) (S : Set V) {k : ℕ}
    (hk : S.ncard ≤ k) : G.IsKFlip ((⊤ : G.Subgraph).induce Sᶜ).spanningCoe (k + 2 ^ k) := by
  classical
  let := Fintype.ofFinite V
  have hk' : S.toFinset.card ≤ k := by rwa [← Set.ncard_coe_finset, Set.coe_toFinset]
  simpa only [isolated, Set.coe_toFinset] using isolate_finset G S.toFinset hk'

/-- **Winning helicopter-cop position.** The state specifies the grounded cops and the robber's
vertex. A winning move announces at most $k$ destinations; every robber path of length at most
$r$ avoiding the cops stationary in both sets must end in capture or another winning position.
Staying put is allowed; infinite radius allows paths of any finite length.

Source: H. Buffière, R. Campbell, K. Hendrey and S. Oum, *Blind cop-width and balanced minors of
graphs*,
[§2.3, Definition 2.2 and the visible game, pp. 5–6](https://arxiv.org/pdf/2511.22278v1#page=5),
for the path avoiding consecutive cop sets’ intersection and the information available to both
players. The general position predicate, unrestricted vertex type and radius-zero convention are
not stated there. -/
public inductive CopWinning (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) : Finset V → V → Prop where
  | move {old : Finset V} {v : V} (dest : Finset V) (budget : dest.card ≤ k)
      (answer : ∀ w, (∃ p : G.Walk v w, p.IsPath ∧ (p.length : ℕ∞) ≤ r ∧
        ∀ u ∈ p.support, u ∉ old ∨ u ∉ dest) → w ∉ dest → CopWinning G r k dest w) :
      CopWinning G r k old v

/-- **Winning flipper position.** From the current graph and runner position, announce a
$k$-flip of the original graph. After seeing it, the runner may move up to distance $r$ in the
current graph, including staying put. Every reply must end at an isolated vertex in the new
graph or leave another winning position. Infinite radius permits paths of any finite length.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§2.1, p. 3](https://arxiv.org/pdf/2306.15206v3#page=3),
for the order of play, movement in the preceding graph and capture by isolation on finite graphs
at positive or infinite radius. The general position predicate, unrestricted vertex type and
radius-zero convention are not stated there. -/
public inductive FlipWinning (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) : SimpleGraph V → V → Prop where
  | move {old : SimpleGraph V} {v : V} (next : SimpleGraph V) (legal : G.IsKFlip next k)
      (answer : ∀ w, (∃ p : old.Walk v w, p.IsPath ∧ (p.length : ℕ∞) ≤ r) →
        (∃ z, next.Adj w z) → FlipWinning G r k next w) : FlipWinning G r k old v

private lemma lift_isolated_walk (G : SimpleGraph V) (S : Finset V) {v w : V}
    (p : (isolated G S).Walk v w) (hv : v ∉ S) :
    ∃ q : G.Walk v w, q.length = p.length ∧ q.support = p.support ∧ ∀ z ∈ q.support, z ∉ S := by
  induction p with
  | nil => exact ⟨.nil, rfl, rfl, by simpa using hv⟩
  | cons h p ih =>
    obtain ⟨_, hv', he⟩ := (isolated_adj ..).mp h
    obtain ⟨q, hlen, hsupp, hq⟩ := ih hv'
    exact ⟨.cons he q, by simp [hlen], by simp [hsupp], by simpa [hv] using hq⟩

private lemma simulate {G : SimpleGraph V} {r : ℕ∞} {k : ℕ} {S : Finset V} {v : V}
    (h : G.CopWinning r k S v) (hv : v ∉ S) : G.FlipWinning r (k + 2 ^ k) (isolated G S) v := by
  induction h with
  | move dest budget answer ih =>
    refine .move (isolated G dest) (isolate_finset G dest budget) ?_
    intro w ⟨p, hpath, hp⟩ ⟨z, hz⟩
    have hw := ((isolated_adj ..).mp hz).1
    -- A surviving runner endpoint is outside the new cop set. Its entire route avoids
    -- the old set, hence in particular the cops stationary in both sets.
    obtain ⟨q, hlen, hsupp, hq⟩ := lift_isolated_walk G _ p hv
    have hpath' : q.IsPath := Walk.IsPath.mk' (hsupp ▸ hpath.support_nodup)
    exact ih w ⟨q, hpath', hlen ▸ hp, fun u hu => Or.inl (hq u hu)⟩ hw hw

private lemma simulate_start {G : SimpleGraph V} {r : ℕ∞} {k : ℕ}
    (h : ∀ v, G.CopWinning r k ∅ v) : ∀ v, G.FlipWinning r (k + 2 ^ k) G v := by
  have h0 : isolated G ∅ = G := by ext x y; simp
  intro v
  simpa only [h0] using simulate (h v) (Finset.notMem_empty v)

private lemma cops_can_win [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ k : ℕ, ∀ v, G.CopWinning r k ∅ v := by
  classical
  let := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun _ => .move Finset.univ (by simp) ?_⟩
  exact fun w _ hn => (hn (Finset.mem_univ w)).elim

private lemma flips_can_win [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ v, G.FlipWinning r k G v := by
  obtain ⟨k, h⟩ := cops_can_win G r
  exact ⟨k + 2 ^ k, by have := Nat.two_pow_pos k; omega, simulate_start h⟩

/-- **Cop-width at a specified radius.** For a finite graph, this is the least number of
helicopter cops that can catch the robber from any starting vertex, initially with no cops on
the ground. The robber has the stated radius, possibly infinite.

Source: H. Buffière, R. Campbell, K. Hendrey and S. Oum, *Blind cop-width and balanced minors of
graphs*,
[§2.3, Definition 2.2 and the visible game, pp. 5–6](https://arxiv.org/pdf/2511.22278v1#page=5),
for the minimum number of cops in the visible game, including unbounded speed. The radius-zero
and empty-graph conventions here are not specified there. -/
public noncomputable def copWidth [Finite V] (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  by classical exact Nat.find (cops_can_win G r)

/-- **Flip-width at a specified radius.** For a finite graph this is the least positive number
of parts with which the flipper can win from every starting vertex. In the first round the
runner moves on the original graph; each later move uses the preceding flip.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§2.1, p. 3](https://arxiv.org/pdf/2306.15206v3#page=3),
for the minimum positive winning width at positive or infinite radius. The radius-zero and
empty-graph conventions here are not specified there. -/
public noncomputable def flipWidth [Finite V] (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  by classical exact Nat.find (flips_can_win G r)

/-- **Winning budget for helicopter cops.** On a finite simple graph the cop-width at radius $r$
is a winning budget from every initial robber position and is no larger than any other such budget.

Source: H. Buffière, R. Campbell, K. Hendrey and S. Oum, *Blind cop-width and balanced minors of
graphs*,
[§2.3, Definition 2.2 and the visible game, pp. 5–6](https://arxiv.org/pdf/2511.22278v1#page=5),
for defining visible cop-width by a minimum. The least-budget assertion with the radius-zero and
empty-graph conventions is not stated there and is proved here. -/
public theorem copWidth_isLeast [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    IsLeast {k : ℕ | ∀ v, G.CopWinning r k ∅ v} (G.copWidth r) := by
  classical exact ⟨Nat.find_spec (cops_can_win G r), fun _ => Nat.find_min' (cops_can_win G r)⟩

/-- **Winning part budget for flips.** On a finite simple graph the flip-width at radius $r$ is
the least positive part budget at which the flipper wins from every initial runner position.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§2.1, p. 3](https://arxiv.org/pdf/2306.15206v3#page=3),
for defining flip-width by the minimum winning positive budget. The least-budget assertion
including radius zero and the empty graph is not stated there and is proved here. -/
public theorem flipWidth_isLeast [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ v, G.FlipWinning r k G v} (G.flipWidth r) := by
  classical exact ⟨Nat.find_spec (flips_can_win G r), fun _ => Nat.find_min' (flips_can_win G r)⟩

attribute [local instance] MetaMathlibExt.FinGraph.fin

/-- **Bounded flip-width of a graph class.** At every finite radius $r$, the radius-$r$
flip-widths of the finite graphs in the class admit a common bound depending only on $r$.

Source: Y. Chang, S. Ko, O. Kwon and M. Lee, *A characterization of graphs of radius-$r$
flip-width at most 2*,
[§1, p. 1](https://arxiv.org/pdf/2306.15206v3#page=1),
for a bound depending on each positive finite radius. Radius zero in the definition here is not
specified there. -/
@[expose] public def _root_.MetaMathlibExt.FinGraph.BoundedFlipWidth
    (C : Set MetaMathlibExt.FinGraph) : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ G ∈ C, G.G.flipWidth r ≤ k

/-- **Cop-width bounds flip-width.** Let $G$ be a finite simple graph. At every radius $r$,
including zero and infinity, if $k$ helicopter cops can win then $\mathrm{fw}_r(G)\le k+2^k$.
In particular the same bound holds with $k=\operatorname{copwidth}_r(G)$.

Source: R. Hickingbotham, *Cop-Width, Flip-Width and Strong Colouring Numbers*,
[§2, Lemma 7, p. 6](https://arxiv.org/pdf/2309.05874v3#page=6),
for the visible-game bound $k+\pi_G(k)$ at positive finite radius and positive budget, where
$\pi_G(k)$ counts distinct neighborhood profiles. The displayed $k+2^k$ form covering zero
budget, radius zero and infinite radius is not stated there and is proved here. -/
public theorem flipWidth_le_copWidth_add_pow [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    (∀ k : ℕ, (∀ v, G.CopWinning r k ∅ v) → G.flipWidth r ≤ k + 2 ^ k) ∧
      G.flipWidth r ≤ G.copWidth r + 2 ^ G.copWidth r := by
  classical
  have hk (k : ℕ) (h : ∀ v, G.CopWinning r k ∅ v) : G.flipWidth r ≤ k + 2 ^ k :=
    (G.flipWidth_isLeast r).2 ⟨by have := Nat.two_pow_pos k; omega, simulate_start h⟩
  exact ⟨hk, hk _ (G.copWidth_isLeast r).1⟩

end SimpleGraph
