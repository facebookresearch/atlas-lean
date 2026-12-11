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

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[§5, before Remark 5.1, p. 19](https://arxiv.org/pdf/2302.00352v3#page=20). -/
@[expose] public def IsPartitionFlip (G H : SimpleGraph V) {P : Type*} (part : V → P) : Prop :=
  ∃ t : P → P → Prop, Std.Symm t ∧ ∀ x y,
    H.Adj x y ↔ x ≠ y ∧ ¬(G.Adj x y ↔ t (part x) (part y))

/-- **Flip using at most a given number of parts.** A $k$-flip of $G$ toggles adjacency between
chosen unordered pairs of parts of a partition into at most $k$ parts. Within a chosen diagonal
pair, only adjacency between distinct vertices is toggled.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[§5, before Remark 5.1, p. 19](https://arxiv.org/pdf/2302.00352v3#page=20). -/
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

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[proof of Lemma 5.5, p. 20](https://arxiv.org/pdf/2302.00352v3#page=21). -/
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

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[§4, Definition 4.1 and preceding paragraph, p. 16](https://arxiv.org/pdf/2302.00352v3#page=17). -/
public inductive CopWinning (G : SimpleGraph V) (r : ℕ∞) (k : ℕ) : Finset V → V → Prop where
  | move {old : Finset V} {v : V} (dest : Finset V) (budget : dest.card ≤ k)
      (answer : ∀ w, (∃ p : G.Walk v w, p.IsPath ∧ (p.length : ℕ∞) ≤ r ∧
        ∀ u ∈ p.support, u ∉ old ∨ u ∉ dest) → w ∉ dest → CopWinning G r k dest w) :
      CopWinning G r k old v

/-- **Winning flipper position.** From the current graph and runner position, announce a
$k$-flip of the original graph. After seeing it, the runner may move up to distance $r$ in the
current graph, including staying put. Every reply must end at an isolated vertex in the new
graph or leave another winning position. Infinite radius permits paths of any finite length.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[§5, game preceding Definition 5.2, p. 19](https://arxiv.org/pdf/2302.00352v3#page=20). -/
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

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[Definition 4.1, p. 16](https://arxiv.org/pdf/2302.00352v3#page=17). -/
public noncomputable def copWidth [Finite V] (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  by classical exact Nat.find (cops_can_win G r)

/-- **Flip-width at a specified radius.** For a finite graph this is the least positive number
of parts with which the flipper can win from every starting vertex. In the first round the
runner moves on the original graph; each later move uses the preceding flip.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[Definition 5.2, p. 19](https://arxiv.org/pdf/2302.00352v3#page=20). -/
public noncomputable def flipWidth [Finite V] (G : SimpleGraph V) (r : ℕ∞) : ℕ :=
  by classical exact Nat.find (flips_can_win G r)

/-- **Winning budget for helicopter cops.** On a finite simple graph the cop-width at radius $r$
is a winning budget from every initial robber position and is no larger than any other such budget.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[Definition 4.1, p. 16](https://arxiv.org/pdf/2302.00352v3#page=17). -/
public theorem copWidth_isLeast [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    IsLeast {k : ℕ | ∀ v, G.CopWinning r k ∅ v} (G.copWidth r) := by
  classical exact ⟨Nat.find_spec (cops_can_win G r), fun _ => Nat.find_min' (cops_can_win G r)⟩

/-- **Winning part budget for flips.** On a finite simple graph the flip-width at radius $r$ is
the least positive part budget at which the flipper wins from every initial runner position.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[Definition 5.2, p. 19](https://arxiv.org/pdf/2302.00352v3#page=20). -/
public theorem flipWidth_isLeast [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    IsLeast {k : ℕ | 1 ≤ k ∧ ∀ v, G.FlipWinning r k G v} (G.flipWidth r) := by
  classical exact ⟨Nat.find_spec (flips_can_win G r), fun _ => Nat.find_min' (flips_can_win G r)⟩

attribute [local instance] MetaMathlibExt.FinGraph.fin

/-- **Bounded flip-width of a graph class.** At every finite radius $r$, the radius-$r$
flip-widths of the finite graphs in the class admit a common bound depending only on $r$.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[Definition 5.3, p. 20](https://arxiv.org/pdf/2302.00352v3#page=21). -/
@[expose] public def _root_.MetaMathlibExt.FinGraph.BoundedFlipWidth
    (C : Set MetaMathlibExt.FinGraph) : Prop :=
  ∀ r : ℕ, ∃ k : ℕ, ∀ G ∈ C, G.G.flipWidth r ≤ k

/-- **Cop-width bounds flip-width.** Let $G$ be a finite simple graph. At every radius $r$,
including zero and infinity, if $k$ helicopter cops can win then $\mathrm{fw}_r(G)\le k+2^k$.
In particular the same bound holds with $k=\operatorname{copwidth}_r(G)$.

Source: S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*,
[Lemma 5.5, inequality (3), p. 20](https://arxiv.org/pdf/2302.00352v3#page=21). -/
public theorem flipWidth_le_copWidth_add_pow [Finite V] (G : SimpleGraph V) (r : ℕ∞) :
    (∀ k : ℕ, (∀ v, G.CopWinning r k ∅ v) → G.flipWidth r ≤ k + 2 ^ k) ∧
      G.flipWidth r ≤ G.copWidth r + 2 ^ G.copWidth r := by
  classical
  have hk (k : ℕ) (h : ∀ v, G.CopWinning r k ∅ v) : G.flipWidth r ≤ k + 2 ^ k :=
    (G.flipWidth_isLeast r).2 ⟨by have := Nat.two_pow_pos k; omega, simulate_start h⟩
  exact ⟨hk, hk _ (G.copWidth_isLeast r).1⟩

end SimpleGraph
