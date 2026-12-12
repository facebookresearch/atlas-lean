/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LocalConnectionGame
public import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# Equilibrium social cost versus network diameter

For each player compare its cost with the cost of retaining only its purchases from a common
shortest-path tree. These are separate unilateral deviations, not a coordinated deviation.
Tree links keep their original payers, including a choice of one payer for a doubly bought link.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in Nisan et al., *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.1 (link and distance costs) and §19.2.3, Lemma 19.4, pp. 489–490, for the $O(d)$ comparison with minimum cost. The factor $3d$ for total profile cost with purchases counted by payer, including all comparison profiles at every finite nonnegative price, is proved here by a rooted-tree deviation.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LocalConnection

open Finset SimpleGraph
open scoped NNReal ENNReal Sym2

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Nash (α : ℝ≥0) (s : Profile V) :=
  ∀ (u : V) (t : Strategy V u), playerCost α s u ≤ playerCost α (Function.update s u t) u

omit [DecidableEq V] in
private lemma finite_reach {G : SimpleGraph V} {x : V} (h : distanceCost G x ≠ ⊤) (y : V) :
    G.Reachable x y := by
  exact edist_ne_top_iff_reachable.mp (fun inf => h (ENNReal.sum_eq_top.mpr
    ⟨y, mem_univ _, by simp [inf]⟩))

private lemma connected_of_nash [Nonempty V] (α : ℝ≥0) (s : Profile V) (hs : Nash α s) :
    (network s).Connected := by
  constructor
  intro u
  apply finite_reach
  let star := Function.update s u (univ : Strategy V u)
  have reach (v : V) : (network star).Reachable u v := by
    by_cases h : v = u
    · subst v; exact .refl _
    · exact (show (network star).Adj u v from Or.inl ⟨h, by simp [star]⟩).reachable
  have finite : distanceCost (network star) u ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun v _ =>
    ENat.toENNReal_ne_top.mpr (edist_ne_top_iff_reachable.mpr (reach v)))
  have h : playerCost α star u ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp), finite⟩
  exact ne_top_of_le_ne_top h ((le_add_self : distanceCost (network s) u ≤ playerCost α s u).trans
    (hs u univ))

omit [Fintype V] [DecidableEq V] in
private lemma parent_exists {G : SimpleGraph V} (hc : G.Connected) (r x : V) (hx : x ≠ r) :
    ∃ y, G.Adj x y ∧ G.dist y r < G.dist x r := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x r
  cases w with
  | nil => exact (hx rfl).elim
  | cons e p =>
    rw [Walk.length_cons] at hw
    exact ⟨_, e, (dist_le p).trans_lt (by omega)⟩

private abbrev Purchase (V : Type*) := (u : V) × {v : V // v ≠ u}

-- Pick a parent one level closer to the root, then select an owner of that particular link.
omit [DecidableEq V] in
private lemma rooted_purchases (s : Profile V) (r : V) (hc : (network s).Connected) :
    ∃ t : Profile V, (∀ u, t u ⊆ s u) ∧ purchaseCount t ≤ Fintype.card V - 1 ∧
      ∀ x, (network t).edist x r ≤ ((network s).dist x r : ℕ∞) := by
  classical
  let A := univ.erase r
  have select (x : A) : ∃ (y : V) (p : Purchase V), p.2 ∈ s p.1 ∧
      s(p.1, p.2.val) = s(x.val, y) ∧ (network s).dist y r < (network s).dist x.val r := by
    obtain ⟨y, adj, lt⟩ := parent_exists hc r x.val (mem_erase.mp x.property).1
    rcases adj with ⟨ne, h⟩ | ⟨ne, h⟩
    · exact ⟨y, ⟨_, ⟨_, ne⟩⟩, h, rfl, lt⟩
    · exact ⟨y, ⟨_, ⟨_, ne⟩⟩, h, Sym2.eq_swap, lt⟩
  choose par owner paid ends decreases using select
  let P := A.attach.image owner
  let t : Profile V := fun u => (s u).filter fun v => Sigma.mk u v ∈ P
  have total : purchaseCount t ≤ P.card := by
    rw [purchaseCount, ← card_sigma]
    apply card_le_card; intro p hp; exact (mem_filter.mp (mem_sigma.mp hp).2).2
  have card : P.card ≤ Fintype.card V - 1 := by
    have h := card_image_le (s := A.attach) (f := owner)
    simpa [P, A, card_erase_of_mem (mem_univ r)] using h
  refine ⟨t, fun _ => filter_subset .., total.trans card, ?_⟩
  have adj (x : A) : (network t).Adj x.val (par x) := by
    have hmem : (owner x).2 ∈ t (owner x).1 := mem_filter.mpr
      ⟨paid x, mem_image_of_mem _ (mem_attach _ _)⟩
    have h : s((owner x).1, (owner x).2.val) ∈ (network t).edgeSet :=
      (network t).mem_edgeSet.mpr (Or.inl ⟨_, hmem⟩)
    exact (network t).mem_edgeSet.mp ((ends x) ▸ h)
  intro x
  generalize hd : (network s).dist x r = d
  induction d using Nat.strong_induction_on generalizing x with
  | ind d ih =>
    by_cases e : x = r
    · subst x; simp
    let a : A := ⟨x, mem_erase.mpr ⟨e, mem_univ _⟩⟩
    have hlt : (network s).dist (par a) r < d := hd ▸ decreases a
    calc
      _ ≤ (network t).edist x (par a) + (network t).edist (par a) r := SimpleGraph.edist_triangle
      _ ≤ 1 + ((network s).dist (par a) r : ℕ∞) := by
        rw [edist_eq_one_iff_adj.mpr (adj a)]; exact add_le_add_right (ih _ hlt _ rfl) _
      _ ≤ _ := by exact_mod_cast (show 1 + (network s).dist (par a) r ≤ d by omega)

omit [Fintype V] in
private lemma retained_le (s t : Profile V) (sub : ∀ u, t u ⊆ s u) (u : V) :
    network t ≤ network (Function.update s u (t u)) := by
  have keep (x y : V) (h : buys t x y) : buys (Function.update s u (t u)) x y := by
    obtain ⟨hne, hm⟩ := h
    refine ⟨hne, ?_⟩
    by_cases e : x = u
    · subst x; simpa using hm
    · simpa [Function.update_of_ne e] using sub x hm
  exact fun a b h => h.imp (keep a b) (keep b a)

omit [DecidableEq V] in
private lemma edges_le_purchases (s : Profile V) :
    Nat.card (network s).edgeSet ≤ purchaseCount s := by
  classical
  let A := univ.sigma s
  let f (p : Purchase V) := s(p.1, p.2.val)
  have sub : (network s).edgeFinset ⊆ A.image f := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h; rcases (network s).mem_edgeSet.mp (mem_edgeFinset.mp h) with ⟨ne, hm⟩ | ⟨ne, hm⟩
      · exact mem_image.mpr ⟨⟨x, ⟨y, ne⟩⟩, mem_sigma.mpr ⟨mem_univ _, hm⟩, rfl⟩
      · exact mem_image.mpr ⟨⟨y, ⟨x, ne⟩⟩, mem_sigma.mpr ⟨mem_univ _, hm⟩, Sym2.eq_swap⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  have hp : A.card = purchaseCount s := card_sigma ..
  exact (card_le_card sub).trans (card_image_le.trans_eq hp)

omit [DecidableEq V] in
private lemma competitor_connected [Nonempty V] (α : ℝ≥0) (t : Profile V)
    (h : socialCost α t ≠ ⊤) : (network t).Connected := by
  constructor; intro x
  apply finite_reach
  have hcost := ENNReal.sum_ne_top.mp h x (mem_univ _)
  exact ne_top_of_le_ne_top hcost (le_add_self : distanceCost (network t) x ≤ playerCost α t x)

-- Compare each deviation directly with the competitor's communication distances. Every
-- off-diagonal distance there is at least one; at equilibrium the retained root paths give 2d.
private lemma unilateral_bound (α : ℝ≥0) (s t : Profile V) (hs : Nash α s) {r : V}
    (keep : Profile V) (sub : ∀ u, keep u ⊆ s u)
    (rad : ∀ x, (network keep).edist x r ≤ ((network s).dist x r : ℕ∞))
    (hc : (network s).Connected) (u : V) : playerCost α s u ≤
      (α : ℝ≥0∞) * (keep u).card + 2 * ((network s).diam : ℝ≥0∞) * distanceCost (network t) u := by
  let _ : Nonempty V := ⟨u⟩
  let dev : Profile V := Function.update s u (keep u)
  have hsub : network keep ≤ network dev := retained_le s keep sub u
  let d := (network s).diam
  have hd (x : V) : (network keep).edist x r ≤ (d : ℕ∞) :=
    (rad x).trans (by exact_mod_cast dist_le_diam (connected_iff_ediam_ne_top.mp hc))
  refine (hs u (keep u)).trans ?_
  change (α : ℝ≥0∞) * (dev u).card + _ ≤ _
  rw [show dev u = keep u by simp [dev], distanceCost, distanceCost, mul_sum]
  refine add_le_add_right (sum_le_sum (fun v _ => ?_)) _
  by_cases e : u = v
  · subst v; simp
  · have h1 : (network dev).edist u v ≤ (network keep).edist u v := (Hom.ofLE hsub).edist_le u v
    have h2 : (network keep).edist u v ≤ (2 * d : ℕ) := calc
      _ ≤ (network keep).edist u r + (network keep).edist r v := SimpleGraph.edist_triangle
      _ ≤ (d : ℕ∞) + d := by
        rw [SimpleGraph.edist_comm (u := r) (v := v)]; exact add_le_add (hd u) (hd v)
      _ = _ := by simp [two_mul]
    have hr := ENat.toENNReal_mono (h1.trans h2)
    have hon : (1 : ℝ≥0∞) ≤ ((network t).edist u v : ℝ≥0∞) := by
      have hne : (network t).edist u v ≠ 0 := edist_eq_zero_iff.not.mpr e
      exact_mod_cast ENat.toENNReal_mono (Order.one_le_iff_ne_zero.mpr hne)
    calc
      _ ≤ 2 * (d : ℝ≥0∞) := by simpa using hr
      _ = 2 * (d : ℝ≥0∞) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right hon _

/-- **Social cost of a diameter-$d$ local connection equilibrium is at most $3d$ times optimal.**
For a finite set of players and finite price $\alpha\ge0$ per link, a profile specifies which
other players each player pays to connect to. Links are undirected and usable by everyone;
a player's cost is its purchase bill plus the sum of its distances to all players, infinite
for unreachable pairs. Suppose no player can reduce this cost by changing its own purchases
alone. Let $d$ be the diameter of the formed network. Its social cost (the sum of individual
costs) is at most $3d$ times that of any comparison profile, including disconnected profiles
in extended nonnegative arithmetic. Empty and one-player networks have zero social cost.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in Nisan et al., *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.3, Lemma 19.4, pp. 489–490, for the asymptotic $O(d)$ bound relative to minimum social cost. The explicit $3d$ comparison with each profile, using ordered distances and individual purchase bills, is proved here, including zero price, disconnected comparators, and zero- or one-player sets. -/
theorem equilibrium_socialCost_le_three_diam (α : ℝ≥0) (s : Profile V)
    (hs : ∀ (u : V) (t : Strategy V u), playerCost α s u ≤ playerCost α (Function.update s u t) u)
    (t : Profile V) : socialCost α s ≤ 3 * ((network s).diam : ℝ≥0∞) * socialCost α t := by
  cases subsingleton_or_nontrivial V with
  | inl small =>
    have zero (u : V) : s u = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w _ => w.2 (Subsingleton.elim ..)
    have cost : socialCost α s = 0 := by
      simp only [socialCost, playerCost, zero, card_empty, Nat.cast_zero, mul_zero, zero_add]
      apply sum_eq_zero; intro u _
      apply sum_eq_zero; intro v _; rw [Subsingleton.elim u v, SimpleGraph.edist_self]; simp
    rw [cost]; exact zero_le
  | inr many =>
    let r : V := Classical.ofNonempty
    have hc := connected_of_nash α s hs
    let d := ((network s).diam : ℝ≥0∞)
    have pos : 0 < (network s).diam := by
      obtain ⟨x, y, ne⟩ := exists_pair_ne V
      exact (hc.pos_dist_of_ne ne).trans_le (dist_le_diam (connected_iff_ediam_ne_top.mp hc))
    have one : (1 : ℝ≥0∞) ≤ d := by
      change (1 : ℝ≥0∞) ≤ ((network s).diam : ℝ≥0∞); exact_mod_cast (Nat.succ_le_iff.mpr pos)
    by_cases ht : socialCost α t = ⊤
    · rw [ht, ENNReal.mul_top (by positivity)]; exact le_top
    obtain ⟨keep, sub, count, rad⟩ := rooted_purchases s r hc
    have htconn := competitor_connected α t ht
    have minCount : Fintype.card V - 1 ≤ purchaseCount t := by
      have he := htconn.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card] at he
      have := edges_le_purchases t; omega
    have le := sum_le_sum (s := (univ : Finset V))
      (fun u _ => unilateral_bound α s t hs keep sub rad hc u)
    change socialCost α s ≤ _ at le
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum] at le
    change socialCost α s ≤ (α : ℝ≥0∞) * purchaseCount keep +
      2 * d * totalDistance (network t) at le
    have purchase : (α : ℝ≥0∞) * purchaseCount keep ≤ (α : ℝ≥0∞) * purchaseCount t :=
      mul_le_mul_right (by exact_mod_cast count.trans minCount) _
    have hmul : (2 : ℝ≥0∞) * d ≤ 3 * d := by gcongr; norm_num
    rw [socialCost_eq α t, mul_add]
    have coef : 1 ≤ 3 * d := one.trans (le_mul_of_one_le_left' (by norm_num))
    exact le.trans (add_le_add (purchase.trans (le_mul_of_one_le_left' coef))
      (mul_le_mul_left hmul _))

end MathlibExt.GameTheory.LocalConnection
