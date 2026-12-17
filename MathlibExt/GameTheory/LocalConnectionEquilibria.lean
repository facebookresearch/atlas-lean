/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LocalConnectionGame
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic

public section

namespace MathlibExt.GameTheory.LocalConnection

open SimpleGraph Finset
open scoped ENNReal NNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Pure equilibrium of unilateral link purchases.**
On a finite set of vertices, each player buys a set of links to other vertices at the same
nonnegative real price per link. Every bought link is usable in both directions. A player's
cost adds its own payments to its shortest-path distances to all vertices, with infinite cost
for an unreachable vertex. At equilibrium, replacing any one purchase set while all the other
sets remain fixed cannot reduce that player's cost.

Source: E. Tardos and T. Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
*Algorithmic Game Theory* (Cambridge University Press, 2007), §19.2.1, for unilateral
incident-link purchases, per-payer costs and Nash stability. The weak cost inequality for
arbitrary replacement sets on any finite player set is the predicate defined here. -/
def IsPurchaseEquilibrium (a : ℝ≥0) (s : Profile V) : Prop :=
  ∀ u (t : Strategy V u), playerCost a s u ≤ playerCost a (Function.update s u t) u

omit [Fintype V] in
private theorem other {s : Profile V} {u v w : V} (t : Strategy V u) (h : v ≠ u) :
    buys (Function.update s u t) v w ↔ buys s v w := by simp [buys, Function.update_of_ne h]

omit [Fintype V] in
private theorem self_buy {s : Profile V} {u v : V} (t : Strategy V u) (h : v ≠ u) :
    buys (Function.update s u t) u v ↔ ⟨v,h⟩ ∈ t := by
  simp [buys,h]

private noncomputable def rdist (s : Profile V) (u : V) : ℝ := ∑ v, ((network s).dist u v : ℝ)

omit [DecidableEq V] in
private theorem cost_at (a : ℝ≥0) (s : Profile V) (u : V) (h : ∀ v, (network s).Reachable u v) :
    playerCost a s u = ENNReal.ofReal ((a : ℝ) * (s u).card + rdist s u) := by
  unfold playerCost distanceCost rdist
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul a.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  congr 1; apply sum_congr rfl; intro v _; rw [← (h v).coe_dist_eq_edist, ENat.toENNReal_coe,
    ENNReal.ofReal_natCast]

omit [DecidableEq V] in
private theorem cost_unreachable (a : ℝ≥0) (s : Profile V) (u : V)
    (h : ¬∀ v, (network s).Reachable u v) : playerCost a s u = ⊤ := by
  obtain ⟨v, bad⟩ := not_forall.mp h
  have t : distanceCost (network s) u = ⊤ := ENNReal.sum_eq_top.mpr
    ⟨v,mem_univ _,by rw [edist_eq_top_of_not_reachable bad, ENat.toENNReal_top]⟩
  simp [playerCost,t]

private noncomputable def pays (s : Profile V) (u v : V) : ℝ := by
  classical exact if buys s u v then 1 else 0

omit [DecidableEq V] in
private theorem pays_sum (s : Profile V) (u : V) : ∑ v, pays s u v = (s u).card := by
  classical
  let T := (s u).map (Function.Embedding.subtype fun v => v ≠ u)
  have mem (v) : buys s u v ↔ v ∈ T := by
    constructor
    · rintro ⟨h,hv⟩; exact mem_map.mpr ⟨⟨v,h⟩,hv,rfl⟩
    · intro hv; obtain ⟨⟨w,h⟩,hw,rfl⟩ := mem_map.mp hv; exact ⟨h,hw⟩
  simp only [pays, mem, sum_boole]
  rw [show univ.filter (· ∈ T) = T by ext; simp]; simp [T]

omit [Fintype V] [DecidableEq V] in
private theorem one_le_dist {G : SimpleGraph V} {u v : V} (hr : G.Reachable u v) (h : u ≠ v) :
    1 ≤ G.dist u v := by
  by_contra! bad
  apply h; apply (edist_eq_zero_iff (G := G)).mp
  rw [← hr.coe_dist_eq_edist,show G.dist u v = 0 by omega]; rfl

private theorem unit_stable (s : Profile V) (u : V) (t : Strategy V u)
    (unique : ∀ v, buys s u v → ¬buys s v u) (small : ∀ v, (network s).dist u v ≤ 2)
    (reach : ∀ v, (network (Function.update s u t)).Reachable u v) :
    ((s u).card : ℝ) + rdist s u ≤ t.card + rdist (Function.update s u t) u := by
  classical
  let z := Function.update s u t
  have upd : z u = t := Function.update_self ..
  rw [← pays_sum s u, show (t.card : ℝ) = ∑ v, pays z u v by rw [pays_sum,upd]]
  unfold rdist; rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro v _
  change pays s u v + ((network s).dist u v : ℝ) ≤ pays z u v + ((network z).dist u v : ℝ)
  by_cases eq : u = v
  · subst v; simp [pays,buys]
  have ge : 1 ≤ (network z).dist u v := one_le_dist (reach v) eq
  by_cases new : buys z u v
  · have dn := dist_eq_one_iff_adj.mpr (show (network z).Adj u v from Or.inl new)
    by_cases old : buys s u v
    · have orig := dist_eq_one_iff_adj.mpr (show (network s).Adj u v from Or.inl old)
      simp [pays,old,new,dn,orig]
    · simp only [pays, ite_eq_left new, ite_eq_right old, dn, Nat.cast_one, zero_add]
      exact_mod_cast small v
  · by_cases orig : buys s u v
    · have hnone : ¬ (network z).Adj u v := by
        rintro (e|e)
        · exact new e
        · exact unique v orig ((other t (Ne.symm eq)).mp e)
      have neq := mt (dist_eq_one_iff_adj (G := network z)).mp hnone
      have hd : 2 ≤ (network z).dist u v := by omega
      rw [dist_eq_one_iff_adj.mpr (show (network s).Adj u v from Or.inl orig)]
      simp only [pays, ite_eq_left orig, ite_eq_right new, Nat.cast_one, zero_add]
      exact_mod_cast hd
    · simp only [pays,ite_eq_right orig,ite_eq_right new,zero_add]; apply Nat.cast_le.mpr
      by_cases adj : (network z).Adj u v
      · have rev : buys z v u := adj.resolve_left new
        have had : (network s).Adj u v := Or.inr ((other t (Ne.symm eq)).mp rev)
        have h := dist_eq_one_iff_adj.mpr had
        rw [h]; exact ge
      · have neq := mt (dist_eq_one_iff_adj (G := network z)).mp adj
        exact (small v).trans (by omega)

omit [Fintype V] [DecidableEq V] in
private theorem star_at (c u v : V) : (starGraph c).dist u v ≤ 2 := by
  have radial x : (starGraph c).edist x c ≤ 1 := by
    by_cases eq : x = c
    · subst x; simp
    · exact (edist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨eq, Or.inr rfl⟩)).le
  have h := (starGraph c).edist_triangle (u := u) (v := c) (w := v)
  rw [edist_comm (u := c) (v := v)] at h
  have e : (starGraph c).edist u v ≤ (2 : ℕ∞) := h.trans (add_le_add (radial _) (radial _))
  rw [← ((isTree_starGraph c).connected u v).coe_dist_eq_edist] at e; exact_mod_cast e

omit [Fintype V] in
private theorem star_no_saving (s : Profile V) (c u : V) (t : Strategy V u)
    (net : network s = starGraph c) (uniq : ∀ i j, buys s i j → ¬ buys s j i)
    (reach : ∀ v, (network (Function.update s u t)).Reachable u v) : (s u).card ≤ t.card := by
  classical
  let z := Function.update s u t
  by_cases e : u = c
  · subst u; apply card_le_card; intro v hv
    by_contra miss
    have hbuy : buys s c v := ⟨v.property,hv⟩
    have no : ¬(network z).Adj v c := by
      rintro (a|a)
      · exact uniq c v hbuy ((other t v.property).mp a)
      · exact miss ((self_buy t v.property).mp a)
    obtain ⟨path⟩ := (reach v).symm
    obtain ⟨k,hk,_,_⟩ := path.exists_eq_cons_of_ne v.property
    by_cases hc : k = c
    · exact no (hc ▸ hk)
    have os : (network s).Adj v k := by
      rcases hk with h|h
      · exact Or.inl ((other t v.property).mp h)
      · exact Or.inr ((other t hc).mp h)
    rw [net,starGraph_adj] at os; exact os.2.elim v.property hc
  · have edges (v) (hv : v ∈ s u) : v.val = c := by
      have h : (network s).Adj u v.val := Or.inl ⟨v.property,hv⟩
      rw [net,starGraph_adj] at h; exact h.2.resolve_left e
    by_cases old : (s u).Nonempty
    · obtain ⟨v,hv⟩ := old
      have he : s u = {v} := by
        ext w; constructor
        · intro hw; exact mem_singleton.mpr (Subtype.ext ((edges _ hw).trans (edges _ hv).symm))
        · intro hw; simpa [mem_singleton.mp hw] using hv
      rw [he,card_singleton]; apply card_pos.mpr
      obtain ⟨p⟩ := reach c
      obtain ⟨z',adj,_,_⟩ := p.exists_eq_cons_of_ne e
      have own : buys z u z' := by
        rcases adj with h|h
        · exact h
        · have ne : z' ≠ u := by rintro rfl; exact (network z).loopless.irrefl _ (Or.inr h)
          have incoming := (other t ne).mp h
          have link : (network s).Adj u z' := Or.inr incoming
          rw [net,starGraph_adj] at link
          have eq := link.2.resolve_left e
          have oldbuy : buys s u v.val := ⟨v.property,hv⟩
          rw [edges _ hv,← eq] at oldbuy
          exact (uniq _ _ oldbuy incoming).elim
      obtain ⟨hn,hm⟩ := own; exact ⟨⟨z',hn⟩, by simpa only [z, Function.update_self] using hm⟩
    · simp [not_nonempty_iff_eq_empty.mp old]

/-- **Stars are stable at link prices of at least one.**
On a finite nonempty vertex set each player may buy any set of links incident to itself.
A star with a specified center, in which no link has two paying endpoints, is a pure Nash
equilibrium at any real price $a\ge1$. Each player minimizes its own link payments plus the
sum of its distances to all vertices; disconnected pairs have infinite distance. The statement
allows reassignment of any subset of the deviator's purchases, not just single-link changes.

Source: Tardos and Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
*Algorithmic Game Theory* (2007), §19.2.2, Lemma 19.2, p. 489 (including the observation about
arbitrary assignments of star edges). -/
theorem equilibrium_of_star (a : ℝ≥0) (ha : 1 ≤ a) (s : Profile V) (c : V)
    (net : network s = starGraph c) (uniq : ∀ i j, buys s i j → ¬ buys s j i) :
    IsPurchaseEquilibrium a s := by
  classical
  intro u t
  let z := Function.update s u t
  by_cases hr : ∀ v, (network z).Reachable u v
  · have orig : ∀ v, (network s).Reachable u v := net ▸ (isTree_starGraph c).connected u
    rw [cost_at a s u orig,cost_at a z u hr, ENNReal.ofReal_le_ofReal_iff (by
      unfold rdist; positivity)]
    have le := star_no_saving s c u t net uniq hr
    have h := unit_stable s u t (uniq u) (fun v => net ▸ star_at c u v) hr
    have alc : (1 : ℝ) ≤ a := by exact_mod_cast ha
    simp only [z, Function.update_self] at *
    have e : ((s u).card : ℝ) ≤ t.card := Nat.cast_le.mpr le
    nlinarith [mul_nonneg (sub_nonneg.mpr alc) (sub_nonneg.mpr e)]
  · rw [cost_unreachable a z u hr]; exact le_top

/-- **Complete networks are stable at link prices of at most one.**
On a finite vertex set let each player pay a common nonnegative real price $a\le1$ per link
it buys plus the sum of its graph distances to all players. If each pair of distinct players
is linked and only one endpoint buys each link, no player can reduce cost by unilaterally
changing its purchases. An unreachable player contributes infinite distance.

Source: Tardos and Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
*Algorithmic Game Theory* (2007), §19.2.2, Lemma 19.2 and proof, p. 489 (stability at price at
most one for a complete graph with each edge assigned to one endpoint). The purchase-profile
inequality, including the vacuous empty-player case, is proved here. -/
theorem equilibrium_of_complete (a : ℝ≥0) (ha : a ≤ 1) (s : Profile V) (net : network s = ⊤)
    (uniq : ∀ i j, buys s i j → ¬buys s j i) : IsPurchaseEquilibrium a s := by
  classical
  intro u t
  let z := Function.update s u t
  by_cases hr : ∀ v, (network z).Reachable u v
  · have orig : ∀ v, (network s).Reachable u v := by
      let _ : Nonempty V := ⟨u⟩; rw [net]; exact connected_top u
    have minD v : (network s).dist u v ≤ (network z).dist u v := by
      by_cases eq : u = v
      · subst v; simp
      have ad : (network s).Adj u v := by rw [net]; exact (top_adj _ _).mpr eq
      rw [dist_eq_one_iff_adj.mpr ad]
      exact one_le_dist (hr v) eq
    have sm v : (network s).dist u v ≤ 2 := by
      by_cases eq : u = v
      · subst v; simp
      have ad : (network s).Adj u v := by rw [net]; exact (top_adj _ _).mpr eq
      rw [dist_eq_one_iff_adj.mpr ad]
      decide
    rw [cost_at a s u orig,cost_at a z u hr, ENNReal.ofReal_le_ofReal_iff (by
      unfold rdist; positivity)]
    have h := unit_stable s u t (uniq u) sm hr
    have alc : (a : ℝ) ≤ 1 := by exact_mod_cast ha
    change (a : ℝ) * (s u).card + rdist s u ≤ a * (z u).card + rdist z u
    have d : rdist s u ≤ rdist z u := sum_le_sum fun v _ => Nat.cast_le.mpr (minD v)
    simp only [z,Function.update_self] at *
    by_cases le : (s u).card ≤ t.card
    · exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) a.coe_nonneg) d
    · have less : (t.card : ℝ) ≤ (s u).card := Nat.cast_le.mpr (le_of_not_ge le)
      nlinarith [mul_nonneg (sub_nonneg.mpr alc) (sub_nonneg.mpr less)]
  · rw [cost_unreachable a z u hr]; exact le_top

private theorem equilibrium_reaches (a : ℝ≥0) (s : Profile V) (eq : IsPurchaseEquilibrium a s)
    (u v : V) : (network s).Reachable u v := by
  classical
  by_contra bad
  let t : Strategy V u := univ
  let z := Function.update s u t
  have all v : (network z).Reachable u v := by
    by_cases h : v = u
    · subst v; exact Reachable.refl _
    · exact Adj.reachable (G := network z) (Or.inl ((self_buy t h).mpr (mem_univ _)))
  have d := eq u t
  rw [cost_unreachable a s u (fun h => bad (h v)), cost_at a z u all] at d
  exact ENNReal.ofReal_ne_top (top_le_iff.mp d)

/-- **No equilibrium distance exceeds the price of one link plus one.**
On a finite vertex set let each player pay a nonnegative real price $a$ for each link it buys,
plus its distances to all players in the undirected network. An unreachable vertex contributes
infinite cost. If no unilateral change of purchases decreases cost, all vertex pairs are
reachable and the distance between any two vertices is at most $a+1$. In particular, if $a<1$
the network is complete, and if $a<2$ every pair is at distance at most two.

Source: Tardos and Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
*Algorithmic Game Theory* (2007), §19.2.2, discussion after Theorem 19.3 (uniqueness below
price one). The general pairwise bound and the consequence below price two are proved here. -/
theorem IsPurchaseEquilibrium.distance_bounds {a : ℝ≥0} {s : Profile V}
    (eq : IsPurchaseEquilibrium a s) :
    (∀ u v, (network s).Reachable u v ∧ ((network s).dist u v : ℝ) ≤ a + 1) ∧
    (a < 1 → network s = ⊤) ∧ (a < 2 → ∀ u v, (network s).dist u v ≤ 2) := by
  classical
  let G := network s
  have bound (u v : V) : (G.dist u v : ℝ) ≤ a + 1 := by
    by_cases same : u = v
    · subst v; simp only [dist_self, Nat.cast_zero]; positivity
    by_cases adj : G.Adj u v
    · rw [dist_eq_one_iff_adj.mpr adj]; simp
    let w : {j : V // j ≠ u} := ⟨v, Ne.symm same⟩
    let t := insert w (s u)
    let z := Function.update s u t
    let H := network z
    have keep i j (h : buys s i j) : buys z i j := by
      by_cases b : i = u
      · subst i; obtain ⟨hn, h⟩ := h; exact (self_buy t hn).mpr (mem_insert_of_mem h)
      · exact (other t b).mpr h
    have sub : G ≤ H := by intro i j h; exact h.imp (keep i j) (keep j i)
    have reach k := equilibrium_reaches a s eq u k
    have connected k := (reach k).mono sub
    have improved : H.dist u v = 1 := dist_eq_one_iff_adj.mpr
      (Or.inl ((self_buy t (Ne.symm same)).mpr (mem_insert_self w _)))
    have noninc k : (H.dist u k : ℝ) ≤ G.dist u k := by
      obtain ⟨P,hP⟩ := (reach k).exists_walk_length_eq_dist
      have h := H.dist_le (P.mapLe sub); rw [Walk.length_mapLe,hP] at h; exact_mod_cast h
    have miss : w ∉ s u := fun h => adj (Or.inl ⟨w.property,h⟩)
    have size : (z u).card = (s u).card + 1 := by simp [z,t,miss]
    have pref := eq u t
    rw [cost_at a s u reach, cost_at a z u connected,
      ENNReal.ofReal_le_ofReal_iff (by unfold rdist; positivity), size, Nat.cast_add,
      Nat.cast_one] at pref
    have others := sum_le_sum (s := univ.erase v) (fun k _ => noninc k)
    have D (p : Profile V) : rdist p u =
        (∑ k ∈ univ.erase v, ((network p).dist u k : ℝ)) + (network p).dist u v :=
      (sum_erase_add _ _ (mem_univ v)).symm
    rw [D s, D z] at pref
    change (network z).dist u v = 1 at improved; rw [improved, Nat.cast_one] at pref
    change (∑ k ∈ univ.erase v, ((network z).dist u k : ℝ)) ≤
      ∑ k ∈ univ.erase v, ((network s).dist u k : ℝ) at others
    change ((network s).dist u v : ℝ) ≤ _; linarith
  refine ⟨fun u v => ⟨equilibrium_reaches a s eq u v,bound u v⟩,?_,?_⟩
  · intro a1; apply le_antisymm le_top; intro u v edge
    have pos : 1 ≤ G.dist u v :=
      one_le_dist (equilibrium_reaches a s eq u v) ((top_adj _ _).mp edge)
    have lt : (G.dist u v : ℝ) < 2 := by
      have := bound u v; have h : (a : ℝ) < 1 := by exact_mod_cast a1
      linarith
    have nlt : G.dist u v < 2 := by exact_mod_cast lt
    exact dist_eq_one_iff_adj.mp (show (network s).dist u v = 1 by change G.dist u v = 1; omega)
  · intro a2 u v; have lt : (G.dist u v : ℝ) < 3 := by
      have := bound u v; have h : (a : ℝ) < 2 := by exact_mod_cast a2
      linarith
    have nlt : G.dist u v < 3 := by exact_mod_cast lt
    change G.dist u v ≤ 2; omega

private theorem duplicate_free (a : ℝ≥0) (ha : 0 < a) (s : Profile V)
    (eq : IsPurchaseEquilibrium a s) (u v : V) (hu : buys s u v) : ¬buys s v u := by
  classical
  intro hv; obtain ⟨hne,mem⟩ := hu
  let w : {j : V // j ≠ u} := ⟨v,hne⟩
  let t := (s u).erase w
  let z := Function.update s u t
  have keep i j (e : buys s i j) : (network z).Adj i j := by
    by_cases hi : i = u
    · subst i; by_cases hj : j = v
      · subst j; exact Or.inr ((other t hne).mpr hv)
      · obtain ⟨h,m⟩ := e
        exact Or.inl ((self_buy t h).mpr (mem_erase.mpr ⟨fun h => hj (congrArg Subtype.val h),m⟩))
    · exact Or.inl ((other t hi).mpr e)
  have sub : network s ≤ network z := by
    intro i j h; rcases h with h|h
    · exact keep i j h
    · exact (keep j i h).symm
  have reach := equilibrium_reaches a s eq u
  have after j := (reach j).mono sub
  have cheaper : rdist z u ≤ rdist s u := by
    apply sum_le_sum; intro j _; apply Nat.cast_le.mpr
    obtain ⟨P,hP⟩ := (reach j).exists_walk_length_eq_dist
    simpa only [Walk.length_mapLe, hP] using (network z).dist_le (P.mapLe sub)
  have fewer : (z u).card < (s u).card := by
    simp only [z, Function.update_self]; exact card_erase_lt_of_mem mem
  have pref := eq u t
  rw [cost_at a s u reach, cost_at a z u after,
    ENNReal.ofReal_le_ofReal_iff (by unfold rdist; positivity)] at pref
  have pos : (0 : ℝ) < a := by exact_mod_cast ha
  have lower := mul_lt_mul_of_pos_left (Nat.cast_lt.mpr fewer) pos
  exact (not_lt_of_ge pref) (add_lt_add_of_lt_of_le lower cheaper)

private noncomputable def pairCharge (a : ℝ≥0) (s : Profile V) (u v : V) : ℝ :=
  a * pays s u v + (network s).dist u v

omit [DecidableEq V] in
private theorem social_pair_sum (a : ℝ≥0) (s : Profile V) (h : ∀ i j, (network s).Reachable i j) :
    socialCost a s = ENNReal.ofReal (∑ u, ∑ v, pairCharge a s u v) := by
  unfold socialCost; rw [ENNReal.ofReal_sum_of_nonneg (by
    intro i _; apply sum_nonneg; intro j _; unfold pairCharge pays; split_ifs <;> positivity)]
  apply sum_congr rfl; intro i _; rw [cost_at a s i (h i)]; congr 1
  simp only [pairCharge, sum_add_distrib, ← mul_sum, pays_sum, rdist]

/-- **Cheap links make every equilibrium socially optimal.**
On a finite vertex set, each player can buy any set of links to other vertices at a common
real price $0\le a<1$. Costs count a player's own purchases and all its distances in the
undirected network, with an infinite charge for any unreachable vertex. If no player benefits
from a unilateral change, the sum of all players' costs is minimal over all purchase profiles,
even those in which both endpoints pay for the same link.

Source: Tardos and Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
*Algorithmic Game Theory* (2007), §19.2.2, after Theorem 19.3, pp. 489–490, observes that the
complete equilibrium graph below price one gives price of anarchy one. The all-profile cost
inequality, including duplicate purchases, zero price and zero social cost, is proved here. -/
theorem IsPurchaseEquilibrium.min_social_cost {a : ℝ≥0} {s : Profile V}
    (eq : IsPurchaseEquilibrium a s) (cheap : a < 1) (r : Profile V) :
    socialCost a s ≤ socialCost a r := by
  classical
  by_cases conn : ∀ u v, (network r).Reachable u v
  · rw [social_pair_sum a r conn, social_pair_sum a s (equilibrium_reaches a s eq)]
    apply ENNReal.ofReal_le_ofReal
    have H (u v : V) : pairCharge a s u v + pairCharge a s v u ≤
        pairCharge a r u v + pairCharge a r v u := by
      by_cases same : u = v
      · subst v; simp [pairCharge,pays,buys]
      have complete := eq.distance_bounds.2.1 cheap
      have link : (network s).Adj u v := by rw [complete]; exact (top_adj _ _).mpr same
      have u1 := dist_eq_one_iff_adj.mpr link
      have v1 := dist_eq_one_iff_adj.mpr link.symm
      have src : pairCharge a s u v + pairCharge a s v u = a + 2 := by
        unfold pairCharge; rw [u1,v1]; by_cases zero : a = 0
        · simp [zero]; norm_num
        · have nod := duplicate_free a (pos_of_ne_zero zero) s eq
          rcases link with l|l
          · simp [pays,l,nod _ _ l]; ring
          · simp [pays,l,nod _ _ l]; ring
      rw [src]; unfold pairCharge
      by_cases adj : (network r).Adj u v
      · rw [dist_eq_one_iff_adj.mpr adj, dist_eq_one_iff_adj.mpr adj.symm]
        rcases adj with p|p <;> simp only [pays,p,ite_true,Nat.cast_one,mul_one]
        all_goals split_ifs <;> linarith [a.coe_nonneg]
      · have d := one_le_dist (conn u v) same
        have ne := mt (dist_eq_one_iff_adj (G := network r)).mp adj
        have d2 : 2 ≤ (network r).dist u v := by omega
        rw [dist_comm (G := network r) (u := v) (v := u)]
        have realD : (2 : ℝ) ≤ (network r).dist u v := by exact_mod_cast d2
        simp only [pays, mt Or.inl adj, mt Or.inr adj, ite_false,mul_zero,zero_add]
        have h : (a : ℝ) < 1 := by exact_mod_cast cheap
        linarith
    have HS := sum_le_sum (s := (univ : Finset V)) (fun i _ =>
      sum_le_sum (s := (univ : Finset V)) (fun j _ => H i j))
    simp only [sum_add_distrib] at HS
    rw [sum_comm (f := fun i j => pairCharge a s j i),
      sum_comm (f := fun i j => pairCharge a r j i)] at HS
    linarith
  · obtain ⟨u, h⟩ := not_forall.mp conn
    have inf : socialCost a r = ⊤ := ENNReal.sum_eq_top.mpr ⟨u,mem_univ u,cost_unreachable a r u h⟩
    rw [inf]; exact le_top

private theorem price_le_of_paid_triangle {a : ℝ≥0} {s : Profile V}
    (eq : IsPurchaseEquilibrium a s) (net : network s = ⊤) {u v k : V}
    (pay : buys s u v) (uk : u ≠ k) (vk : v ≠ k) : a ≤ 1 := by
  classical
  obtain ⟨ne,mem⟩ := pay
  let w : {j : V // j ≠ u} := ⟨v,ne⟩
  let t := (s u).erase w
  let z := Function.update s u t
  have stay (j : V) (ju : j ≠ u) (jv : j ≠ v) : (network z).Adj u j := by
    have orig : (network s).Adj u j := by rw [net]; exact (top_adj _ _).mpr (Ne.symm ju)
    rcases orig with ⟨h,m⟩|h
    · exact Or.inl ((self_buy t ju).mpr (mem_erase.mpr ⟨fun e => jv (congrArg Subtype.val e),m⟩))
    · exact Or.inr ((other t ju).mpr h)
  have kv : (network z).Adj k v := by
    have orig : (network s).Adj k v := by rw [net]; exact (top_adj _ _).mpr (Ne.symm vk)
    exact orig.imp ((other t (Ne.symm uk)).mpr) ((other t ne).mpr)
  let bridge : (network z).Walk u v := .cons (stay k (Ne.symm uk) (Ne.symm vk)) (.cons kv .nil)
  have reaches j : (network z).Reachable u j := by
    by_cases e : j = u
    · subst j; exact Reachable.refl _
    by_cases f : j = v
    · subst j; exact ⟨bridge⟩
    · exact (stay j e f).reachable
  have unchanged (j : V) (hj : j ≠ v) : (network z).dist u j = (network s).dist u j := by
    by_cases ju : j = u
    · subst j; simp
    · rw [dist_eq_one_iff_adj.mpr (stay j ju hj),net]
      exact (dist_eq_one_iff_adj.mpr ((top_adj _ _).mpr (Ne.symm ju))).symm
  have rest := sum_congr (s₁ := univ.erase v) rfl (fun j hj =>
    congrArg (fun m : ℕ => (m : ℝ)) (unchanged j (ne_of_mem_erase hj)))
  have D (p : Profile V) : rdist p u =
      (∑ j ∈ univ.erase v, ((network p).dist u j : ℝ)) + (network p).dist u v :=
    (sum_erase_add _ _ (mem_univ v)).symm
  have extra : rdist z u ≤ rdist s u + 1 := by
    rw [D z,D s,rest,dist_eq_one_iff_adj.mpr (show (network s).Adj u v from Or.inl ⟨ne,mem⟩)]
    have two : (network z).dist u v ≤ 2 := (network z).dist_le bridge
    have realTwo : ((network z).dist u v : ℝ) ≤ 2 := by exact_mod_cast two
    push_cast; linarith
  have cs : (z u).card + 1 = (s u).card := by
    simp only [z,Function.update_self,t]; exact card_erase_add_one mem
  have count : ((z u).card : ℝ) + 1 = (s u).card := by exact_mod_cast cs
  have pref := eq u t
  rw [cost_at a s u (equilibrium_reaches a s eq u), cost_at a z u reaches,
    ENNReal.ofReal_le_ofReal_iff (by unfold rdist; positivity), ← count] at pref
  change (a : ℝ) ≤ 1; linarith

/-- **The exact stability threshold for a singly purchased complete network.**
In the unilateral link-purchase game on at least three and finitely many vertices, suppose
every distinct pair is linked and exactly one endpoint pays for each link. Each player pays a
common nonnegative real price $a$ per purchase plus its distances to all vertices, with an
infinite charge for unreachable vertices. This profile admits no profitable unilateral change
of purchases if and only if $a\le1$.

Source: Tardos and Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf),
*Algorithmic Game Theory* (2007), §19.2.2, Lemma 19.2 (sufficiency). Necessity for at least
three vertices is proved here. -/
theorem equilibrium_complete_iff (a : ℝ≥0) (s : Profile V) (hn : 3 ≤ Fintype.card V)
    (net : network s = ⊤) (uniq : ∀ i j, buys s i j → ¬buys s j i) :
    IsPurchaseEquilibrium a s ↔ a ≤ 1 := by
  refine ⟨fun eq => ?_,fun ha => equilibrium_of_complete a ha s net uniq⟩
  obtain ⟨u,v,k,uv,uk,vk⟩ := Fintype.two_lt_card_iff.mp hn
  have e : (network s).Adj u v := by rw [net]; exact (top_adj _ _).mpr uv
  exact e.elim (fun h => price_le_of_paid_triangle eq net h uk vk)
    (fun h => price_le_of_paid_triangle eq net h vk uk)

end MathlibExt.GameTheory.LocalConnection
