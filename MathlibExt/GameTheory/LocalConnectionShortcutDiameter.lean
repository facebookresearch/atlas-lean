/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LocalConnectionGame
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Shortcut savings in the local connection game

Only the deviating player's link purchases change. The graph is undirected, so the new link
can shorten distances to players other than its other endpoint. This concerns equilibrium
diameter, not the social-cost or price-of-anarchy conclusion of the textbook theorem.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in Nisan et al., *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.1 (finite-player purchase and distance costs) and §19.2.3, Theorem 19.5, pp. 490–491 (endpoint-shortcut argument for a square-root diameter bound). The parity-sensitive estimate, its all-price correction, and the sufficient price threshold are proved here; the four-player equilibrium check is in the test module.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LocalConnection

open Finset SimpleGraph
open scoped NNReal ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Stable (α : ℝ≥0) (s : Profile V) :=
  ∀ (u : V) (t : Strategy V u), playerCost α s u ≤ playerCost α (Function.update s u t) u

omit [DecidableEq V] in
private lemma finite_cost (α : ℝ≥0) (s : Profile V) (u : V)
    (h : ∀ v, (network s).Reachable u v) : playerCost α s u =
    ((α * (s u).card + (∑ x, (network s).dist u x : ℕ) : ℝ≥0) : ℝ≥0∞) := by
  simp only [playerCost, distanceCost, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    Nat.cast_sum, ENNReal.ofNNReal_finsetSum]
  congr 1
  apply sum_congr rfl; intro v _
  rw [← (h v).coe_dist_eq_edist]; simp

private lemma equilibrium_connected [Nonempty V] (α : ℝ≥0) (s : Profile V) (hs : Stable α s) :
    (network s).Connected := by
  constructor
  intro u v
  let t : Profile V := Function.update s u univ
  have all (x : V) : (network t).Reachable u x := by
    by_cases eq : x = u
    · subst x; exact .refl _
    · exact (show (network t).Adj u x from Or.inl ⟨eq, by simp [t]⟩).reachable
  have finite : playerCost α t u ≠ ⊤ := by rw [finite_cost α t u all]; exact ENNReal.coe_ne_top
  have hn := ne_top_of_le_ne_top finite (hs u univ)
  by_contra h
  apply hn
  have ht : (network s).edist u v = ⊤ := edist_eq_top_of_not_reachable h
  have le : ((network s).edist u v : ℝ≥0∞) ≤ distanceCost (network s) u :=
    single_le_sum (f := fun x => ((network s).edist u x : ℝ≥0∞)) (fun _ _ => zero_le) (mem_univ v)
  have inf : distanceCost (network s) u = ⊤ := top_unique (by simpa [ht] using le)
  simp [playerCost, inf]

-- Buying a single extra link increases the purchase count by at most one. Work in naturals
-- for distances; connectedness makes the conversion from the extended-real costs exact.
private lemma shortcut_budget (α : ℝ≥0) (s : Profile V) (hs : Stable α s)
    (hc : (network s).Connected) (u v : V) (hne : v ≠ u) :
    ∃ H : SimpleGraph V, (network s) ≤ H ∧ H.Adj u v ∧
      ((∑ x, ((network s).dist u x - H.dist u x) : ℕ) : ℝ) ≤ α := by
  let buy := insert (⟨v, hne⟩ : {z : V // z ≠ u}) (s u)
  let t := Function.update s u buy
  have add (x y : V) (h : buys s x y) : buys t x y := by
    obtain ⟨ne, h⟩ := h
    refine ⟨ne, ?_⟩
    by_cases e : x = u
    · subst x; simpa [t, buy] using mem_insert_of_mem (b := (⟨v, hne⟩ : {z : V // z ≠ u})) h
    · simpa [t, Function.update_of_ne e] using h
  have sub : network s ≤ network t := fun _ _ h => h.imp (add _ _) (add _ _)
  have adj : (network t).Adj u v := Or.inl ⟨hne, by simp [t, buy]⟩
  refine ⟨network t, sub, adj, ?_⟩
  have h := hs u buy
  rw [finite_cost α s u (hc.preconnected u),
    finite_cost α t u (fun x => (hc.preconnected u x).mono sub)] at h
  have H := ENNReal.coe_le_coe.mp h
  have hreal : (α : ℝ) * (s u).card + (∑ x, (network s).dist u x : ℕ) ≤
      α.val * (t u).card + (∑ x, (network t).dist u x : ℕ) := by exact_mod_cast H
  have hcard : (t u).card ≤ (s u).card + 1 := by
    simpa [t, buy] using card_insert_le (⟨v, hne⟩ : {z : V // z ≠ u}) (s u)
  have mono (x : V) : (network t).dist u x ≤ (network s).dist u x := by
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u x
    exact (dist_le (w.mapLe sub)).trans_eq (by simpa using hw)
  have balance : (∑ x, ((network s).dist u x - (network t).dist u x)) + ∑ x, (network t).dist u x =
      ∑ x, (network s).dist u x := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => Nat.sub_add_cancel (mono x)
  have hc' : ((t u).card : ℝ) ≤ (s u).card + 1 := by exact_mod_cast hcard
  have hb := congrArg (Nat.cast : ℕ → ℝ) balance
  push_cast only [Nat.cast_add] at hb
  have charge := mul_le_mul_of_nonneg_left hc' α.coe_nonneg
  rw [mul_add, mul_one] at charge
  rw [← hb, ← add_assoc, add_le_add_iff_right] at hreal
  exact (add_le_add_iff_left _).mp (hreal.trans charge)

private lemma odds (k c : ℕ) : ∑ j ∈ range k, (2 * j + 1 + c) = k * (k + c) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

-- Buy a link to the vertex m steps along a geodesic of length D. Account separately for
-- the far half of the prefix and all the vertices strictly after the shortcut endpoint.
private lemma prefix_savings (α : ℝ≥0) (s : Profile V) (hs : Stable α s)
    (hc : (network s).Connected) (u v : V) (m : ℕ) (hm : 2 ≤ m) (hD : m ≤ (network s).dist u v) :
    (((m / 2) * ((m + 1) / 2) + ((network s).dist u v - m) * (m - 1) : ℕ) : ℝ) ≤ α := by
  let G := network s
  let D := G.dist u v
  change m ≤ D at hD
  obtain ⟨p, hlen⟩ := hc.exists_walk_length_eq_dist u v
  change p.length = D at hlen
  have coord (i : ℕ) (hi : i ≤ D) : G.dist u (p.getVert i) = i := by
    have t := dist_le (p.take i)
    have r := dist_le (p.drop i)
    rw [Walk.take_length, min_eq_left (by omega)] at t
    rw [Walk.drop_length, hlen] at r
    have tri : D ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v := hc.dist_triangle
    change G.dist u (p.getVert i) ≤ i at t
    change G.dist (p.getVert i) v ≤ D - i at r
    omega
  have mz := coord m hD
  have ne : p.getVert m ≠ u := by intro e; rw [e, dist_self] at mz; omega
  obtain ⟨H, sub, adj, budget⟩ := shortcut_budget α s hs hc u (p.getVert m) ne
  have hconn := hc.mono sub
  have seg (i j : ℕ) (hij : i ≤ j) : H.dist (p.getVert i) (p.getVert j) ≤ j - i := by
    let w := ((p.drop i).take (j - i)).mapLe sub
    have h := dist_le w
    have hl : w.length ≤ j - i := by simp [w, Walk.take_length]
    simpa [w, Nat.add_sub_cancel' hij] using h.trans hl
  let k := m / 2
  let N := k + (D - m)
  let idx j := m - k + 1 + j
  let vert j := p.getVert (idx j)
  have index (j) (hj : j < N) : idx j ≤ D := by
    dsimp only [idx, N, k] at *; omega
  have inj : Set.InjOn vert (↑(range N) : Set ℕ) := by
    intro i hi j hj e
    have ei := coord (idx i) (index i (mem_range.mp hi))
    have ej := coord (idx j) (index j (mem_range.mp hj))
    change vert i = vert j at e
    change G.dist u (vert i) = idx i at ei
    change G.dist u (vert j) = idx j at ej
    rw [e, ej] at ei; dsimp [idx] at ei; omega
  let reward j := if j < k then 2 * j + 1 + m % 2 else m - 1
  have save (j : ℕ) (hj : j ∈ range N) : reward j ≤ G.dist u (vert j) - H.dist u (vert j) := by
    have old := coord (idx j) (index j (mem_range.mp hj))
    change G.dist u (vert j) = idx j at old
    have via : H.dist u (vert j) ≤ 1 + H.dist (p.getVert m) (vert j) := by
      simpa only [dist_eq_one_iff_adj.mpr adj] using
        (hconn.dist_triangle (u := u) (v := p.getVert m) (w := vert j))
    by_cases h : j < k
    · have le : idx j ≤ m := by dsimp [idx, k] at *; omega
      have cost := seg (idx j) m le
      rw [SimpleGraph.dist_comm] at cost
      change H.dist (p.getVert m) (vert j) ≤ m - idx j at cost
      rw [old]; simp only [reward, ite_eq_left h]; dsimp [idx, k] at *; omega
    · have le : m ≤ idx j := by dsimp [idx, k] at *; omega
      have cost := seg m (idx j) le
      change H.dist (p.getVert m) (vert j) ≤ idx j - m at cost
      rw [old]; simp only [reward, ite_eq_right h]; omega
  have sumle := sum_le_sum_of_injOn (f := reward) (g := fun x => G.dist u x - H.dist u x)
    vert inj (subset_univ _) save (fun _ _ _ => Nat.zero_le _)
  have total : ∑ j ∈ range N, reward j = k * ((m + 1) / 2) + (D - m) * (m - 1) := by
    rw [show N = k + (D - m) from rfl, sum_range_add]
    have first : ∑ j ∈ range k, reward j = k * (k + m % 2) := by
      rw [← odds]; exact sum_congr rfl fun j hj => ite_eq_left (mem_range.mp hj)
    rw [first]; simp [reward, show k + m % 2 = (m + 1) / 2 by dsimp [k]; omega]
  rw [total] at sumle
  refine le_trans ?_ budget
  exact_mod_cast sumle

/-- **One-link deviation bound for distances in an equilibrium network.**
Let finitely many players each buy links to a subset of the other players at finite price
$\alpha\ge 0$ per link. Either endpoint's purchase creates an undirected link. Each player pays
for its own purchases plus the sum of its shortest-path distances, infinite for an unreachable
vertex. If no unilateral change of purchases lowers cost, any two players at distance $d$
satisfy $\lfloor d/2\rfloor\lceil d/2\rceil\le\alpha$, including $d=0$ and $d=1$.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in Nisan et al., *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.3, proof of Theorem 19.5, pp. 490–491, for the distance savings on an even-length path. The product of the two rounded half-distances for arbitrary integer distance and all finite prices, including zero, is proved here. -/
theorem endpoint_shortcut_bound (α : ℝ≥0) (s : Profile V)
    (hs : ∀ (u : V) (t : Strategy V u), playerCost α s u ≤ playerCost α (Function.update s u t) u)
    (u v : V) : let d := (network s).dist u v
      (((d / 2) * ((d + 1) / 2) : ℕ) : ℝ) ≤ α := by
  let _ : Nonempty V := ⟨u⟩
  let d := (network s).dist u v
  by_cases h : 2 ≤ d
  · simpa [d] using prefix_savings α s hs (equilibrium_connected α s hs) u v d h le_rfl
  · have h0 : d / 2 = 0 := by omega
    change (((d / 2) * ((d + 1) / 2) : ℕ) : ℝ) ≤ α
    rw [h0]; simp

/-- **Square-root diameter bound in the local connection game.**
Let a finite nonempty set of players buy links at finite price $\alpha\ge 0$ each. A link is
undirected if bought by either endpoint. Each player pays for its own purchases and its sum of
distances to all vertices, counting unreachable vertices at infinity. Suppose no player can
reduce that cost by changing its own purchase set with all other purchases held fixed. The
network is connected and its diameter $D$ satisfies $D\le\sqrt{4\alpha+1}$. Moreover,
$D\le 2\sqrt{\alpha}$ whenever $\alpha\ge 9/4$.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in Nisan et al., *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.2.1 (connectivity of equilibria) and §19.2.3, Theorem 19.5, pp. 490–491 (the printed diameter bound is $2\sqrt{\alpha}$). The all-price bound $\sqrt{4\alpha+1}$, the sufficient range $\alpha\ge9/4$ for the unrounded bound, and the inclusion of singleton networks are proved here. -/
theorem equilibrium_shortcut_diameter [Nonempty V] (α : ℝ≥0) (s : Profile V)
    (hs : ∀ (u : V) (t : Strategy V u), playerCost α s u ≤ playerCost α (Function.update s u t) u) :
    (network s).Connected ∧ ((network s).diam : ℝ) ≤ Real.sqrt (4 * α + 1) ∧
      ((9 : ℝ) / 4 ≤ α → ((network s).diam : ℝ) ≤ 2 * Real.sqrt α) := by
  have hc := equilibrium_connected α s hs
  obtain ⟨u, v, hv⟩ := (network s).exists_dist_eq_diam
  let d := (network s).diam
  let k := d / 2
  have discrete := endpoint_shortcut_bound α s hs u v
  rw [hv] at discrete
  change (((d / 2) * ((d + 1) / 2) : ℕ) : ℝ) ≤ α at discrete
  have sq : (d : ℝ) ^ 2 ≤ 4 * (α : ℝ) + 1 := by
    by_cases ev : d % 2 = 0
    · have e : d = 2 * k := by dsimp [k]; omega
      have h : (d + 1) / 2 = k := by dsimp [k]; omega
      change ((k * ((d + 1) / 2) : ℕ) : ℝ) ≤ α at discrete
      rw [h, Nat.cast_mul] at discrete
      rw [e, Nat.cast_mul]; norm_num; nlinarith
    · have e : d = 2 * k + 1 := by dsimp [k]; omega
      have h : (d + 1) / 2 = k + 1 := by dsimp [k]; omega
      change ((k * ((d + 1) / 2) : ℕ) : ℝ) ≤ α at discrete
      rw [h, Nat.cast_mul, Nat.cast_add_one] at discrete
      rw [e]; push_cast; nlinarith
  refine ⟨hc, (Real.le_sqrt (by positivity) (by positivity)).mpr sq, fun ha => ?_⟩
  have sq' : (d : ℝ) ^ 2 ≤ 4 * (α : ℝ) := by
    by_cases small : d ≤ 3
    · have h : (d : ℝ) ≤ 3 := by exact_mod_cast small
      nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (d : ℝ)) h]
    · have hk : 2 ≤ k := by dsimp [k]; omega
      have hm : 2 * k ≤ (network s).dist u v := by rw [hv]; change 2 * k ≤ d; dsimp [k]; omega
      have h := prefix_savings α s hs hc u v (2 * k) (by omega) hm
      rw [hv] at h
      change ((((2 * k) / 2) * ((2 * k + 1) / 2) + (d - 2 * k) * (2 * k - 1) : ℕ) : ℝ) ≤ α at h
      rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega] at h
      by_cases ev : d % 2 = 0
      · have e : d = 2 * k := by dsimp [k]; omega
        rw [e, Nat.sub_self, zero_mul, add_zero, Nat.cast_mul] at h
        rw [e]; push_cast; nlinarith
      · have e : d = 2 * k + 1 := by dsimp [k]; omega
        rw [show d - 2 * k = 1 by omega, one_mul, Nat.cast_add, Nat.cast_sub (by omega),
          Nat.cast_mul] at h
        have kr : (2 : ℝ) ≤ k := by exact_mod_cast hk
        rw [e]; push_cast at *; nlinarith
  have hsqrt := Real.sq_sqrt α.coe_nonneg
  change (d : ℝ) ≤ 2 * Real.sqrt (α : ℝ)
  nlinarith [Real.sqrt_nonneg (α : ℝ)]

end MathlibExt.GameTheory.LocalConnection
