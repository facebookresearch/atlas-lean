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
# Balls in the local connection game

A distant player can buy access to the center of a ball. Conversely, its center can buy links
to the ball's vertices to shorten routes to players outside. These two deviations constrain the
same ball from opposite sides. Only unilateral deviations and individual costs are used.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in *Algorithmic Game Theory*, 2007, §19.2.3, proof of Theorem 19.6, pp. 491–492 (the diameter estimate used for a price-of-anarchy theorem). The general-radius inequalities, the simultaneous purchase of ball links, and the explicit finite-price and rounding conventions below are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LocalConnection

open Finset SimpleGraph
open scoped NNReal ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

private abbrev Equilibrium (α : ℝ≥0) (s : Profile V) :=
  ∀ (x : V) (t : Strategy V x), playerCost α s x ≤ playerCost α (Function.update s x t) x

private lemma connected [Nonempty V] (α : ℝ≥0) (s : Profile V) (he : Equilibrium α s) :
    (network s).Connected := by
  constructor; intro x y
  let s' := Function.update s x (univ : Strategy V x)
  have path (v : V) : (network s').Reachable x v := by
    rcases eq_or_ne v x with rfl | hv
    · exact .refl _
    · exact (show (network s').Adj x v from Or.inl ⟨hv, by simp [s']⟩).reachable
  have hc : playerCost α s' x ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp), ENNReal.sum_ne_top.mpr
      (fun v _ => ENat.toENNReal_ne_top.mpr (edist_ne_top_iff_reachable.mpr (path v)))⟩
  have hd : distanceCost (network s) x ≠ ⊤ := ne_top_of_le_ne_top hc
    ((le_add_self : distanceCost (network s) x ≤ playerCost α s x).trans (he x univ))
  exact edist_ne_top_iff_reachable.mp (fun h => hd (ENNReal.sum_eq_top.mpr
    ⟨y, mem_univ _, by simp [h]⟩))

omit [DecidableEq V] in
private lemma real_bill (α : ℝ≥0) (s : Profile V) (x : V) (hc : (network s).Connected) :
    playerCost α s x = ((α * (s x).card + (∑ y, (network s).dist x y : ℕ) : ℝ≥0) : ℝ≥0∞) := by
  simp only [playerCost, distanceCost, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast,
    Nat.cast_sum, ENNReal.ofNNReal_finsetSum]
  congr 1; apply sum_congr rfl; intro y _
  rw [← (hc.preconnected x y).coe_dist_eq_edist]; simp

-- A finite set T of target labels costs at most α|T| extra, even if some are already
-- adjacent or x itself is in T. All old routes remain available after this deviation.
private lemma buy_set (α : ℝ≥0) (s : Profile V) (he : Equilibrium α s) (hc : (network s).Connected)
    (x : V) (T : Finset V) : ∃ H : SimpleGraph V, H.Connected ∧ network s ≤ H ∧
      (∀ y ∈ T, H.dist x y ≤ 1) ∧
      (∑ y, (((network s).dist x y : ℝ) - H.dist x y)) ≤ (α : ℝ) * T.card := by
  let A := T.subtype (· ≠ x)
  let t := Function.update s x (s x ∪ A)
  have keep (i j : V) (h : buys s i j) : buys t i j := by
    obtain ⟨hne, hm⟩ := h
    refine ⟨hne, ?_⟩
    by_cases hi : i = x
    · subst i; simpa only [t, Function.update_self] using mem_union_left A hm
    · simpa [t, Function.update_of_ne hi] using hm
  have sub : network s ≤ network t := fun i j h => h.imp (keep i j) (keep j i)
  have ht := hc.mono sub
  refine ⟨network t, ht, sub, ?_, ?_⟩
  · intro y hy; by_cases eq : y = x
    · subst y; simp
    · have adj : (network t).Adj x y := Or.inl ⟨eq, by
        change (⟨y, eq⟩ : {z : V // z ≠ x}) ∈ t x
        rw [show t x = s x ∪ A by simp [t]]; exact mem_union_right _ (mem_subtype.mpr hy)⟩
      exact (dist_eq_one_iff_adj.mpr adj).le
  · have h := he x (s x ∪ A)
    rw [real_bill α s x hc, real_bill α t x ht] at h
    have h' := ENNReal.coe_le_coe.mp h
    have main : (α : ℝ) * (s x).card + (∑ y, (network s).dist x y : ℕ) ≤
        (α : ℝ) * (t x).card + (∑ y, (network t).dist x y : ℕ) := by exact_mod_cast h'
    have hA : A.card ≤ T.card := by
      dsimp only [A]; rw [card_subtype]; exact card_filter_le ..
    have count : (t x).card ≤ (s x).card + T.card := by
      rw [show t x = s x ∪ A by simp [t]]
      exact (card_union_le ..).trans (Nat.add_le_add_left hA _)
    have ch : (α : ℝ) * (t x).card ≤ α * ((s x).card + (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast count) α.coe_nonneg
    rw [mul_add] at ch
    push_cast only [Nat.cast_sum] at main
    rw [sum_sub_distrib]; linarith only [main, ch]

omit [DecidableEq V] in
private lemma charge {G H : SimpleGraph V} (hc : G.Connected) (sub : G ≤ H) (x : V)
    (S : Finset V) (k : ℕ) (hs : ∀ y ∈ S, H.dist x y + k ≤ G.dist x y) :
    (S.card : ℝ) * k ≤ ∑ y, ((G.dist x y : ℝ) - H.dist x y) := by
  calc
    _ = ∑ _y ∈ S, (k : ℝ) := by simp
    _ ≤ ∑ y ∈ S, ((G.dist x y : ℝ) - H.dist x y) := by
      apply sum_le_sum; intro y hy
      have h := hs y hy; exact_mod_cast (show (k : ℤ) ≤ (G.dist x y : ℤ) - H.dist x y by omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => sub_nonneg.mpr
      (by exact_mod_cast ((Hom.ofLE sub).dist_le (hc.preconnected x y))))

/-- **Two bounds on a distance ball in a local connection equilibrium.**
For a finite set of players with finite link price $\alpha\ge0$, suppose no player can lower its
own purchase bill plus its total distance to all players by changing its purchases alone.
Either endpoint can buy an undirected link; unreachable players are at infinite distance.
Let $u,v$ be any two players at distance $d$ and let $b$ count all players at distance at most
$r$ from $u$, for any natural radius $r$. With $n$ players, one has
$b(d-2r-1)_+\le\alpha$ and $(n-b)(r-1)_+\le\alpha b$, where $z_+=\max(z,0)$.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), *Algorithmic Game Theory*, 2007, §19.2.3, proof of Theorem 19.6, pp. 491–492 (a ball around a diameter endpoint at a particular quarter-radius). The arbitrary endpoints, integer radii, positive-part conventions, and aggregate second inequality via a single player's simultaneous purchases are proved here. -/
theorem equilibrium_ball_bounds (α : ℝ≥0) (s : Profile V)
    (he : ∀ (x : V) (t : Strategy V x), playerCost α s x ≤ playerCost α (Function.update s x t) x)
    (u v : V) (r : ℕ) : let G := network s
      let B := univ.filter fun x => G.dist u x ≤ r
      ((B.card : ℝ) * (G.dist u v - 2 * r - 1 : ℕ) ≤ α) ∧
      (((Fintype.card V - B.card : ℕ) : ℝ) * (r - 1 : ℕ) ≤ (α : ℝ) * B.card) := by
  let _ : Nonempty V := ⟨u⟩
  let G := network s
  let B := univ.filter fun x => G.dist u x ≤ r
  have hc : G.Connected := connected α s he
  change ((B.card : ℝ) * (G.dist u v - 2 * r - 1 : ℕ) ≤ α) ∧ _
  constructor
  · obtain ⟨H, hH, sub, near, cost⟩ := buy_set α s he hc v {u}
    have h := charge hc sub v B (G.dist u v - 2 * r - 1) (by
      intro y hy
      have r1 := (mem_filter.mp hy).2
      have tri : G.dist u v ≤ G.dist u y + G.dist y v := hc.dist_triangle
      rw [SimpleGraph.dist_comm (u := y) (v := v)] at tri
      have tri' : H.dist v y ≤ H.dist v u + H.dist u y := hH.dist_triangle
      have atMost := near u (mem_singleton_self _)
      have hu : H.dist u y ≤ G.dist u y := (Hom.ofLE sub).dist_le (hc.preconnected u y)
      have hv : H.dist v y ≤ G.dist v y := (Hom.ofLE sub).dist_le (hc.preconnected v y)
      change G.dist u y ≤ r at r1; omega)
    exact h.trans (by simpa using cost)
  · obtain ⟨H, hH, sub, near, cost⟩ := buy_set α s he hc u B
    have h := charge hc sub u (univ \ B) (r - 1) (by
      intro y hy
      have hr : r < G.dist u y := by
        by_contra! h; exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
      obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u y
      let w := p.getVert r
      have hprefix := dist_le (p.take r)
      rw [Walk.take_length] at hprefix
      have hw : w ∈ B := mem_filter.mpr ⟨mem_univ _, hprefix.trans (min_le_left ..)⟩
      have ht : H.dist u y ≤ H.dist u w + H.dist w y := hH.dist_triangle
      have rem := dist_le ((p.drop r).mapLe sub)
      rw [Walk.length_mapLe, Walk.drop_length, hp] at rem
      change H.dist w y ≤ G.dist u y - r at rem
      have hx := near w hw
      have mono : H.dist u y ≤ G.dist u y := (Hom.ofLE sub).dist_le (hc.preconnected u y)
      omega)
    rw [card_univ_sdiff] at h; exact h.trans cost

/-- **A neighborhood-growth diameter bound in the local connection game.**
Let $n>0$ players buy undirected links at finite nonnegative price $\alpha$ per purchase.
Each player pays for its own purchases plus its sum of distances to all players (infinite for
unreachable pairs). If no unilateral change can lower cost, the network is connected and its
diameter $d$ satisfies $d\le 4\alpha/\sqrt n+9$, including singleton networks and zero price.

Source: Éva Tardos and Tom Wexler, [*Network Formation Games and the Potential Function Method*](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), in Nisan et al., *Algorithmic Game Theory*, 2007, §19.2.1, p. 488 (equilibria are connected) and §19.2.3, proof of Theorem 19.6, pp. 491–492 (displayed diameter estimate; the numbered theorem concerns price of anarchy). The finite nonnegative-price formulation, the rounded radius and the small-diameter cases are derived here. -/
theorem equilibrium_neighborhood_diameter [Nonempty V] (α : ℝ≥0) (s : Profile V)
    (he : ∀ (x : V) (t : Strategy V x), playerCost α s x ≤ playerCost α (Function.update s x t) x) :
    (network s).Connected ∧ ((network s).diam : ℝ) ≤ 4 * α / Real.sqrt (Fintype.card V) + 9 := by
  have hc := connected α s he
  refine ⟨hc, ?_⟩
  let d := (network s).diam
  let n := Fintype.card V
  let r := (d - 1) / 4
  let R := r - 1
  obtain ⟨u, v, hd⟩ := (network s).exists_dist_eq_diam
  let B := univ.filter fun x => (network s).dist u x ≤ r
  have hu : u ∈ B := mem_filter.mpr ⟨mem_univ _, by simp⟩
  have hsize : 1 ≤ B.card := card_pos.mpr ⟨u, hu⟩
  have hn : 0 < n := Fintype.card_pos
  have sn := Real.sqrt_pos.mpr (show (0 : ℝ) < n by exact_mod_cast hn)
  have bounds := equilibrium_ball_bounds α s he u v r
  change ((B.card : ℝ) * ((network s).dist u v - 2 * r - 1 : ℕ) ≤ α) ∧
    (((n - B.card : ℕ) : ℝ) * R ≤ (α : ℝ) * B.card) at bounds
  rw [hd] at bounds
  change (d : ℝ) ≤ 4 * α / Real.sqrt n + 9
  by_cases small : d ≤ 9
  · have h : (d : ℝ) ≤ 9 := by exact_mod_cast small
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) α.coe_nonneg) sn.le]
  have hr : 2 * R ≤ d - 2 * r - 1 := by dsimp [R, r]; omega
  have hD : d ≤ 4 * R + 9 := by dsimp [R, r]; omega
  have cap : (B.card : ℝ) * (2 * (R : ℝ)) ≤ α := by
    apply le_trans _ bounds.1
    gcongr; exact_mod_cast hr
  have rα : (R : ℝ) ≤ α := by
    have bb : (1 : ℝ) ≤ B.card := by exact_mod_cast hsize
    nlinarith [mul_le_mul_of_nonneg_right bb (show (0 : ℝ) ≤ R by positivity)]
  have hl := bounds.2
  rw [Nat.cast_sub (card_le_univ _)] at hl
  have lhs : (n : ℝ) * R ≤ 2 * (α : ℝ) * B.card := by
    nlinarith [mul_le_mul_of_nonneg_right rα (show (0 : ℝ) ≤ B.card by positivity)]
  have hsq : (n : ℝ) * R ^ 2 ≤ (α : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right lhs (show (0 : ℝ) ≤ R by positivity),
      mul_le_mul_of_nonneg_left cap α.coe_nonneg]
  have root : Real.sqrt n * R ≤ (α : ℝ) := by
    have e := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    nlinarith [show (Real.sqrt n * (R : ℝ)) ^ 2 = (n : ℝ) * R ^ 2 by rw [mul_pow, e]]
  have hr' : (R : ℝ) ≤ α / Real.sqrt n := (le_div_iff₀ sn).mpr (by simpa [mul_comm] using root)
  have hD' : (d : ℝ) ≤ 4 * (R : ℝ) + 9 := by exact_mod_cast hD
  linarith [show 4 * (α / Real.sqrt n) = 4 * α / Real.sqrt n by ring]

end MathlibExt.GameTheory.LocalConnection
