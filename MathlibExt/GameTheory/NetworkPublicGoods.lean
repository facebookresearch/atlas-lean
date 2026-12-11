/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Domination
public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Public goods games on networks

Players are the vertices of a finite simple graph `G`. Player `k` exerts an effort `x k ≥ 0`,
benefits from the effort `𝓔_k(x) = x k + ∑_{j ∼ k} x j` of its closed neighbourhood through a
benefit function `b`, and pays `c` per unit of its own effort: its payoff is
`b (𝓔_k(x)) - c x k` (`game`, a `StrategicGame` with strategies in `ℝ≥0`).

When `b` is strictly concave on `[0, ∞)` and the unilateral effort `e` maximizes `b t - c t` over
`t ≥ 0`, the Nash equilibria are exactly the solutions of the linear complementarity conditions
`𝓔_k(x) ≥ e` and `x k = 0 ∨ 𝓔_k(x) = e` (`isNash_game_iff`, `IsComplementary`). A profile in which
the players of a set `S` exert `e` and all others free-ride (`specializedProfile`) solves them for
`e > 0` exactly when `S` is an independent dominating set (`SimpleGraph.IsIndepDominating`)
(`isComplementary_specializedProfile_iff`).

## Main results

* `IsComplementary.aggregateEffort_le`, `isGreatest_aggregateEffort`: the largest aggregate effort
  of an equilibrium is `α(G) e`, attained by a maximum independent set.
* `isLeast_aggregateEffort`: the smallest aggregate effort is `m(G) e` for the graph constant
  `m(G) = minAggregateEffort G`.
* `IsComplementary.aggregateEffort_eq_of_isDistributed`: distributed equilibria (all efforts
  positive) attain the smallest aggregate effort.
* `isLeast_aggregateBenefit`: for increasing `b`, the smallest aggregate benefit of an equilibrium
  is `n b(e)` when some equilibrium has every closed-neighbourhood effort equal to `e`
  (`IsTight`), in particular when a distributed equilibrium exists.

## References

* Y. Bramoullé and R. Kranton, "Public goods in networks", Journal of Economic Theory 135
  (2007), 478–494.
* P. Pandit and A. A. Kulkarni, "Refinement of the equilibrium of public goods games over
  networks: Efficiency and effort of specialized equilibria", Journal of Mathematical Economics 79
  (2018), 125–139.
* S. Pathak and A. A. Kulkarni, "A Scalable Bayesian Persuasion Framework for Epidemic Containment
  on Heterogeneous Networks", arXiv:2207.11578 (2022), Section 2.1, Lemma 1 and Appendix A.1.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace MathlibExt.GameTheory.NetworkPublicGoods

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Closed-neighbourhood effort.** For a profile `x : V → ℝ≥0` of efforts on the vertices of
`G`, the effort in the closed neighbourhood of `k` is `𝓔_k(x) = x k + ∑_{j ∼ k} x j`.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (the collective
neighbourhood effort `𝓔_k(x) := x_k + ∑_{j ∈ N_k} x_j`). -/
def closedEffort (x : V → ℝ≥0) (k : V) : ℝ :=
  (x k : ℝ) + ∑ j ∈ G.neighborFinset k, (x j : ℝ)

/-- **Public goods game on a network.** The strategic game on the vertices of `G` in which
player `k` chooses an effort `x k ≥ 0` and receives the payoff `b (𝓔_k(x)) - c x k`: the benefit of
the effort of its closed neighbourhood minus the cost of its own effort at marginal cost `c`.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1, Eq. (1)
(`U_k(x) = b(𝓔_k(x)) - c · x_k`). -/
noncomputable def game [DecidableEq V] (b : ℝ → ℝ) (c : ℝ) : StrategicGame V (fun _ => ℝ≥0) where
  payoff k x := b (closedEffort G x k) - c * x k
  strategy_nonempty _ := ⟨0⟩

/-- **Equilibrium conditions of the public goods game.** A profile `x` solves the linear
complementarity conditions for the unilateral effort `e` when every closed-neighbourhood effort is
at least `e`, and every player with positive effort has closed-neighbourhood effort exactly `e`;
this is the per-player form of `(A + I) x ≥ e 𝟙` and `xᵀ ((A + I) x - e 𝟙) = 0` for the adjacency
matrix `A` of `G`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1, Eq. (12)
(`x* ≥ 0`, `(A_G + I_n) x* ≥ v*`, `(x*)ᵀ ((A_G + I_n) x* - v*) = 0`). -/
def IsComplementary (e : ℝ≥0) (x : V → ℝ≥0) : Prop :=
  ∀ k, (e : ℝ) ≤ closedEffort G x k ∧ (x k = 0 ∨ closedEffort G x k = e)

/-- **Tight profile.** A profile `x` is tight at `e` when every closed-neighbourhood effort equals
`e`, that is, `(A + I) x = e 𝟙`: every constraint of `IsComplementary` holds with equality.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1, proof of Lemma 2
(in a distributed equilibrium `𝓔_k(x) = e*` for every `k`). -/
def IsTight (e : ℝ≥0) (x : V → ℝ≥0) : Prop :=
  ∀ k, closedEffort G x k = e

/-- **Distributed profile.** A profile is distributed when every player exerts a positive effort.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (a distributed
equilibrium has `x_k > 0` for every `k ∈ V`). -/
def IsDistributed (x : V → ℝ≥0) : Prop :=
  ∀ k, x k ≠ 0

/-- **Specialized profile.** The players of `S` exert the effort `e` and all other players
free-ride with effort `0`.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (a specialized
equilibrium has `x_k ∈ {0, e*}` for every `k ∈ V`). -/
def specializedProfile [DecidableEq V] (e : ℝ≥0) (S : Finset V) : V → ℝ≥0 :=
  fun k => if k ∈ S then e else 0

/-- **Aggregate effort.** The total effort `∑_k x k` of a profile.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (the aggregate effort
`∑_{k ∈ V} x_k`). -/
def aggregateEffort (x : V → ℝ≥0) : ℝ :=
  ∑ k, (x k : ℝ)

/-- **Aggregate benefit.** The total benefit `∑_k b (𝓔_k(x))` of a profile.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1, Eq. (13) and
Lemma 2 (`B(x) := ∑_{k ∈ V} b(x_k + ∑_{j ∈ N_k} x_j)`). -/
def aggregateBenefit (b : ℝ → ℝ) (x : V → ℝ≥0) : ℝ :=
  ∑ k, b (closedEffort G x k)

/-- **Graph constant of the smallest aggregate effort.** The infimum `m(G)` of the aggregate
efforts of the solutions of the equilibrium conditions for the unilateral effort `1`; by
`isLeast_aggregateEffort` the smallest aggregate effort for the unilateral effort `e` is
`m(G) e`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 1, part 2 (the minimum
aggregate effort `m(G) · 𝔼[e*]` for a constant `m(G)` depending only on `G`). -/
noncomputable def minAggregateEffort : ℝ :=
  sInf (aggregateEffort '' {x : V → ℝ≥0 | IsComplementary G 1 x})

variable {G}

/-- **Own effort is at most the closed-neighbourhood effort.** For every profile `x` and player
`k`, `x k ≤ 𝓔_k(x)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (the definition of
`𝓔_k(x)` as `x_k` plus the nonnegative efforts of the neighbours). -/
theorem le_closedEffort (x : V → ℝ≥0) (k : V) : (x k : ℝ) ≤ closedEffort G x k := by
  unfold closedEffort
  have : 0 ≤ ∑ j ∈ G.neighborFinset k, (x j : ℝ) := Finset.sum_nonneg fun j _ => (x j).2
  linarith

/-- **Unilateral deviation.** If player `k` changes its effort to `t`, its closed-neighbourhood
effort becomes `t + ∑_{j ∼ k} x j`.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (the best response
given the neighbourhood effort `∑_{j ∈ N_k} x_j`). -/
theorem closedEffort_update [DecidableEq V] (x : V → ℝ≥0) (k : V) (t : ℝ≥0) :
    closedEffort G (Function.update x k t) k = t + ∑ j ∈ G.neighborFinset k, (x j : ℝ) := by
  unfold closedEffort
  rw [Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≠ k := by
    rintro rfl
    exact G.irrefl ((G.mem_neighborFinset _ _).1 hj)
  rw [Function.update_of_ne hjk]

/-- **Closed-neighbourhood effort as a sum over all players.** `𝓔_i(x)` is the sum of `x k` over
the players `k` equal or adjacent to `i`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1 (the vector
`(A_G + I_n) x` of closed-neighbourhood efforts). -/
theorem closedEffort_eq_sum_ite [DecidableEq V] (x : V → ℝ≥0) (i : V) :
    closedEffort G x i = ∑ k, if k = i ∨ G.Adj i k then (x k : ℝ) else 0 := by
  have hsplit : ∀ k, (if k = i ∨ G.Adj i k then (x k : ℝ) else 0) =
      (if k = i then (x k : ℝ) else 0) + (if G.Adj i k then (x k : ℝ) else 0) := by
    intro k
    by_cases h1 : k = i
    · subst h1
      simp
    · simp [h1]
  rw [Finset.sum_congr rfl (fun k _ => hsplit k), Finset.sum_add_distrib]
  unfold closedEffort
  congr 1
  · simp
  · rw [← Finset.sum_filter]
    congr 1
    ext j
    simp

/-- **Symmetry of the closed-neighbourhood pairing.** For profiles `x` and `y`,
`∑_k y k 𝓔_k(x) = ∑_k x k 𝓔_k(y)`, because `A + I` is symmetric.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1 (the symmetric matrix
`A_G + I_n` of the equilibrium conditions). -/
theorem sum_mul_closedEffort_comm (x y : V → ℝ≥0) :
    ∑ k, (y k : ℝ) * closedEffort G x k = ∑ k, (x k : ℝ) * closedEffort G y k := by
  classical
  simp only [closedEffort_eq_sum_ite, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j = k ∨ G.Adj k j
  · have h' : k = j ∨ G.Adj j k := h.imp Eq.symm fun h => h.symm
    simp only [h, h', ite_true, mul_comm]
  · have h' : ¬ (k = j ∨ G.Adj j k) := fun h' => h (h'.imp Eq.symm fun h => h.symm)
    simp only [h, h', ite_false, mul_zero]

/-- The cost-adjusted benefit `b t - c t` is strictly decreasing to the right of its maximizer. -/
private lemma lt_of_isMax {h : ℝ → ℝ} (hh : StrictConcaveOn ℝ (Set.Ici 0) h) {e : ℝ}
    (he : 0 ≤ e) (hmax : ∀ t, 0 ≤ t → h t ≤ h e) {u z : ℝ} (heu : e ≤ u) (huz : u < z) :
    h z < h u := by
  have h0z : (0 : ℝ) ≤ z := by linarith
  rcases heu.lt_or_eq with heu | heq
  · have hze : 0 < z - e := by linarith
    have ha : 0 < (z - u) / (z - e) := div_pos (by linarith) hze
    have hb : 0 < (u - e) / (z - e) := div_pos (by linarith) hze
    have hab : (z - u) / (z - e) + (u - e) / (z - e) = 1 := by
      field_simp
      ring
    have hcomb : (z - u) / (z - e) * e + (u - e) / (z - e) * z = u := by
      field_simp
      ring
    have key := hh.2 (Set.mem_Ici.2 he) (Set.mem_Ici.2 h0z) (by linarith : e ≠ z) ha hb hab
    simp only [smul_eq_mul] at key
    rw [hcomb] at key
    have hez := hmax z h0z
    have h1 : (z - u) / (z - e) * h z ≤ (z - u) / (z - e) * h e :=
      mul_le_mul_of_nonneg_left hez ha.le
    have h2 : h z = (z - u) / (z - e) * h z + (u - e) / (z - e) * h z := by
      rw [← add_mul, hab, one_mul]
    linarith
  · subst heq
    have key := hh.2 (Set.mem_Ici.2 he) (Set.mem_Ici.2 h0z) (ne_of_lt huz)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at key
    have hm := hmax (1 / 2 * e + 1 / 2 * z) (by positivity)
    linarith

/-- Best responses of the one-dimensional problem behind the public goods game. -/
private lemma bestResponse_iff {h : ℝ → ℝ} (hh : StrictConcaveOn ℝ (Set.Ici 0) h) {e : ℝ}
    (he : 0 ≤ e) (hmax : ∀ t, 0 ≤ t → h t ≤ h e) {y s : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s) :
    (∀ u, y ≤ u → h u ≤ h (s + y)) ↔ e ≤ s + y ∧ (s = 0 ∨ s + y = e) := by
  constructor
  · intro H
    have hi : e ≤ s + y := by
      by_contra hlt
      push Not at hlt
      have h1 := H e (by linarith)
      have h2 := hmax (s + y) (by linarith)
      have key := hh.2 (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ s + y)) (Set.mem_Ici.2 he)
        (ne_of_lt hlt) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at key
      have h3 := H (1 / 2 * (s + y) + 1 / 2 * e) (by linarith)
      linarith
    refine ⟨hi, ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨hs0, hze⟩ := hne
    have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hlt : e < s + y := lt_of_le_of_ne hi (Ne.symm hze)
    have hu1 : e ≤ max y e := le_max_right _ _
    have hu2 : max y e < s + y := max_lt (by linarith) hlt
    have := lt_of_isMax hh he hmax hu1 hu2
    have := H (max y e) (le_max_left _ _)
    linarith
  · rintro ⟨hez, hcase⟩ u hu
    rcases hcase with hs0 | hze
    · subst hs0
      rw [zero_add] at hez ⊢
      rcases hu.lt_or_eq with hlt | heq
      · exact (lt_of_isMax hh he hmax hez hlt).le
      · rw [heq]
    · rw [hze]
      exact hmax u (by linarith)

/-- **Nash equilibria of the public goods game.** Let `b` be strictly concave on `[0, ∞)` and let
the unilateral effort `e ≥ 0` maximize `b t - c t` over `t ≥ 0`. Then a profile is a Nash
equilibrium of `game G b c` if and only if it satisfies the equilibrium conditions
`IsComplementary G e`: every closed-neighbourhood effort is at least `e`, with equality for every
player who exerts positive effort.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (the best response
`x_k = e* - ∑_{j ∈ N_k} x_j` when `∑_{j ∈ N_k} x_j ≤ e*`, and `x_k = 0` otherwise) and Appendix A.1,
Eq. (12). -/
theorem isNash_game_iff [DecidableEq V] {b : ℝ → ℝ} {c : ℝ} {e : ℝ≥0}
    (hb : StrictConcaveOn ℝ (Set.Ici 0) b)
    (hmax : ∀ t, 0 ≤ t → b t - c * t ≤ b e - c * e) (x : V → ℝ≥0) :
    (game G b c).IsNash x ↔ IsComplementary G e x := by
  have hh : StrictConcaveOn ℝ (Set.Ici 0) (fun t => b t - c * t) := by
    refine ⟨convex_Ici 0, fun u hu v hv huv a a' ha ha' haa => ?_⟩
    have key := hb.2 hu hv huv ha ha' haa
    simp only [smul_eq_mul] at key ⊢
    nlinarith [key]
  rw [StrategicGame.isNash_iff_update_le]
  refine forall_congr' fun k => ?_
  obtain ⟨y, hy⟩ : ∃ y, ∑ j ∈ G.neighborFinset k, (x j : ℝ) = y := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ Finset.sum_nonneg fun j _ => (x j).2
  have key := bestResponse_iff hh e.coe_nonneg hmax hy0 (x k).coe_nonneg
  have hpay : ∀ t : ℝ≥0, (game G b c).payoff k (Function.update x k t) =
      b ((t : ℝ) + y) - c * t := by
    intro t
    change b (closedEffort G (Function.update x k t) k) -
      c * ((Function.update x k t k : ℝ≥0) : ℝ) = _
    rw [closedEffort_update, Function.update_self, hy]
  have hpay0 : (game G b c).payoff k x = b ((x k : ℝ) + y) - c * x k := by
    change b (closedEffort G x k) - c * (x k : ℝ) = _
    rw [closedEffort, hy]
  have hE : closedEffort G x k = (x k : ℝ) + y := by rw [closedEffort, hy]
  have hz : (x k = 0) ↔ ((x k : ℝ) = 0) :=
    ⟨fun h => by simp [h], fun h => by exact_mod_cast h⟩
  rw [hE, hz]
  refine Iff.trans ?_ key
  constructor
  · intro H u hu
    let t : ℝ≥0 := ⟨u - y, sub_nonneg.2 hu⟩
    have htc : (t : ℝ) = u - y := rfl
    have h1 := (hpay t).symm.trans_le ((H t).trans_eq hpay0)
    rw [htc, sub_add_cancel] at h1
    linarith
  · intro H t
    have h1 := H ((t : ℝ) + y) (by linarith [t.coe_nonneg])
    beta_reduce at h1
    have h2 : b ((t : ℝ) + y) - c * t ≤ b ((x k : ℝ) + y) - c * x k := by linarith
    exact (hpay t).trans_le (h2.trans_eq hpay0.symm)

/-- **Closed-neighbourhood effort of a specialized profile.** In `specializedProfile e S`, the
closed-neighbourhood effort of `k` is `e` if `k ∈ S`, plus `e` times the number of neighbours of
`k` in `S`.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (the neighbourhood
efforts of a specialized equilibrium). -/
theorem closedEffort_specializedProfile [DecidableEq V] (e : ℝ≥0) (S : Finset V) (k : V) :
    closedEffort G (specializedProfile e S) k =
      (if k ∈ S then (e : ℝ) else 0) + e * #(G.neighborFinset k ∩ S) := by
  unfold closedEffort specializedProfile
  have hc : ∀ j, ((if j ∈ S then e else 0 : ℝ≥0) : ℝ) = if j ∈ S then (e : ℝ) else 0 := by
    intro j
    split_ifs <;> simp
  simp only [hc]
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Specialized equilibria from independent dominating sets.** If `S` is an independent
dominating set of `G`, the specialized profile in which `S` exerts the
unilateral effort `e` satisfies the equilibrium conditions.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (every maximal
independent set gives a specialized equilibrium). -/
theorem isComplementary_specializedProfile [DecidableEq V] {e : ℝ≥0} {S : Finset V}
    (hS : G.IsIndepDominating ↑S) : IsComplementary G e (specializedProfile e S) := by
  intro k
  rw [closedEffort_specializedProfile]
  by_cases hk : k ∈ S
  · have hempty : G.neighborFinset k ∩ S = ∅ := by
      ext j
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
        iff_false, not_and]
      intro hadj hj
      exact hS.1 (Finset.mem_coe.2 hk) (Finset.mem_coe.2 hj) (G.ne_of_adj hadj) hadj
    simp [hk, hempty]
  · obtain ⟨u, hu, hadj⟩ := (hS.2 k).resolve_left (by simpa using hk)
    have hcard : 1 ≤ #(G.neighborFinset k ∩ S) :=
      Finset.card_pos.2 ⟨u, Finset.mem_inter.2 ⟨(G.mem_neighborFinset _ _).2 hadj.symm, hu⟩⟩
    simp only [hk, ite_false, zero_add]
    refine ⟨?_, Or.inl (by simp [specializedProfile, hk])⟩
    have : (1 : ℝ) ≤ #(G.neighborFinset k ∩ S) := by exact_mod_cast hcard
    nlinarith [e.2]

/-- **Specialized equilibria are maximal independent sets.** For a positive unilateral effort `e`,
the specialized profile in which the players of `S` exert `e` and the others free-ride satisfies
the equilibrium conditions if and only if `S` is an independent dominating set of `G`.

Source: Y. Bramoullé and R. Kranton, "Public goods in networks", J. Econ. Theory 135 (2007),
478–494; S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 2.1 (specialized
equilibria correspond to maximal independent sets). -/
theorem isComplementary_specializedProfile_iff [DecidableEq V] {e : ℝ≥0} (he : 0 < e)
    {S : Finset V} :
    IsComplementary G e (specializedProfile e S) ↔ G.IsIndepDominating ↑S := by
  refine ⟨fun h => ⟨?_, ?_⟩, isComplementary_specializedProfile⟩
  · intro v hv w hw hvw hadj
    have hv' : v ∈ S := Finset.mem_coe.1 hv
    have hw' : w ∈ S := Finset.mem_coe.1 hw
    have hx : specializedProfile e S v ≠ 0 := by simp [specializedProfile, hv', he.ne']
    have hE := (h v).2.resolve_left hx
    rw [closedEffort_specializedProfile] at hE
    simp only [hv', ite_true] at hE
    have hcard : 1 ≤ #(G.neighborFinset v ∩ S) :=
      Finset.card_pos.2 ⟨w, Finset.mem_inter.2 ⟨(G.mem_neighborFinset _ _).2 hadj, hw'⟩⟩
    have : (1 : ℝ) ≤ #(G.neighborFinset v ∩ S) := by exact_mod_cast hcard
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    nlinarith
  · intro v
    by_cases hv : v ∈ S
    · exact Or.inl (Finset.mem_coe.2 hv)
    · right
      have hE := (h v).1
      rw [closedEffort_specializedProfile] at hE
      simp only [hv, ite_false, zero_add] at hE
      have he' : (0 : ℝ) < e := by exact_mod_cast he
      have hpos : 0 < #(G.neighborFinset v ∩ S) := by
        have : (0 : ℝ) < #(G.neighborFinset v ∩ S) := by nlinarith
        exact_mod_cast this
      obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      exact ⟨u, Finset.mem_coe.2 hu.2, hu.1.symm⟩

/-- **Aggregate effort of a specialized profile.** The specialized profile of `S` has aggregate
effort `|S| e`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Section 4.1, after Lemma 1 (the
aggregate effort `α(G) · e*` of the specialized equilibrium of a maximum independent set). -/
theorem aggregateEffort_specializedProfile [DecidableEq V] (e : ℝ≥0) (S : Finset V) :
    aggregateEffort (specializedProfile e S) = #S * e := by
  unfold aggregateEffort specializedProfile
  have hc : ∀ j, ((if j ∈ S then e else 0 : ℝ≥0) : ℝ) = if j ∈ S then (e : ℝ) else 0 := by
    intro j
    split_ifs <;> simp
  simp only [hc]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

omit [Fintype V] [DecidableRel G.Adj] in
/-- A maximum independent set is an independent dominating set. -/
private lemma isIndepDominating_of_isMaximumIndepSet [Finite V] {S : Finset V}
    (hS : G.IsMaximumIndepSet S) : G.IsIndepDominating ↑S := by
  refine ⟨hS.isIndepSet, fun v => ?_⟩
  by_cases hv : v ∈ S
  · exact Or.inl (by simpa using hv)
  · right
    by_contra h
    have h' : ∀ u ∈ (↑S : Set V), ¬ G.Adj u v := fun u hu hadj => h ⟨u, hu, hadj⟩
    have hind : G.IsIndepSet (insert v (↑S : Set V)) := by
      intro x hx y hy hxy hadj
      rw [Set.mem_insert_iff] at hx hy
      rcases hx with rfl | hx
      · rcases hy with rfl | hy
        · exact hxy rfl
        · exact h' y hy hadj.symm
      · rcases hy with rfl | hy
        · exact h' x hx hadj
        · exact hS.isIndepSet hx hy hxy hadj
    have hsub : insert v (↑S : Set V) ⊆ (↑S : Set V) :=
      (hS.isMaximalIndepSet S).2 hind (Set.subset_insert v ↑S)
    exact hv (by simpa using hsub (Set.mem_insert v ↑S))

/-- **Largest aggregate effort of an equilibrium.** Every solution of the equilibrium conditions
for the unilateral effort `e` has aggregate effort at most `α(G) e`, where `α(G)` is the
independence number of `G`.

The proof picks a maximal independent subset `I` of the support of `x`: every player with positive
effort is in `I` or adjacent to `I`, so the aggregate effort is at most the sum of the
closed-neighbourhood efforts of the players of `I`, each equal to `e`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Lemma 1, part 1 (citing Pandit and
Kulkarni (2018), Theorem 3(a), here with unit weights) and Theorem 1, part 1. -/
theorem IsComplementary.aggregateEffort_le {e : ℝ≥0} {x : V → ℝ≥0}
    (hx : IsComplementary G e x) : aggregateEffort x ≤ G.indepNum * e := by
  classical
  set T := Finset.univ.filter (fun k => x k ≠ 0) with hT
  obtain ⟨I, hI, hImax⟩ := Finset.exists_max_image
    ((T.powerset).filter (fun I : Finset V => G.IsIndepSet (↑I : Set V))) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hI
  obtain ⟨hIT, hIind⟩ := hI
  have hdom : ∀ k ∈ T, ∃ i ∈ I, k = i ∨ G.Adj i k := by
    intro k hk
    by_contra hcon
    push Not at hcon
    have hkI : k ∉ I := fun hk' => (hcon k hk').1 rfl
    have hind : G.IsIndepSet (↑(insert k I) : Set V) := by
      rw [Finset.coe_insert]
      intro a ha b hb hab hadj
      rw [Set.mem_insert_iff] at ha hb
      rcases ha with rfl | ha
      · rcases hb with rfl | hb
        · exact hab rfl
        · exact (hcon b hb).2 hadj.symm
      · rcases hb with rfl | hb
        · exact (hcon a ha).2 hadj
        · exact hIind ha hb hab hadj
    have hle := hImax (insert k I) (by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hk hIT, hind⟩)
    rw [Finset.card_insert_of_notMem hkI] at hle
    omega
  have hsupp : aggregateEffort x = ∑ k ∈ T, (x k : ℝ) := by
    unfold aggregateEffort
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      simp [h]
  have hnn : ∀ i k, 0 ≤ (if k = i ∨ G.Adj i k then (x k : ℝ) else 0) := by
    intro i k
    split_ifs
    · exact (x k).2
    · exact le_refl 0
  calc aggregateEffort x = ∑ k ∈ T, (x k : ℝ) := hsupp
    _ ≤ ∑ k ∈ T, ∑ i ∈ I, (if k = i ∨ G.Adj i k then (x k : ℝ) else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨i, hi, hki⟩ := hdom k hk
        have := Finset.single_le_sum (f := fun i => if k = i ∨ G.Adj i k then (x k : ℝ) else 0)
          (fun i _ => hnn i k) hi
        simpa [hki] using this
    _ = ∑ i ∈ I, ∑ k ∈ T, (if k = i ∨ G.Adj i k then (x k : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ i ∈ I, closedEffort G x i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [closedEffort_eq_sum_ite]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          (fun k _ _ => hnn i k)
    _ = ∑ _i ∈ I, (e : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiT := hIT hi
        rw [hT, Finset.mem_filter] at hiT
        exact (hx i).2.resolve_left hiT.2
    _ = #I * e := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ G.indepNum * e := by
        have : (#I : ℝ) ≤ G.indepNum := by
          exact_mod_cast SimpleGraph.IsIndepSet.card_le_indepNum hIind
        exact mul_le_mul_of_nonneg_right this e.2

/-- **The largest aggregate effort is `α(G) e`.** Among the solutions of the equilibrium conditions
for the unilateral effort `e`, the largest aggregate effort is `α(G) e`, and the specialized
profile of any maximum independent set attains it.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Lemma 1, part 1 (citing Pandit and
Kulkarni (2018), Theorem 3(a), with unit weights) and Theorem 1, part 1. -/
theorem isGreatest_aggregateEffort [DecidableEq V] (e : ℝ≥0) {S : Finset V}
    (hS : G.IsMaximumIndepSet S) :
    IsComplementary G e (specializedProfile e S) ∧
      aggregateEffort (specializedProfile e S) = G.indepNum * e ∧
      IsGreatest (aggregateEffort '' {x | IsComplementary G e x}) (G.indepNum * e) := by
  have h1 := isComplementary_specializedProfile (e := e) (isIndepDominating_of_isMaximumIndepSet hS)
  have h2 : aggregateEffort (specializedProfile e S) = G.indepNum * e := by
    rw [aggregateEffort_specializedProfile, SimpleGraph.maximumIndepSet_card_eq_indepNum S hS]
  exact ⟨h1, h2, ⟨⟨_, h1, h2⟩, by rintro _ ⟨x, hx, rfl⟩; exact hx.aggregateEffort_le⟩⟩

/-- **Positive efforts meet the unilateral effort.** In a solution of the equilibrium conditions,
every player with positive effort has closed-neighbourhood effort exactly `e`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1, Eq. (12) and the proof
of Lemma 2. -/
theorem IsComplementary.closedEffort_eq {e : ℝ≥0} {x : V → ℝ≥0} (hx : IsComplementary G e x)
    {k : V} (hk : x k ≠ 0) : closedEffort G x k = e :=
  (hx k).2.resolve_left hk

/-- **Distributed equilibria are tight.** A distributed solution of the equilibrium conditions has
every closed-neighbourhood effort equal to `e`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1, proof of Lemma 2
(in a distributed equilibrium `𝓔_k(x) = e*` for every `k`). -/
theorem IsComplementary.isTight {e : ℝ≥0} {x : V → ℝ≥0} (hx : IsComplementary G e x)
    (hd : IsDistributed x) : IsTight G e x :=
  fun k => hx.closedEffort_eq (hd k)

/-- **Tight profiles are equilibria.** A tight profile satisfies the equilibrium conditions.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1, Eq. (12). -/
theorem IsTight.isComplementary {e : ℝ≥0} {x : V → ℝ≥0} (hx : IsTight G e x) :
    IsComplementary G e x :=
  fun k => ⟨(hx k).ge, Or.inr (hx k)⟩

/-- **Scaling of closed-neighbourhood efforts.** `𝓔_k(a • x) = a 𝓔_k(x)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1 (the linear map
`x ↦ (A_G + I_n) x`). -/
theorem closedEffort_smul (a : ℝ≥0) (x : V → ℝ≥0) (k : V) :
    closedEffort G (a • x) k = a * closedEffort G x k := by
  simp [closedEffort, Finset.mul_sum, mul_add]

/-- **Scaling of the equilibrium conditions.** For `a ≠ 0`, `a • x` solves the equilibrium
conditions for `a e` exactly when `x` solves them for `e`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.2, proof of Theorem 1,
part 2 (the equilibrium efforts are proportional to `e*`). -/
theorem isComplementary_smul {a e : ℝ≥0} (ha : a ≠ 0) {x : V → ℝ≥0} :
    IsComplementary G (a * e) (a • x) ↔ IsComplementary G e x := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast pos_iff_ne_zero.2 ha
  refine forall_congr' fun k => ?_
  rw [closedEffort_smul, NNReal.coe_mul, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right ha, mul_le_mul_iff_right₀ ha', mul_right_inj' ha'.ne']

/-- **Scaling of tight profiles.** If `x` is tight at `e`, then `a • x` is tight at `a e`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.2, proof of Theorem 1,
part 2 (`x* = (A_G + I_n)⁻¹ e*` is proportional to `e*`). -/
theorem IsTight.smul {e : ℝ≥0} {x : V → ℝ≥0} (hx : IsTight G e x) (a : ℝ≥0) :
    IsTight G (a * e) (a • x) := by
  intro k
  rw [closedEffort_smul, hx k, NNReal.coe_mul]

/-- **Scaling of the aggregate effort.** `∑_k (a • x) k = a ∑_k x k`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.2, proof of Theorem 1,
part 2 (the aggregate effort `e* ∑_k ∑_j m_{kj}`). -/
theorem aggregateEffort_smul (a : ℝ≥0) (x : V → ℝ≥0) :
    aggregateEffort (a • x) = a * aggregateEffort x := by
  simp [aggregateEffort, Finset.mul_sum]

/-- **Zero unilateral effort.** For the unilateral effort `0`, the only solution of the equilibrium
conditions is the zero profile.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1, Eq. (12) with
`v* = 0`. -/
theorem IsComplementary.eq_zero {x : V → ℝ≥0} (hx : IsComplementary G 0 x) : x = 0 := by
  funext k
  by_contra hk
  have hE := hx.closedEffort_eq hk
  have hle := le_closedEffort (G := G) x k
  rw [hE] at hle
  have : (0 : ℝ) < x k := by
    have := pos_iff_ne_zero.2 hk
    exact_mod_cast this
  rw [NNReal.coe_zero] at hle
  exact absurd hle (not_le.2 this)

/-- **The equilibrium profiles form a compact set.** For every unilateral effort `e`, the
solutions of the equilibrium conditions form a compact subset of `V → ℝ≥0`: they are cut out by
closed conditions, and every effort lies in `[0, e]`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Appendix A.1, Eq. (12) (the
equilibria as the solutions of a linear complementarity problem). -/
theorem isCompact_setOf_isComplementary (e : ℝ≥0) :
    IsCompact {x : V → ℝ≥0 | IsComplementary G e x} := by
  have hcont : ∀ k, Continuous fun x : V → ℝ≥0 => closedEffort G x k := by
    intro k
    unfold closedEffort
    exact (NNReal.continuous_coe.comp (continuous_apply k)).add
      (continuous_finsetSum _ fun j _ => NNReal.continuous_coe.comp (continuous_apply j))
  have hclosed : IsClosed {x : V → ℝ≥0 | IsComplementary G e x} := by
    simp only [IsComplementary, Set.ofPred_forall, Set.ofPred_and, Set.ofPred_or]
    refine isClosed_iInter fun k => ?_
    refine (isClosed_le continuous_const (hcont k)).inter ?_
    exact (isClosed_eq (continuous_apply k) continuous_const).union
      (isClosed_eq (hcont k) continuous_const)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ≥0)) (b := e)).of_isClosed_subset
    hclosed ?_
  intro x hx k _
  refine ⟨bot_le, ?_⟩
  rcases (hx k).2 with h0 | hE
  · rw [h0]
    exact bot_le
  · have := le_closedEffort (G := G) x k
    rw [hE] at this
    exact_mod_cast this

/-- **The smallest aggregate effort is `m(G) e`.** For every unilateral effort `e`, the smallest
aggregate effort of a solution of the equilibrium conditions exists and equals
`minAggregateEffort G * e`, a constant depending only on `G` times `e`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 1, part 2 (the minimum
`m(G) · e*` with `m(G)` depending only on `G`) and its proof in Appendix A.2 (the equilibrium
efforts are proportional to `e*`). -/
theorem isLeast_aggregateEffort (e : ℝ≥0) :
    IsLeast (aggregateEffort '' {x | IsComplementary G e x}) (minAggregateEffort G * e) := by
  classical
  obtain ⟨S, hS⟩ := G.maximumIndepSet_exists
  have hne : {x : V → ℝ≥0 | IsComplementary G 1 x}.Nonempty :=
    ⟨_, isComplementary_specializedProfile (e := 1) (isIndepDominating_of_isMaximumIndepSet hS)⟩
  have hcont : Continuous fun x : V → ℝ≥0 => aggregateEffort x := by
    unfold aggregateEffort
    exact continuous_finsetSum _ fun k _ => NNReal.continuous_coe.comp (continuous_apply k)
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_setOf_isComplementary (G := G) 1).exists_isMinOn hne
    hcont.continuousOn
  have hleast1 : IsLeast (aggregateEffort '' {x | IsComplementary G 1 x}) (aggregateEffort x₁) :=
    ⟨⟨x₁, hx₁, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmin hx⟩
  have hm : minAggregateEffort G = aggregateEffort x₁ := hleast1.csInf_eq
  rcases eq_or_ne e 0 with rfl | he
  · have hset : aggregateEffort '' {x : V → ℝ≥0 | IsComplementary G 0 x} = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hx.eq_zero]
        simp [aggregateEffort]
      · rintro rfl
        refine ⟨0, fun k => ?_, by simp [aggregateEffort]⟩
        simp [closedEffort]
    rw [hset, NNReal.coe_zero, mul_zero]
    exact isLeast_singleton
  · refine ⟨⟨e • x₁, ?_, ?_⟩, ?_⟩
    · have := (isComplementary_smul (G := G) (e := 1) he).2 hx₁
      rwa [mul_one] at this
    · rw [aggregateEffort_smul, hm, mul_comm]
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : IsComplementary G 1 (e⁻¹ • x) := by
        have := (isComplementary_smul (G := G) (a := e⁻¹) (e := e) (inv_ne_zero he)).2 hx
        rwa [inv_mul_cancel₀ he] at this
      have hle : aggregateEffort x₁ ≤ aggregateEffort (e⁻¹ • x) := hmin hx'
      rw [aggregateEffort_smul] at hle
      have he' : (0 : ℝ) < e := by exact_mod_cast pos_iff_ne_zero.2 he
      rw [hm]
      have hinv : ((e⁻¹ : ℝ≥0) : ℝ) = (e : ℝ)⁻¹ := NNReal.coe_inv e
      rw [hinv] at hle
      have := mul_le_mul_of_nonneg_left hle he'.le
      rwa [← mul_assoc, mul_inv_cancel₀ he'.ne', one_mul, mul_comm] at this

/-- **The graph constant of the smallest aggregate effort is nonnegative.** `m(G) ≥ 0`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Theorem 1, part 2 (the minimum
aggregate effort `m(G) · 𝔼[e*]` of nonnegative efforts). -/
theorem minAggregateEffort_nonneg : 0 ≤ minAggregateEffort G := by
  obtain ⟨⟨x, -, hx⟩, -⟩ := isLeast_aggregateEffort (G := G) 1
  rw [NNReal.coe_one, mul_one] at hx
  rw [← hx]
  exact Finset.sum_nonneg fun k _ => (x k).coe_nonneg

/-- **Tight profiles minimize the aggregate effort.** If `y` is tight at `e > 0`, then its aggregate
effort is at most that of every solution of the equilibrium conditions for `e`.

Pairing the conditions `𝓔_k(x) ≥ e` with `y ≥ 0` and using the symmetry of `A + I` gives
`e ∑ y ≤ ∑_k y k 𝓔_k(x) = ∑_k x k 𝓔_k(y) = e ∑ x`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Lemma 1, part 2 (citing Pandit and
Kulkarni (2018), Theorem 3(c): a distributed equilibrium minimizes the aggregate cost
`c ∑_k x_k*` among all equilibria). -/
theorem aggregateEffort_le_of_isTight {e : ℝ≥0} (he : 0 < e) {x y : V → ℝ≥0}
    (hy : IsTight G e y) (hx : IsComplementary G e x) :
    aggregateEffort y ≤ aggregateEffort x := by
  have h1 : (e : ℝ) * aggregateEffort y ≤ ∑ k, (y k : ℝ) * closedEffort G x k := by
    unfold aggregateEffort
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hx k).1 (y k).2
  have h2 : ∑ k, (x k : ℝ) * closedEffort G y k = e * aggregateEffort x := by
    unfold aggregateEffort
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hy k, mul_comm]
  rw [sum_mul_closedEffort_comm, h2] at h1
  exact le_of_mul_le_mul_left h1 (by exact_mod_cast he)

/-- **Distributed equilibria attain the smallest aggregate effort.** For a unilateral effort
`e > 0`, every distributed solution of the equilibrium conditions has aggregate effort
`minAggregateEffort G * e`, the smallest one; in particular all distributed equilibria have the
same aggregate effort.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Lemma 1, part 2 (citing Pandit and
Kulkarni (2018), Theorem 3(c)) and Theorem 1, part 2 (distributed equilibria attain the minimum
aggregate effort whenever they exist). -/
theorem IsComplementary.aggregateEffort_eq_of_isDistributed {e : ℝ≥0} (he : 0 < e)
    {x : V → ℝ≥0} (hx : IsComplementary G e x) (hd : IsDistributed x) :
    aggregateEffort x = minAggregateEffort G * e := by
  have h : IsLeast (aggregateEffort '' {z | IsComplementary G e z}) (aggregateEffort x) :=
    ⟨⟨x, hx, rfl⟩, by
      rintro _ ⟨z, hz, rfl⟩
      exact aggregateEffort_le_of_isTight he (hx.isTight hd) hz⟩
  exact h.unique (isLeast_aggregateEffort e)

/-- **Aggregate benefit of an equilibrium.** If `b` is monotone on `[e, ∞)`, every solution of the
equilibrium conditions for `e` has aggregate benefit at least `n b(e)`, where `n` is the number of
players.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Lemma 2 and its proof, item 1
(`𝓔_k(x) ≥ e*` for every `k`, so `∑_k b(𝓔_k(x)) ≥ n b(e*)`). -/
theorem IsComplementary.card_mul_le_aggregateBenefit {b : ℝ → ℝ} {e : ℝ≥0}
    (hb : MonotoneOn b (Set.Ici (e : ℝ))) {x : V → ℝ≥0} (hx : IsComplementary G e x) :
    Fintype.card V * b e ≤ aggregateBenefit G b x := by
  have : (Fintype.card V : ℝ) * b e = ∑ _k : V, b e := by simp
  rw [this]
  exact Finset.sum_le_sum fun k _ => hb (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (hx k).1) (hx k).1

/-- **Aggregate benefit of a tight profile.** A profile tight at `e` has aggregate benefit
`n b(e)`.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Lemma 2 and its proof, item 2 (for a
distributed equilibrium `B(x) = n b(e*)`). -/
theorem IsTight.aggregateBenefit_eq {b : ℝ → ℝ} {e : ℝ≥0} {y : V → ℝ≥0} (hy : IsTight G e y) :
    aggregateBenefit G b y = Fintype.card V * b e := by
  unfold aggregateBenefit
  simp [hy _]

/-- **The smallest aggregate benefit.** If `b` is monotone on `[e, ∞)` and some profile is tight
at `e` (for instance a distributed equilibrium), the smallest aggregate benefit of a solution of
the equilibrium conditions for `e` is `n b(e)`, attained by the tight profile.

Source: S. Pathak and A. A. Kulkarni, arXiv:2207.11578 (2022), Lemma 2 (whenever a distributed
equilibrium exists, it achieves the least aggregate benefit `n b(e*)` among all Nash equilibria). -/
theorem isLeast_aggregateBenefit {b : ℝ → ℝ} {e : ℝ≥0} (hb : MonotoneOn b (Set.Ici (e : ℝ)))
    {y : V → ℝ≥0} (hy : IsTight G e y) :
    IsLeast (aggregateBenefit G b '' {x | IsComplementary G e x}) (Fintype.card V * b e) :=
  ⟨⟨y, hy.isComplementary, hy.aggregateBenefit_eq⟩, by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.card_mul_le_aggregateBenefit hb⟩

end MathlibExt.GameTheory.NetworkPublicGoods
