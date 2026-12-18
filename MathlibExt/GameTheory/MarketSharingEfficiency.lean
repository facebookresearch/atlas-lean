/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Welfare at equilibrium in an equal-share location game

Each team selects exactly one city. Utilities divide the city's fixed value among its teams;
welfare counts each occupied city's value once. Unused cities contribute nothing.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MarketSharing

open Finset

variable {I C : Type*} [Fintype I] [DecidableEq C]

private def cities (s : I → C) := univ.image s
private def occupants (s : I → C) (j : C) := univ.filter fun i => s i = j
private noncomputable def share (v : C → ℝ) (s : I → C) (i : I) : ℝ :=
  v (s i) / (occupants s (s i)).card

/-- **Equal-share market location game.**
There are finitely many teams and a common nonempty set of cities. An assignment puts each team
in exactly one city. A team's payoff is the real value of its chosen city divided by the number
of teams there. City values are nonnegative in the market model; the payoff formula itself
is defined for any real values. All values and assignments are public.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §8.3, pp. 158–159, gives the city-choice model with finitely many teams
and equal shares of city value. The strategic game for an arbitrary nonempty set of cities
and real-valued payoff parameter is defined here. -/
noncomputable def game [Nonempty C] (v : C → ℝ) : StrategicGame I (fun _ => C) where
  payoff := fun i s => v (s i) / (univ.filter fun k => s k = s i).card
  strategy_nonempty := fun _ => inferInstance

/-- **Welfare of a market assignment.**
For finitely many teams choosing one city apiece, sum the real city values over the cities
chosen at least once. A city served by several teams is counted only once, and the sum is
zero for an empty set of teams. The welfare sum allows real values of either sign and any
set of cities.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §8.3, p. 159, defines $V(S)$ for occupied cities with market values.
The image sum for any set of cities, real weights of either sign and an empty team set is
defined here. -/
noncomputable def welfare (v : C → ℝ) (s : I → C) : ℝ := ∑ j ∈ univ.image s, v j

private theorem budget (v : C → ℝ) (s : I → C) : ∑ i, share v s i = welfare v s := by
  classical
  change ∑ i, share v s i = ∑ j ∈ cities s, v j
  rw [← sum_fiberwise_of_maps_to (t := cities s) (g := s)
    (fun i _ => mem_image_of_mem _ (mem_univ i))]
  apply sum_congr rfl; intro j hj
  have nz : 0 < (occupants s j).card := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj; exact card_pos.mpr ⟨i, by simp [occupants]⟩
  calc
    (∑ i ∈ univ.filter (fun i => s i = j), share v s i) =
        ∑ _i ∈ occupants s j, v j / (occupants s j).card := by
          apply sum_congr rfl; intro i hi; simp only [share,(mem_filter.mp hi).2]
    _ = v j := by simp only [sum_const,nsmul_eq_mul]; field_simp

variable [DecidableEq I] [Nonempty C]

private theorem unoccupied (v : C → ℝ) (s : I → C) {j : C} (miss : j ∉ cities s) (i : I) :
    (game v).payoff i (Function.update s i j) = v j := by
  have h : occupants (Function.update s i j) j = {i} := by
    ext k; by_cases e : k = i
    · subst k; simp [occupants]
    · have ne : s k ≠ j := fun h => miss (h ▸ mem_image_of_mem s (mem_univ k))
      simp [occupants,e,ne]
  change v (Function.update s i j i) / (occupants (Function.update s i j) _).card = _
  rw [Function.update_self,h]; simp

private theorem deviations (v : C → ℝ) (hn : ∀ j, 0 ≤ v j) (s d : I → C) :
    (∑ j ∈ cities d \ cities s, v j) ≤ ∑ i, (game v).payoff i (Function.update s i (d i)) := by
  classical
  let D := fun i => (game v).payoff i (Function.update s i (d i))
  have nn i : 0 ≤ D i := div_nonneg (hn _) (Nat.cast_nonneg _)
  change _ ≤ ∑ i, D i
  rw [← sum_fiberwise_of_maps_to (t := cities d) (g := d)
    (fun i _ => mem_image_of_mem _ (mem_univ i))]
  refine le_trans (sum_le_sum (g := fun j => ∑ i ∈ univ.filter (fun i => d i = j), D i) ?_) ?_
  · intro j hj; obtain ⟨yes,no⟩ := mem_sdiff.mp hj; obtain ⟨i,_,di⟩ := mem_image.mp yes
    have di' : D i = v j := by dsimp [D]; rw [di,unoccupied v s no]
    rw [← di']; exact single_le_sum (f := D) (fun k _ => nn k) (by simp [di])
  · exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j _ _ => sum_nonneg fun i _ => nn i)

/-- **Deviations cover the value of the newly served cities.**
In the equal-share game on finitely many teams and a common nonempty set of cities with
nonnegative real values, take any two assignments $s,d$. Add the payoffs each team would get
by moving alone from $s$ to its own destination in $d$. This sum is at least the welfare of
$d$ minus the welfare of $s$, where welfare is the sum of distinct occupied city values.
Neither assignment needs to be an equilibrium.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §8.3, Lemma 8.3.2, p. 159, compares two assignments in the book’s
market-sharing game using $V(\widetilde S)-V(S)$. The result for an arbitrary nonempty
set of cities and a possibly empty finite team set is proved here. -/
theorem deviation_bound (v : C → ℝ) (hn : ∀ j, 0 ≤ v j) (s d : I → C) :
    welfare v d - welfare v s ≤ ∑ i, (game v).payoff i (Function.update s i (d i)) := by
  classical
  have decomp := sum_sdiff (f := v) (inter_subset_left : cities d ∩ cities s ⊆ cities d)
  have sm := sum_le_sum_of_subset_of_nonneg (f := v)
    (inter_subset_right : cities d ∩ cities s ⊆ cities s) (fun j _ _ => hn j)
  rw [show cities d \ (cities d ∩ cities s) = cities d \ cities s by ext x; simp] at decomp
  have lb := deviations v hn s d
  change (∑ j ∈ cities d, v j) - (∑ j ∈ cities s, v j) ≤ _; linarith

/-- **Every pure market equilibrium serves at least half the optimal value.**
Each of finitely many teams chooses one city from the same nonempty set. An occupied city's
nonnegative real value is shared equally among its occupants. If no single team can increase
its share by changing cities, then every other assignment, including an optimal one, covers
at most twice the sum of the values of the cities occupied at equilibrium.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §8.3, Theorem 8.3.4, pp. 159–160, bounds the optimal covered value by
twice the pure-equilibrium value in the book’s city model. The comparison with each feasible
assignment on an arbitrary nonempty set of cities is proved here. -/
theorem welfare_le_twice (v : C → ℝ) (hn : ∀ j, 0 ≤ v j) (s d : I → C)
    (eq : (game v).IsNash s) : welfare v d ≤ 2 * welfare v s := by
  have best (i : I) := eq i (d i)
  simp only [Function.update_eq_self] at best
  have h := sum_le_sum (s := univ) fun i _ => best i
  change _ ≤ ∑ i, share v s i at h
  rw [budget] at h; linarith [deviation_bound v hn s d]

private theorem missed_le_average [Nonempty I] (v : C → ℝ) (s : I → C) (eq : (game v).IsNash s)
    {j : C} (miss : j ∉ cities s) : v j ≤ welfare v s / Fintype.card I := by
  have h (i : I) : v j ≤ share v s i := by
    have opt := eq i j; rw [unoccupied v s miss,Function.update_eq_self] at opt; exact opt
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := I))).mpr
  have t := sum_le_sum (s := univ) fun i _ => h i
  rw [budget,sum_const,card_univ,nsmul_eq_mul,mul_comm] at t; exact t

/-- **Finite-team refinement of the market-sharing bound.**
For $k\ge1$ teams and a common nonempty set of cities of nonnegative real values, each team
chooses one city and receives an equal share of its value. If no unilateral move improves
payoff, the value covered by any comparison assignment is at most $2-1/k$ times the value
covered at equilibrium. An occupied city counts once in covered value, irrespective of how
many teams chose it.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §8.3, Remark 8.3.5 and Exercise 8.7, pp. 160, 167, state the $2-1/k$
bound for $k$ teams, and Appendix D, p. 355 (not read; unverified), sketches its proof for the
top-$k$ optimum. The comparison with every assignment on an arbitrary nonempty set of cities
is derived here. -/
theorem welfare_le_refined [Nonempty I] (v : C → ℝ) (hv : ∀ j, 0 ≤ v j) (s d : I → C)
    (eq : (game v).IsNash s) : welfare v d ≤ (2 - 1 / Fintype.card I : ℝ) * welfare v s := by
  classical
  let K : ℝ := Fintype.card I
  have kp : 0 < K := by dsimp [K]; exact_mod_cast Fintype.card_pos (α := I)
  have ko : 1 ≤ K := by dsimp [K]; exact_mod_cast Fintype.card_pos (α := I)
  let W := welfare v s
  have nn : 0 ≤ W := sum_nonneg fun j _ => hv j
  let avg := W / K
  have avnn : 0 ≤ avg := div_nonneg nn kp.le
  have kap : K * avg = W := mul_div_cancel₀ _ kp.ne'
  have cardD : (cities d).card ≤ Fintype.card I := by
    exact (card_image_le (s := univ) (f := d)).trans (card_univ.le)
  let newCities := cities d \ cities s
  have each (j) (hj : j ∈ newCities) : v j ≤ avg := missed_le_average v s eq (mem_sdiff.mp hj).2
  have sumN := sum_le_card_nsmul newCities v avg each
  rw [nsmul_eq_mul] at sumN
  have id : (2 - 1 / K) * W = W + (K-1)*avg := by dsimp [avg]; field_simp; ring
  change welfare v d ≤ (2-1/K)*W; rw [id]
  by_cases dis : Disjoint (cities d) (cities s)
  · have same : newCities = cities d := sdiff_eq_left.mpr dis
    rw [same] at sumN
    have c : ((cities d).card : ℝ) ≤ K := by dsimp [K]; exact_mod_cast cardD
    have wD : welfare v d ≤ W := sumN.trans ((mul_le_mul_of_nonneg_right c avnn).trans_eq kap)
    linarith [mul_nonneg (sub_nonneg.mpr ko) avnn]
  · obtain ⟨x,xd,xs⟩ := not_disjoint_iff.mp dis
    have sub : newCities ⊂ cities d := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
      intro e; have hm : x ∈ newCities := e ▸ xd
      exact (mem_sdiff.mp hm).2 xs
    have count : (newCities.card : ℝ) ≤ K-1 := by
      have lt := (card_lt_card sub).trans_le cardD
      have le : (newCities.card : ℝ) + 1 ≤ K := by
        dsimp [K]; exact_mod_cast Nat.succ_le_of_lt lt
      linarith
    have decomp := sum_sdiff (f := v) (inter_subset_left : cities d ∩ cities s ⊆ cities d)
    rw [show cities d \ (cities d ∩ cities s) = newCities by ext j; simp [newCities]] at decomp
    have common : (∑ j ∈ cities d ∩ cities s, v j) ≤ W := sum_le_sum_of_subset_of_nonneg
      inter_subset_right (fun j _ _ => hv j)
    change (∑ j ∈ cities d, v j) ≤ _; linarith [mul_le_mul_of_nonneg_right count avnn]

/-- **The finite-team market-sharing bound is attained.**
For every positive integer $k$, there is a market with $k$ teams and $k$ cities of positive
real values. One pure Nash assignment covers total value $k$, and a welfare-maximizing
assignment covers $2k-1$. Teams may choose any city, receiving its value divided equally
among the teams that select it. Thus even with no restrictions on locations, the finite-team
factor $2-1/k$ cannot be decreased.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §8.3, Exercise 8.7, p. 167, states that the $2-1/k$ bound for $k$
teams is tight. The particular positive-$k$ markets, pure equilibria, maximizing comparisons
and exact welfare values $k$ and $2k-1$ are constructed and proved here. -/
theorem welfare_bound_attained (k : ℕ) [NeZero k] : ∃ v : Fin k → ℝ, (∀ j, 0 < v j) ∧
    ∃ s d : Fin k → Fin k, (game v).IsNash s ∧ welfare v s = k ∧ welfare v d = 2*k-1 ∧
      ∀ t : Fin k → Fin k, welfare v t ≤ welfare v d := by
  classical
  let v (j : Fin k) : ℝ := if j = 0 then k else 1
  let s (_ : Fin k) : Fin k := 0
  have kp : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have cs : cities s = {0} := by ext j; simp [cities,s,eq_comm]
  have all : cities (id : Fin k → Fin k) = univ := by simp [cities]
  have vs : ∀ j, 0 < v j := fun j => by dsimp [v]; split <;> positivity
  have sc (i) : (game v).payoff i s = 1 := by
    change v 0 / (univ.filter fun j : Fin k => s j = 0).card = 1
    simp [v,s,(ne_of_gt kp)]
  refine ⟨v,vs,s,id,?_,?_,?_,?_⟩
  · intro i j; by_cases h : j = 0
    · subst j; change (game v).payoff i (Function.update s i 0) ≤ _; exact le_rfl
    · have miss : j ∉ cities s := by simpa only [cs,mem_singleton] using h
      rw [unoccupied v s miss,Function.update_eq_self,sc]; simp [v,h]
  · change (∑ j ∈ cities s, v j) = _; rw [cs,sum_singleton]; simp [v]
  · change (∑ j ∈ cities (id : Fin k → Fin k), v j) = _; rw [all,← add_sum_erase _ v (mem_univ 0)]
    have e : ∑ i ∈ univ.erase (0 : Fin k), v i = ∑ _i ∈ univ.erase (0 : Fin k), (1 : ℝ) := by
      apply sum_congr rfl; intro i hi; simp [v, ne_of_mem_erase hi]
    rw [e,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_sub (NeZero.one_le),Nat.cast_one]; simp [v]; ring
  · intro t; change (∑ j ∈ cities t, v j) ≤ ∑ j ∈ cities (id : Fin k → Fin k), v j
    rw [all]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (vs j).le)

end MathlibExt.GameTheory.MarketSharing
