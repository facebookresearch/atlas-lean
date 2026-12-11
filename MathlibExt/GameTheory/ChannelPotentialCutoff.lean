/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExactPotentialRectangle
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Potentials and the overload boundary in a shared channel

A profile always belongs to the product of the players' individual rate intervals. A joint
capacity constraint is a distinct restriction on admissible profiles and deviations. We also
separate a signed polynomial payoff from the utility that vanishes on overloaded profiles.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1, p. 90 (payoff with overload cutoff), and Exercise 4.23, p. 98 (continuous potential question and two-variable polynomial hint). The exactness obstruction and the results distinguishing the signed and capacity-constrained models are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ChannelPotential

open Finset Function PotentialGame

variable {n : ℕ}

/-- **Signed polynomial extension of the channel payoff.**
For $n$ players independently choosing rates in $[0,1]$, write $S$ for the sum of the rates.
Player $i$ receives $s_i(1-S)$ on the entire strategy cube, even when this quantity is negative.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 4.23, p. 98, uses the polynomial in its two-player hint. Its all-player signed extension beyond the capacity region is defined here and its exactness is proved here. -/
noncomputable def signed (i : Fin n) (s : Fin n → unitInterval) : ℝ :=
  (s i : ℝ) * (1 - ∑ j, (s j : ℝ))

/-- **Channel throughput with zero payoff on overload.**
Each of $n$ players chooses a rate in the real unit interval. If aggregate use $S$ is at most
one, player $i$ earns $s_i(1-S)$; if $S>1$ every player earns zero. Overload is permitted, not
excluded from the product of strategy sets.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1, p. 90, for the clipped payoff. The potential-existence classification for this rule is proved here. -/
noncomputable def throughput (i : Fin n) (s : Fin n → unitInterval) : ℝ :=
  if ∑ j, (s j : ℝ) ≤ 1 then signed i s else 0

/-- **Quadratic candidate for the shared channel.**
For a finite profile of real rates $s_i\in[0,1]$ with sum $S$, set
$\Phi=S-(S^2+\sum_i s_i^2)/2$. This function is defined on the full cube.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Remark 4.4.5, p. 87, and Exercise 4.23, p. 98 (potential question and two-player hint). The explicit quadratic for arbitrary population and its applicable domains are proved here. -/
noncomputable def quadratic (s : Fin n → unitInterval) : ℝ :=
  (∑ i, (s i : ℝ)) - ((∑ i, (s i : ℝ)) ^ 2 + ∑ i, (s i : ℝ) ^ 2) / 2

private abbrev total (s : Fin n → unitInterval) := ∑ i, (s i : ℝ)

private lemma replace_sum (s : Fin n → unitInterval) (i : Fin n) (a : unitInterval)
    (F : unitInterval → ℝ) : ∑ j, F (update s i a j) = (∑ j, F (s j)) - F (s i) + F a := by
  have h : ∑ j, (F (update s i a j) - F (s j)) = F a - F (s i) := by
    rw [sum_eq_single i]
    · simp
    · intro j _ ne; simp [update_of_ne ne]
    · simp
  rw [sum_sub_distrib] at h; linarith

private lemma change_total (s : Fin n → unitInterval) (i : Fin n) (a : unitInterval) :
    total (update s i a) = total s - s i + a := replace_sum s i a (fun x => x.val)

/-- **Exactness on the signed cube and on capacity-preserving deviations.**
For any number of independent unit-interval rate choices, every unilateral change in signed
payoff equals the change in the quadratic potential. For the zero-on-overload throughput,
the same identity holds whenever both profiles satisfy the aggregate capacity bound one.
Removing a player's contribution by setting its rate to zero gives the normalization
$\Phi(s)=\Phi(s_{i\gets0})+u_i(s)$ on that region.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Remark 4.4.5, (4.10), p. 87 (sufficient removal identity), Example 4.5.1, p. 90, and Exercise 4.23, p. 98 (continuous own-action constancy question). The signed-cube exactness, feasible-domain exactness and zero-rate removal identity are proved here. -/
theorem quadratic_exact : IsExactPotential (signed (n := n)) quadratic ∧
    ∀ (s : Fin n → unitInterval) (i : Fin n), (∑ j, (s j : ℝ)) ≤ 1 →
      quadratic s = quadratic (update s i 0) + throughput i s ∧
      ∀ a : unitInterval, (∑ j, (update s i a j : ℝ)) ≤ 1 →
        throughput i (update s i a) - throughput i s = quadratic (update s i a) - quadratic s := by
  have ex : IsExactPotential (signed (n := n)) quadratic := by
    intro s i a
    have upd := change_total s i a
    have sq := replace_sum s i a (fun x => (x : ℝ) ^ 2)
    dsimp only [total] at upd
    unfold quadratic signed; rw [upd, sq, update_self]; ring
  refine ⟨ex, fun s i hs => ⟨?_, ?_⟩⟩
  · have h := ex s i 0
    have z : signed i (update s i 0) = 0 := by simp [signed]
    rw [z] at h; rw [throughput, ite_eq_left hs]; linarith
  · intro a ha; simpa only [throughput, ite_eq_left hs, ite_eq_left ha] using ex s i a

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private lemma obstruction {i j : Fin n} (hne : i ≠ j) :
    rectangleSum throughput (fun _ : Fin n => 0) i j 1 half = -(1 / 4) := by
  let z : Fin n → unitInterval := fun _ => 0
  let x := update z i 1
  let y := update z j half
  let b := update x j half
  have zz : total z = 0 := by simp [z]
  have xx : total x = 1 := by rw [change_total, zz]; norm_num [z]
  have yy : total y = 1 / 2 := by rw [change_total, zz]; norm_num [z, half]
  have bb : total b = 3 / 2 := by
    rw [change_total, xx]; simp [x, update_of_ne hne.symm, z, half]; ring
  unfold rectangleSum
  change throughput i x - throughput i z + (throughput j b - throughput j x) +
    (throughput i y - throughput i b) + (throughput j z - throughput j y) = _
  simp only [throughput, signed, xx, yy, zz, bb]; norm_num [x, y, half, z, update_of_ne hne]

/-- **Exact potentials for the printed cutoff game exist only up to one player.**
For $n$ players choosing independently in $[0,1]$ and receiving zero upon overload, a real
payoff potential exact for every unilateral deviation exists iff $n\le1$. For any two distinct
players, start from zero and successively set their rates to one and one half, then remove
the first and second rates in order. The movers' signed payoff changes sum to $-1/4$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1, p. 90 (zero payoff above capacity), and Exercise 4.23, p. 98 (exact-potential question). The obstruction on the independent strategy cube and the population threshold are proved here. -/
theorem cutoff_exact_iff : ((∃ Φ, IsExactPotential (throughput (n := n)) Φ) ↔ n ≤ 1) ∧
    ∀ (i j : Fin n), i ≠ j → rectangleSum throughput (fun _ : Fin n => 0) i j 1
      (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval) = -(1 / 4) := by
  refine ⟨⟨?_, ?_⟩, fun _ _ ne => obstruction ne⟩
  · rintro ⟨Φ, ex⟩; by_contra! big
    let i : Fin n := ⟨0, by omega⟩; let j : Fin n := ⟨1, by omega⟩
    have ne : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i, j] at this
    have h := ex.rectangleSum_eq_zero (fun _ => 0) ne 1 half
    rw [obstruction ne] at h; norm_num at h
  · intro small
    have eq : throughput (n := n) = signed := by
      funext i s; rw [throughput, ite_eq_left]; interval_cases n
      · exact i.elim0
      · simpa [Fin.sum_univ_one] using (s 0).property.2
    rw [eq]; exact ⟨_, quadratic_exact.1⟩

private noncomputable def rate (n : ℕ) : unitInterval :=
  ⟨1 / (n + 1 : ℝ), by
    constructor
    · positivity
    · apply (div_le_iff₀ (by positivity)).mpr; simp⟩

private lemma rate_id (n : ℕ) : (rate n : ℝ) * (n + 1) = 1 := by
  change 1 / ((n : ℝ) + 1) * _ = _; field_simp

private lemma feasible_rate (n : ℕ) : total (fun _ : Fin n => rate n) ≤ 1 := by
  simp only [total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [rate_id n,(rate n).property.1]

-- Complete the square about the symmetric allocation in the aggregate and in every coordinate.
private lemma gap (s : Fin n → unitInterval) :
    2 * (quadratic (fun _ : Fin n => rate n) - quadratic s) =
      (total s - n * (rate n : ℝ)) ^ 2 + ∑ i, ((s i : ℝ) - rate n) ^ 2 := by
  have expand : ∑ i, ((s i : ℝ) - rate n) ^ 2 =
      (∑ i, (s i : ℝ) ^ 2) - 2 * (rate n : ℝ) * total s + n * (rate n : ℝ) ^ 2 := by
    simp_rw [sub_sq]; simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]; unfold total; rw [mul_sum]; ring_nf; simp [mul_comm]
  rw [expand]; unfold quadratic; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 2 * (_ - (total s - _)) = _
  linear_combination (2 * total s - 2 * n * (rate n : ℝ)) * rate_id n

private lemma max_quad (s : Fin n → unitInterval) :
    (∀ t : Fin n → unitInterval, quadratic t ≤ quadratic s) ↔ s = fun _ => rate n := by
  have nonneg (t : Fin n → unitInterval) := sum_nonneg (s := univ)
    (fun (i : Fin n) _ => sq_nonneg ((t i : ℝ) - rate n))
  constructor
  · intro h; have hg := gap s; have hm := h (fun _ => rate n)
    have z : (∑ i, ((s i : ℝ) - rate n) ^ 2) = 0 := by
      linarith [nonneg s, sq_nonneg (total s - n * (rate n : ℝ))]
    funext i; apply Subtype.ext
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      sq_nonneg ((s j : ℝ) - rate n))).mp z i (mem_univ _)
    nlinarith
  · rintro rfl t; have hg := gap t; linarith [nonneg t, sq_nonneg (total t - n * (rate n : ℝ))]

private lemma feasible_stable {s : Fin n → unitInterval} (hs : total s ≤ 1)
    (h : ∀ i a, total (update s i a) ≤ 1 → signed i (update s i a) ≤ signed i s) :
    s = fun _ => rate n := by
  have eq (i : Fin n) : (s i : ℝ) = 1 - total s := by
    let y := total s - s i
    have yp : 0 ≤ y := sub_nonneg.mpr (single_le_sum (f := fun j => (s j : ℝ))
      (fun j _ => (s j).property.1) (mem_univ i))
    have yl : y ≤ 1 := by dsimp [y]; linarith [(s i).property.1]
    let m : unitInterval := ⟨(1 - y) / 2, by constructor <;> linarith⟩
    have dev := change_total s i m
    change total (update s i m) = y + (1 - y) / 2 at dev
    have best := h i m (by linarith)
    change ((update s i m i : unitInterval) : ℝ) * (1 - total (update s i m)) ≤ _ at best
    rw [update_self, dev] at best
    change ((1 - y) / 2) * (1 - (y + (1 - y) / 2)) ≤ (s i : ℝ) * (1 - total s) at best
    dsimp [y] at best; nlinarith [sq_nonneg ((s i : ℝ) - (1 - total s))]
  have sum := sum_congr (s₁ := univ) rfl fun i _ => eq i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  change total s = n * (1 - total s) at sum
  funext i; apply Subtype.ext
  have fac : ((s i : ℝ) - rate n) * (n + 1) = 0 := by
    nlinarith [eq i, rate_id n, congrArg (fun x : ℝ => (n : ℝ) * x) (eq i)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (by positivity))

private lemma signed_nash {s : Fin n → unitInterval} :
    IsPureNash (fun i t => -signed i t) s ↔ s = fun _ => rate n := by
  constructor
  · intro hn
    have nonneg (i : Fin n) : 0 ≤ signed i s := by
      have h := hn i 0; simpa [signed] using h
    have hs : total s ≤ 1 := by
      by_contra! excess
      have hz (i : Fin n) : (s i : ℝ) ≤ 0 := by
        have hh := nonneg i; change 0 ≤ (s i : ℝ) * (1 - total s) at hh
        by_contra! pos; exact (mul_neg_of_pos_of_neg pos (by linarith : 1 - total s < 0)).not_ge hh
      have := sum_nonpos (s := univ) (fun i _ => hz i); change total s ≤ 0 at this; linarith
    exact feasible_stable hs (fun i a _ => neg_le_neg_iff.mp (hn i a))
  · intro eq i a; have hm := (max_quad s).mpr eq (update s i a)
    have h := (quadratic_exact (n := n)).1 s i a; linarith

/-- **The quadratic maximizer and the signed and capacity-constrained equilibria coincide.**
With $n$ players choosing rates in $[0,1]$, the unique maximizer of the quadratic potential
on the product cube and the unique Nash equilibrium of the signed game are both the profile
with every rate $1/(n+1)$. The same profile is the unique equilibrium under a shared capacity
constraint: the starting total must not exceed one and each unilateral replacement must also
satisfy that bound. On this region the signed and cutoff utilities agree.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1 and (4.12), p. 90 (symmetric rate), and Exercise 4.23, p. 98 (polynomial hint). The global maximizer, unrestricted signed Nash classification and separate shared-constraint equilibrium equivalence are proved here. -/
theorem quadratic_solutions (s : Fin n → unitInterval) :
    let equalRates := ∀ i, (s i : ℝ) = 1 / ((n : ℝ) + 1)
    ((∀ t : Fin n → unitInterval, quadratic t ≤ quadratic s) ↔ equalRates) ∧
    (IsPureNash (fun i t => -signed i t) s ↔ equalRates) ∧
    (((∑ i, (s i : ℝ)) ≤ 1 ∧ ∀ i a, (∑ j, (update s i a j : ℝ)) ≤ 1 →
      throughput i (update s i a) ≤ throughput i s) ↔ equalRates) := by
  have coord : (s = fun _ => rate n) ↔ ∀ i, (s i : ℝ) = 1 / ((n : ℝ) + 1) :=
    ⟨fun e i => by rw [e]; rfl, fun h => funext (fun i => Subtype.ext (h i))⟩
  refine ⟨(max_quad s).trans coord, signed_nash.trans coord, ?_⟩
  constructor
  · rintro ⟨hs, h⟩; apply coord.mp; apply feasible_stable hs; intro i a ha
    simpa only [throughput, ite_eq_left hs, ite_eq_left ha] using h i a ha
  · intro h; have eq := coord.mpr h; have feas := eq ▸ feasible_rate n
    have hn := signed_nash.mpr eq
    refine ⟨feas, fun i a ha => ?_⟩
    simpa only [throughput, ite_eq_left ha, ite_eq_left feas] using neg_le_neg_iff.mp (hn i a)

/-- **Pure equilibria with zero throughput above capacity.**
For independently chosen unit-interval rates on a channel of capacity one, a profile is Nash
for the zero-on-overload payoffs iff all rates equal $1/(n+1)$ or every player faces aggregate
rate at least one from the other players alone. In the latter case no unilateral rate change
can earn positive throughput. The Nash comparison allows even changes that overload the channel.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1, p. 90 (cutoff and symmetric equilibrium). The full equivalence, including overloaded profiles and their distinction from potential maximizers, is proved here. -/
theorem cutoff_nash (s : Fin n → unitInterval) : IsPureNash (fun i t => -throughput i t) s ↔
    (∀ i, (s i : ℝ) = 1 / ((n : ℝ) + 1)) ∨ ∀ i, 1 ≤ (∑ j, (s j : ℝ)) - (s i : ℝ) := by
  constructor
  · intro h; by_cases hs : total s ≤ 1
    · left; apply (quadratic_solutions s).2.2.mp; exact ⟨hs, fun i a _ => neg_le_neg_iff.mp (h i a)⟩
    · right; intro i; by_contra! lt
      let y := total s - (s i : ℝ)
      have yp : 0 ≤ y := sub_nonneg.mpr (single_le_sum (f := fun j => (s j : ℝ))
        (fun j _ => (s j).property.1) (mem_univ i))
      change y < 1 at lt
      let a : unitInterval := ⟨(1 - y) / 2, by constructor <;> linarith⟩
      have dev := change_total s i a
      change total (update s i a) = y + (1 - y) / 2 at dev
      have bound := neg_le_neg_iff.mp (h i a)
      have room : total (update s i a) ≤ 1 := by linarith
      simp only [throughput, ite_eq_right hs, ite_eq_left room, signed, update_self] at bound
      change ((1 - y) / 2) * (1 - total (update s i a)) ≤ 0 at bound
      have p : 0 < 1 - total (update s i a) := by linarith
      exact (mul_pos (by linarith : 0 < (1 - y) / 2) p).not_ge bound
  · rintro (h | sat) i a
    · obtain ⟨hs, opt⟩ := (quadratic_solutions s).2.2.mpr h
      by_cases ha : total (update s i a) ≤ 1
      · exact neg_le_neg (opt i a ha)
      · simp only [throughput, ite_eq_left hs, ite_eq_right ha, neg_le_neg_iff]
        exact mul_nonneg (s i).property.1 (sub_nonneg.mpr hs)
    · have zero (b : unitInterval) : throughput i (update s i b) = 0 := by
        have eq := change_total s i b
        have le : 1 ≤ total (update s i b) := by linarith [sat i, b.property.1]
        unfold throughput; split_ifs with room
        · change total (update s i b) ≤ 1 at room
          change _ * (1 - total (update s i b)) = 0; rw [le_antisymm room le]; ring
        · rfl
      have old := zero (s i); rw [update_eq_self] at old; simp [old, zero]

/-- **An improvement ranking for the clipped game.**
For any finite number of independent unit-interval rate choices, use the quadratic on profiles
whose total rate is at most one and assign rank minus one to every overloaded profile. This
ranking is intended to compare strict improvements, not to measure their sizes.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1, p. 90 (capacity cutoff). The piecewise ranking is introduced here and its strict-improvement property is proved here. -/
noncomputable def ranking (s : Fin n → unitInterval) : ℝ :=
  if ∑ i, (s i : ℝ) ≤ 1 then quadratic s else - 1

private lemma quadratic_nonneg {s : Fin n → unitInterval} (hs : total s ≤ 1) : 0 ≤ quadratic s := by
  have bounded := sum_le_sum (s := univ) (fun (i : Fin n) _ =>
    mul_le_mul_of_nonneg_left (s i).property.2 (s i).property.1)
  simp only [mul_one, ← sq] at bounded
  have nonneg : 0 ≤ total s := sum_nonneg (fun i _ => (s i).property.1)
  change (∑ i, (s i : ℝ) ^ 2) ≤ total s at bounded
  change 0 ≤ total s - (total s ^ 2 + _) / 2
  nlinarith [mul_nonneg nonneg (sub_nonneg.mpr hs)]

/-- **Strict improvements raise rank, but not all cutoff equilibria maximize it.**
For any finite number $n$ of players independently choosing rates in $[0,1]$, every strictly
profitable unilateral move for zero-on-overload utility strictly increases the piecewise
ranking. Its unique global maximizer has every rate $1/(n+1)$. In particular overload does
not maximize rank, even when no player can escape it unilaterally.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1, p. 90 (throughput rule), and Exercise 4.23, p. 98 (exact-potential question). The weaker improvement ranking on the whole cube and its unique maximizer are proved here. -/
theorem ranking_properties (s : Fin n → unitInterval) :
    (∀ i a, throughput i s < throughput i (update s i a) → ranking s < ranking (update s i a)) ∧
    ((∀ t : Fin n → unitInterval, ranking t ≤ ranking s) ↔ ∀ i, (s i : ℝ) = 1 / ((n : ℝ) + 1)) := by
  let q := fun _ : Fin n => rate n
  have room : total q ≤ 1 := feasible_rate n
  have qpos : 0 ≤ quadratic q := quadratic_nonneg room
  have maximal := (max_quad q).mpr rfl
  have nz (t : Fin n → unitInterval) (i : Fin n) : 0 ≤ throughput i t := by
    unfold throughput; split_ifs with h
    · exact mul_nonneg (t i).property.1 (sub_nonneg.mpr h)
    · exact le_rfl
  constructor
  · intro i a gain
    have newroom : total (update s i a) ≤ 1 := by
      by_contra hn
      have hz : throughput i (update s i a) = 0 := ite_eq_right hn
      rw [hz] at gain; exact gain.not_ge (nz s i)
    by_cases hs : total s ≤ 1
    · have h := (quadratic_exact.2 s i hs).2 a newroom
      simp only [ranking, ite_eq_left hs, ite_eq_left newroom]; linarith
    · simp only [ranking, ite_eq_right hs, ite_eq_left newroom]; linarith [quadratic_nonneg newroom]
  · constructor
    · intro h; have le := h q; have hs : total s ≤ 1 := by
        by_contra hn; simp only [ranking, ite_eq_left room, ite_eq_right hn] at le; linarith
      simp only [ranking, ite_eq_left room, ite_eq_left hs] at le
      exact (quadratic_solutions s).1.mp (fun t => (maximal t).trans le)
    · intro eq t; have h := (quadratic_solutions s).1.mpr eq
      have se : s = q := funext (fun i => Subtype.ext (eq i)); subst s
      by_cases ht : total t ≤ 1
      · simpa only [ranking, ite_eq_left room, ite_eq_left ht] using h t
      · simp only [ranking, ite_eq_left room, ite_eq_right ht]; linarith

/-- **Aggregate throughput and equilibrium maximize different objectives.**
With $n>0$ independent unit-interval rates and zero payoffs above aggregate capacity one, the
largest sum of player throughputs is $1/4$. A profile attains it exactly when its total rate is
$1/2$. A Nash profile can attain that welfare only for a single player, for whom the equilibrium
and throughput-maximizing rate are both $1/2$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Example 4.5.1, p. 90 (comparison with equal sharing at total rate one half). The attained welfare bound, all maximizing profiles and the equilibrium comparison are proved here. -/
theorem aggregate_optima [NeZero n] (s : Fin n → unitInterval) :
    IsGreatest (Set.range (fun t : Fin n → unitInterval => ∑ i, throughput i t)) (1 / 4) ∧
    ((∑ i, throughput i s) = 1 / 4 ↔ (∑ i, (s i : ℝ)) = 1 / 2) ∧
    (IsPureNash (fun i t => -throughput i t) s → ((∑ i, throughput i s) = 1 / 4 ↔ n = 1)) := by
  have bound (t : Fin n → unitInterval) : (∑ i, throughput i t) ≤ 1 / 4 ∧
      ((∑ i, throughput i t) = 1 / 4 ↔ total t = 1 / 2) := by
    by_cases ht : total t ≤ 1
    · have val : (∑ i, throughput i t) = total t * (1 - total t) := by
        simp only [throughput, ite_eq_left ht, signed,← sum_mul]
      rw [val]; constructor
      · nlinarith [sq_nonneg (total t - 1 / 2)]
      · constructor
        · intro h; nlinarith [sq_nonneg (total t - 1 / 2)]
        · intro h; rw [h]; norm_num
    · simp only [throughput, ite_eq_right ht, sum_const_zero]; constructor <;> norm_num; linarith
  let t := update (fun _ : Fin n => (0 : unitInterval)) 0 half
  have val : total t = 1 / 2 := by rw [change_total]; simp [total, half]
  refine ⟨⟨⟨t,(bound t).2.mpr val⟩, fun _ ⟨t, ht⟩ => ht ▸ (bound t).1⟩,(bound s).2, ?_⟩
  intro hn; rw [(bound s).2]
  rcases (cutoff_nash s).mp hn with h | h
  · have hs : total s = n / ((n : ℝ) + 1) := by
      simp only [total, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hs]; constructor
    · intro e; field_simp at e; exact_mod_cast (by linarith : (n : ℝ) = 1)
    · rintro rfl; norm_num
  · have hsat := h 0; change 1 ≤ total s - (s 0 : ℝ) at hsat
    constructor
    · intro eq; exfalso; linarith [(s 0).property.1]
    · rintro rfl; norm_num [total] at hsat

end MathlibExt.GameTheory.ChannelPotential
