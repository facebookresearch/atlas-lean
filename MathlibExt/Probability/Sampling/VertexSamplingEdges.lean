/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Sampling.VertexSampling
import Mathlib.Tactic.Ring

/-!
# Variance of the edge-total estimator

A finite simple undirected graph on `U` is represented by its edge family
`E ⊆ U.powersetCard 2`, so an edge is an unordered pair of distinct vertices.
In the square of the observed edge count, *ordered* pairs of edges have endpoint
union of size 2, 3, or 4. Mixing the fixed-size layers, with the **square** of
their expansion factor, gives three different coefficients. In particular even
vertex-disjoint edges share the estimator's random denominator.

Reference: Tran, Choi and Zhang, Nature Communications 4, 2241 (2013), Theorem 2
(finite graph variance), https://doi.org/10.1038/ncomms3241.
-/

@[expose] public section

open Finset ProbabilityTheory

namespace MathlibExt.Probability.Sampling.VertexSampling

variable {α : Type*} [DecidableEq α]

/-- Indicator weight of an undirected edge family. -/
noncomputable def edgeWeight (E : Finset (Finset α)) (D : Finset α) : ℝ := if D ∈ E then 1 else 0

/-- Number of ordered pairs of edges spanning three vertices. For a simple graph,
this counts both orientations of each path of length two, including paths in triangles. -/
def orderedWedges (E : Finset (Finset α)) : ℕ :=
  ∑ e ∈ E, (E.filter fun f => (e ∪ f).card = 3).card

/-- Second-moment coefficient for an ordered pair of edges whose endpoints span `d` vertices.
Each sample containing those endpoints receives its own layer's squared scale and its
individual Bernoulli mass. The coefficient is zero if `d > n`. -/
noncomputable def edgeKernel (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  ∑ r ∈ range (n + 1), p ^ r * (1 - p) ^ (n - r) * scale n 2 r ^ 2 * extensions n r d

private theorem count_edges {U : Finset α} {E : Finset (Finset α)} (hE : E ⊆ U.powersetCard 2)
    (S : Finset α) : count 2 (edgeWeight E) S = ∑ e ∈ E, if e ⊆ S then (1 : ℝ) else 0 := by
  have hf : ((S.powersetCard 2).filter fun e => e ∈ E) = E.filter (· ⊆ S) := by
    ext e
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, (mem_powersetCard.mp (hE h.1)).2⟩, h.1⟩⟩
  unfold count edgeWeight
  rw [← sum_filter, hf, sum_filter]

private theorem edge_total {U : Finset α} {E : Finset (Finset α)} (hE : E ⊆ U.powersetCard 2) :
    count 2 (edgeWeight E) U = (E.card : ℝ) := by
  rw [count_edges hE, sum_congr rfl (fun e he => if_pos ((mem_powersetCard.mp (hE he)).1))]
  simp

private theorem layer_square {U : Finset α} {E : Finset (Finset α)} (hE : E ⊆ U.powersetCard 2)
    (r : ℕ) : (∑ S ∈ U.powersetCard r, count 2 (edgeWeight E) S ^ 2) =
      ∑ e ∈ E, ∑ f ∈ E, (extensions U.card r (e ∪ f).card : ℝ) := by
  have hs (S : Finset α) : count 2 (edgeWeight E) S ^ 2 =
      ∑ e ∈ E, ∑ f ∈ E, if e ∪ f ⊆ S then (1 : ℝ) else 0 := by
    rw [count_edges hE, pow_two, sum_mul_sum]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro f _
    by_cases he : e ⊆ S <;> by_cases hf : f ⊆ S <;> simp [union_subset_iff, he, hf]
  simp_rw [hs]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  exact (sum_layer_containing (union_subset (mem_powersetCard.mp (hE he)).1
    (mem_powersetCard.mp (hE hf)).1) r 1).trans (mul_one _)

private theorem edge_second_moment {U : Finset α} {E : Finset (Finset α)}
    (hE : E ⊆ U.powersetCard 2) (p : ℝ) :
    expectation U p (fun S => estimate U.card 2 (edgeWeight E) S ^ 2) =
      ∑ e ∈ E, ∑ f ∈ E, edgeKernel U.card p (e ∪ f).card := by
  have layer (r : ℕ) : (∑ S ∈ U.powersetCard r, estimate U.card 2 (edgeWeight E) S ^ 2) =
      scale U.card 2 r ^ 2 * ∑ e ∈ E, ∑ f ∈ E, (extensions U.card r (e ∪ f).card : ℝ) := by
    have term (S : Finset α) (hS : S ∈ U.powersetCard r) :
        estimate U.card 2 (edgeWeight E) S ^ 2 =
          scale U.card 2 r ^ 2 * count 2 (edgeWeight E) S ^ 2 := by
      rw [estimate, (mem_powersetCard.mp hS).2, mul_pow]
    rw [sum_congr rfl term, ← mul_sum, layer_square hE]
  unfold expectation
  simp_rw [layer, ← mul_assoc, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  unfold edgeKernel
  rw [sum_comm]

/-- Classify ordered pairs without assuming that a 3- or 4-vertex configuration exists. -/
private theorem pair_classes {U : Finset α} {E : Finset (Finset α)}
    (hE : E ⊆ U.powersetCard 2) (g : ℕ → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, g (e ∪ f).card) =
      E.card * g 2 + orderedWedges E * g 3 +
        ((E.card : ℝ) ^ 2 - E.card - orderedWedges E) * g 4 := by
  have hsize (e : Finset α) (he : e ∈ E) := (mem_powersetCard.mp (hE he)).2
  have term (e f : Finset α) (he : e ∈ E) (hf : f ∈ E) :
      g (e ∪ f).card = g 4 + (if f = e then g 2 - g 4 else 0) +
        (if (e ∪ f).card = 3 then g 3 - g 4 else 0) := by
    by_cases hd : f = e
    · subst f
      simp [hsize e he] <;> ring
    by_cases h3 : (e ∪ f).card = 3
    · simp [hd, h3] <;> ring
    have hu : (e ∪ f).card ≤ 4 := by
      calc (e ∪ f).card ≤ e.card + f.card := card_union_le e f
        _ = 4 := by rw [hsize e he, hsize f hf]
    have hl : ¬ (e ∪ f).card ≤ 2 := by
      intro h2
      have heq : e = e ∪ f := eq_of_subset_of_card_le subset_union_left ((hsize e he).symm ▸ h2)
      have hfq : f = e ∪ f := eq_of_subset_of_card_le subset_union_right ((hsize f hf).symm ▸ h2)
      exact hd (hfq.trans heq.symm)
    have h4 : (e ∪ f).card = 4 := by omega
    simp [hd, h4]
  have row (e : Finset α) (he : e ∈ E) :
      (∑ f ∈ E, g (e ∪ f).card) = E.card * g 4 + (g 2 - g 4) +
        ((E.filter fun f => (e ∪ f).card = 3).card : ℝ) * (g 3 - g 4) := by
    rw [sum_congr rfl (fun f hf => term e f he hf)]
    simp only [sum_add_distrib]
    have hc : (∑ f ∈ E, if (e ∪ f).card = 3 then g 3 - g 4 else 0) =
        ((E.filter fun f => (e ∪ f).card = 3).card : ℝ) * (g 3 - g 4) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp [hc, he, nsmul_eq_mul]
  rw [sum_congr rfl row, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
  simp only [orderedWedges, Nat.cast_sum]
  ring

/-- **Design variance of the ratio edge-total estimator**, as second moment minus squared mean.
For `0 ≤ p ≤ 1`, write `L` for the number of edges and `W` for the number of ordered
three-vertex paths. The coefficients of the second moment multiply `L` diagonal, `W`
shared-endpoint and `L² - L - W` disjoint ordered pairs. The last term subtracts the square
of the actual mean, not `L²`. No division by `L`, `n-2` or `n-3` is involved. -/
theorem edge_variance {U : Finset α} {E : Finset (Finset α)} (hE : E ⊆ U.powersetCard 2)
    (p : ℝ) :
    let X := estimate U.card 2 (edgeWeight E)
    let L : ℝ := E.card
    let W : ℝ := orderedWedges E
    expectation U p (fun S => X S ^ 2) - (expectation U p X) ^ 2 =
      L * edgeKernel U.card p 2 + W * edgeKernel U.card p 3 +
        (L ^ 2 - L - W) * edgeKernel U.card p 4 - (L * binomTail U.card 2 p) ^ 2 := by
  dsimp only
  rw [edge_second_moment hE, pair_classes hE, expectation_estimate, edge_total hE]

end MathlibExt.Probability.Sampling.VertexSampling
