/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Probability.KolmogorovCycleNecessity
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Glauber dynamics for proper colorings with a frozen boundary

The heat-bath update is defined on all color maps of a finite simple graph, with a positive
palette size and a nonempty set of update sites. It resamples a color uniformly among those
absent from the chosen site's neighbors, without rejecting on account of conflicts elsewhere.
No bound on the maximum degree is needed.

## References

* David A. Levin and Yuval Peres, *Markov Chains and Mixing Times*, 2nd ed., American
  Mathematical Society, 2017, §14.3, pp. 206–207 (Fig. 14.2), for the all-vertex update on
  all color maps. The restriction to a set of update sites and the convention of holding
  when there is no available color are part of the frozen-boundary definition here.
-/

public section

open scoped BigOperators

namespace SimpleGraph

variable {V : Type*} [Fintype V] {q M : ℕ}

open Classical in
private noncomputable def availableColors (G : SimpleGraph V) (x : V → Fin (q + 1)) (w : V) :
    Finset (Fin (q + 1)) :=
  Finset.univ \ (G.neighborFinset w).image x

open Classical in
private noncomputable def heatBathAt (G : SimpleGraph V) (x : V → Fin (q + 1)) (w : V) :
    PMF (V → Fin (q + 1)) :=
  if h : (availableColors G x w).Nonempty then
    (PMF.uniformFinset _ h).map (Function.update x w)
  else PMF.pure x

/-- **Glauber dynamics for proper colorings with a frozen boundary.** Let `G` be a finite
simple graph, let `U` be a nonempty set of its vertices, and use the `q + 1` colors of
`Fin (q + 1)`. The first component is the transition matrix on *all* color maps (proper or not),
indexed by `e`. From `x`, choose `w` uniformly in `U`, and replace just `x w` by a uniform color
from those not used by any neighbor of `w` in `x`. If all colors are used by neighbors, leave
`x` unchanged. With `U = Finset.univ` this is the all-vertex heat-bath update of Levin and Peres,
*Markov Chains and Mixing Times*, 2nd ed., §14.3, pp. 206–207 (Fig. 14.2), with the holding
convention just specified. The second component sends a proper coloring `b` to the set of
proper color maps that agree with `b` at every vertex outside `U`. -/
noncomputable def glauberFrozenBoundary (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty)
    (e : (V → Fin (q + 1)) ≃ Fin (M + 1)) :
    StochasticMatrix M × (G.Coloring (Fin (q + 1)) → Set (V → Fin (q + 1))) := by
  classical
  let p (x : V → Fin (q + 1)) := (PMF.uniformFinset U hU).bind (heatBathAt G x)
  refine ⟨⟨fun i j ↦ (p (e.symm i) (e.symm j)).toReal, fun _ _ ↦ ENNReal.toReal_nonneg, ?_⟩,
    fun b ↦ Set.range (fun c : G.Coloring (Fin (q + 1)) ↦ (⇑c : V → Fin (q + 1))) ∩
      {x | ∀ v ∉ U, x v = b v}⟩
  intro i
  have hsum := (p (e.symm i)).tsum_coe
  rw [← e.symm.tsum_eq, tsum_fintype] at hsum
  rw [← ENNReal.toReal_sum (fun j _ ↦ (p (e.symm i)).apply_ne_top (e.symm j)),
    hsum, ENNReal.toReal_one]

open Classical in
private theorem heatBathAt_apply (G : SimpleGraph V) (x y : V → Fin (q + 1)) (w : V) :
    (heatBathAt G x w y).toReal =
      let A := availableColors G x w
      if A.Nonempty then
        if (∀ v ≠ w, y v = x v) ∧ y w ∈ A then (A.card : ℝ)⁻¹ else 0
      else if y = x then 1 else 0 := by
  dsimp only
  by_cases hA : (availableColors G x w).Nonempty
  · simp only [heatBathAt, dite_eq_left hA, ite_eq_left hA]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (y w)]
    · simp only [PMF.uniformFinset_apply, Function.eq_update_iff, true_and]
      split_ifs <;> simp_all
    · intro c _ hc
      rw [ite_eq_right]
      exact fun h ↦ hc (Function.eq_update_iff.mp h).1.symm
    · simp
  · simp only [heatBathAt, dite_eq_right hA, ite_eq_right hA, PMF.pure_apply]
    split_ifs <;> simp

open Classical in
/-- **Transition probabilities for frozen-boundary Glauber dynamics.** On a finite simple graph
with `q + 1` colors and nonempty update set `U`, the entry from `e x` to `e y` is the average
of the single-site probabilities over `U`. For a site with a nonempty available set `A`
(the palette minus the colors of its neighbors in `x`), the summand is `1 / |A|` if `y`
agrees with `x` away from that site and uses a color from `A` there, and zero otherwise.
For a site with no available color, the summand is one if `y = x` and zero otherwise. -/
theorem glauberFrozenBoundary_prob (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty)
    (e : (V → Fin (q + 1)) ≃ Fin (M + 1)) (x y : V → Fin (q + 1)) :
    (G.glauberFrozenBoundary U hU e).1.prob (e x) (e y) = (U.card : ℝ)⁻¹ * ∑ w ∈ U,
      let A := (Finset.univ : Finset (Fin (q + 1))) \ (G.neighborFinset w).image x
      if A.Nonempty then
        if (∀ v ≠ w, y v = x v) ∧ y w ∈ A then (A.card : ℝ)⁻¹ else 0
      else if y = x then 1 else 0 := by
  change ((PMF.uniformFinset U hU).bind (heatBathAt G (e.symm (e x))) (e.symm (e y))).toReal = _
  simp only [Equiv.symm_apply_apply]
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformFinset_apply, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_univ_mem]
  rw [ENNReal.toReal_sum
    (fun _ _ ↦ ENNReal.mul_ne_top (by simp [hU.ne_empty]) (PMF.apply_ne_top _ _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, heatBathAt_apply]
  rfl

/-- **Membership in the frozen-boundary state space.** For the dynamics on a finite `G` with
`q + 1` colors, nonempty update set `U`, and indexing `e`, a map `x` belongs to the state space
for the proper baseline `b` exactly when it gives distinct colors to adjacent vertices and
agrees with `b` off `U`. -/
theorem mem_glauberFrozenBoundary_iff (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty)
    (e : (V → Fin (q + 1)) ≃ Fin (M + 1)) (b : G.Coloring (Fin (q + 1))) (x : V → Fin (q + 1)) :
    x ∈ (G.glauberFrozenBoundary U hU e).2 b ↔
      (∀ ⦃v w⦄, G.Adj v w → x v ≠ x w) ∧ (∀ v ∉ U, x v = b v) := by
  change (∃ c : G.Coloring (Fin (q + 1)), (⇑c : V → Fin (q + 1)) = x) ∧ _ ↔ _
  refine and_congr_left' ⟨?_, fun h ↦ ⟨Coloring.mk x (fun hAdj ↦ h hAdj), rfl⟩⟩
  rintro ⟨c, rfl⟩ v w hAdj
  exact c.valid hAdj

end SimpleGraph
