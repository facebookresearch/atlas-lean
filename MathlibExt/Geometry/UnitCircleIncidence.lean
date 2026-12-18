/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Geometry.UnitCircleIncidence.ArcDrawing
import MathlibExt.Geometry.UnitCircleIncidence.MonotoneSweep
import MathlibExt.Geometry.SzemerediTrotter.IncidenceCounting
import MathlibExt.Geometry.SzemerediTrotter.PlanarSweep

/-!
# An incidence bound for points and unit circles

Székely's crossing-number proof: after a rotation that gives the points distinct abscissae, the
quarter-arc graphs of `UnitCircleIncidence.arcGraph` are drawn by `x`-monotone arcs with at most
`|Q| ^ 2` crossings, so the crossing lemma (`SzemerediTrotter.CrossingDeletion.cubic_bound`, with
the planar bound `UnitCircleIncidence.monotone_edge_bound`) bounds their edges, and the edges bound
the incidences (`UnitCircleIncidence.incidences_le_arcEdges`).

The rotation is `UnitCircleIncidence.rotatedCoords t`, the coordinates in an orthonormal basis
whose first vector is `(1, t) / √(1 + t ^ 2)`; it preserves distances, and a horizontal shear
separating the abscissae (`SzemerediTrotter.PlanarSweep.exists_separating_shear`) supplies `t`.

## Main results

* `UnitCircleIncidence.card_edgeFinset_arcGraph_le`: the crossing-lemma bound on the edges of one
  quarter-arc graph.
* `UnitCircleIncidence.card_incidences_le`: the incidence bound in coordinates, for points with
  distinct abscissae.
* `UnitCircleIncidenceBoundWanted.unit_circle_incidence_bound`

## References

* L. A. Székely, *Crossing numbers and hard Erdős problems in discrete geometry*, Combinatorics,
  Probability and Computing 6 (1997), 353–358.
-/

@[expose] public section

namespace MathlibExt.Geometry.UnitCircleIncidence

open Finset MathlibExt.Geometry.SzemerediTrotter

/-- For nonnegative `e`, `q` and positive `s`, `e ^ 3 / (64 * s ^ 2) ≤ q ^ 2` implies
`e ≤ 4 * (s ^ (2 / 3) * q ^ (2 / 3))`. -/
private theorem le_four_mul_rpow_of_cube_div_le {e s q : ℝ} (he : 0 ≤ e) (hs : 0 < s)
    (hq : 0 ≤ q) (h : e ^ 3 / (64 * s ^ 2) ≤ q ^ 2) :
    e ≤ 4 * (s ^ ((2 : ℝ) / 3) * q ^ ((2 : ℝ) / 3)) := by
  have hcube : e ^ 3 ≤ q ^ 2 * (64 * s ^ 2) := (div_le_iff₀ (by positivity)).mp h
  have hscaled : (e / 4) ^ (3 : ℕ) ≤ s ^ (2 : ℕ) * q ^ (2 : ℕ) := by
    have heq : (e / 4) ^ (3 : ℕ) = e ^ 3 / 64 := by ring
    rw [heq, div_le_iff₀ (show (0 : ℝ) < 64 by norm_num)]
    linarith
  have hroot := IncidenceAlgebra.edge_le_mul_rpow (by positivity) hs.le hq hscaled
  linarith

open Classical in
/-- **Edges of a quarter-arc graph.** If the points of `S` have pairwise distinct abscissae, then
`arcGraph S Q k` has at most `4 * (|S| ^ (2 / 3) * |Q| ^ (2 / 3) + |S|)` edges. -/
theorem card_edgeFinset_arcGraph_le (S Q : Finset (ℝ × ℝ)) (k : Fin 4)
    (hS : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) :
    ((arcGraph S Q k).edgeFinset.card : ℝ) ≤
      4 * ((S.card : ℝ) ^ ((2 : ℝ) / 3) * (Q.card : ℝ) ^ ((2 : ℝ) / 3) + S.card) := by
  have hr : 0 ≤ (S.card : ℝ) ^ ((2 : ℝ) / 3) * (Q.card : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  rcases Nat.eq_zero_or_pos S.card with hS0 | hS0
  · have h0 : (arcGraph S Q k).edgeFinset.card = 0 := by
      have h := (arcGraph S Q k).card_edgeFinset_le_card_choose_two
      rw [Fintype.card_coe, hS0] at h
      simpa using h
    rw [h0, Nat.cast_zero]
    positivity
  obtain ⟨D, hvert, hmono, hdisj, hcross⟩ := exists_quarterArcDrawing S Q k
  by_cases hdense : 4 * Fintype.card S ≤ (arcGraph S Q k).edgeFinset.card
  · have hx : Function.Injective fun v : S => (D.vertexMap v).1 := by
      intro u v h
      simp only [hvert] at h
      exact Subtype.ext (hS u.2 v.2 h)
    have hc := CrossingDeletion.cubic_bound D hdisj
      (fun t E hsub hends hfree => monotone_edge_bound D hx hmono t E hsub hends hfree) hdense
    rw [Fintype.card_coe] at hc
    have hQ : (D.numCrossings : ℝ) ≤ (Q.card : ℝ) ^ 2 := by exact_mod_cast hcross
    have h := le_four_mul_rpow_of_cube_div_le (Nat.cast_nonneg _) (by exact_mod_cast hS0)
      (Nat.cast_nonneg _) (hc.trans hQ)
    have hSnn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith
  · rw [not_le, Fintype.card_coe] at hdense
    have h : ((arcGraph S Q k).edgeFinset.card : ℝ) ≤ 4 * S.card := by exact_mod_cast hdense.le
    linarith

open Classical in
/-- **The incidence bound in coordinates.** If the points of `S` have pairwise distinct abscissae,
then the number of pairs `(p, c) ∈ S × Q` with `p` on the unit circle centred at `c` is at most
`32 * (|S| ^ (2 / 3) * |Q| ^ (2 / 3) + |S| + |Q|)`. -/
theorem card_incidences_le (S Q : Finset (ℝ × ℝ)) (hS : Set.InjOn Prod.fst (S : Set (ℝ × ℝ))) :
    (((S ×ˢ Q).filter fun x => OnUnitCircle x.2 x.1).card : ℝ) ≤
      32 * ((S.card : ℝ) ^ ((2 : ℝ) / 3) * (Q.card : ℝ) ^ ((2 : ℝ) / 3) + S.card + Q.card) := by
  have h : (((S ×ˢ Q).filter fun x => OnUnitCircle x.2 x.1).card : ℝ) ≤
      4 * Q.card + 2 * ∑ k : Fin 4, ((arcGraph S Q k).edgeFinset.card : ℝ) := by
    exact_mod_cast incidences_le_arcEdges S Q
  rw [Fin.sum_univ_four] at h
  have h0 := card_edgeFinset_arcGraph_le S Q 0 hS
  have h1 := card_edgeFinset_arcGraph_le S Q 1 hS
  have h2 := card_edgeFinset_arcGraph_le S Q 2 hS
  have h3 := card_edgeFinset_arcGraph_le S Q 3 hS
  have hr : 0 ≤ (S.card : ℝ) ^ ((2 : ℝ) / 3) * (Q.card : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  linarith

/-- **Rotated coordinates.** The coordinates of a point `p` of the Euclidean plane in the
orthonormal basis `(1, t) / √(1 + t ^ 2)`, `(-t, 1) / √(1 + t ^ 2)`. -/
noncomputable def rotatedCoords (t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  ((p 0 + t * p 1) / √(1 + t ^ 2), (p 1 - t * p 0) / √(1 + t ^ 2))

/-- `rotatedCoords t` preserves distances: the squared distance of the coordinates of `p` and `q`
is `dist p q ^ 2`. -/
theorem rotatedCoords_sq_dist (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    ((rotatedCoords t p).1 - (rotatedCoords t q).1) ^ 2 +
      ((rotatedCoords t p).2 - (rotatedCoords t q).2) ^ 2 = dist p q ^ 2 := by
  have hs : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  simp only [rotatedCoords]
  rw [div_sub_div_same, div_sub_div_same, div_pow, div_pow, hs, ← add_div,
    div_eq_iff (show 1 + t ^ 2 ≠ 0 by positivity)]
  ring

/-- `rotatedCoords t` is injective. -/
theorem rotatedCoords_injective (t : ℝ) : Function.Injective (rotatedCoords t) := by
  intro p q h
  have hd := rotatedCoords_sq_dist t p q
  have h2 : dist p q ^ 2 = 0 := by rw [← hd, h]; ring
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)

/-- The point `p` lies on the unit circle centred at `c` exactly when their rotated coordinates do:
`OnUnitCircle (rotatedCoords t c) (rotatedCoords t p) ↔ dist p c = 1`. -/
theorem onUnitCircle_rotatedCoords_iff (t : ℝ) (c p : EuclideanSpace ℝ (Fin 2)) :
    OnUnitCircle (rotatedCoords t c) (rotatedCoords t p) ↔ dist p c = 1 := by
  rw [OnUnitCircle, rotatedCoords_sq_dist]
  have h := dist_nonneg (x := p) (y := c)
  constructor
  · intro h1
    nlinarith
  · intro h1
    rw [h1]
    norm_num

/-- Two points have the same first rotated coordinate exactly when the horizontal shear
`(x, y) ↦ (x + t * y, y)` gives them the same abscissa. -/
theorem rotatedCoords_fst_eq_iff (t : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    (rotatedCoords t p).1 = (rotatedCoords t q).1 ↔ p 0 + t * p 1 = q 0 + t * q 1 :=
  div_left_inj₀ (by positivity)

end MathlibExt.Geometry.UnitCircleIncidence

namespace MathlibExt.Geometry.UnitCircleIncidenceBoundWanted

open MathlibExt.Geometry.UnitCircleIncidence

open Classical in
/-- **An incidence bound for points and unit circles.** There is an absolute constant `C > 0`
such that for finite sets `P` of points and `Q` of centers in the Euclidean plane, every set `E`
of incidences between `P` and the radius-one circles centered at `Q` satisfies
`|E| ≤ C * (|P|^(2/3) * |Q|^(2/3) + |P| + |Q|)`. The finite sets encode distinct points and
distinct circles; no general-position or nonemptiness assumption is required. Taking all
incidences gives the full incidence bound, and subsets give every subgraph.

Sources: L. A. Székely, [*Crossing Numbers and Hard Erdős Problems in Discrete Geometry*]
(https://doi.org/10.1017/S0963548397002976), Combinatorics, Probability and Computing 6(3)
(1997), 353–358, Theorems 4 and 8. -/
public theorem unit_circle_incidence_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P Q : Finset (EuclideanSpace ℝ (Fin 2)))
        (E : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
        E ⊆ ((P.product Q).filter fun pair => dist pair.1 pair.2 = 1) →
        (E.card : ℝ) ≤
          C * ((P.card : ℝ) ^ ((2 : ℝ) / 3) * (Q.card : ℝ) ^ ((2 : ℝ) / 3) +
            (P.card : ℝ) + (Q.card : ℝ)) := by
  refine ⟨32, by norm_num, fun P Q E hE => ?_⟩
  obtain ⟨t, ht⟩ := SzemerediTrotter.PlanarSweep.exists_separating_shear
    (point := fun p : P => ((p : EuclideanSpace ℝ (Fin 2)) 0, (p : EuclideanSpace ℝ (Fin 2)) 1))
    (by
      intro p q h
      simp only [Prod.mk.injEq] at h
      apply Subtype.ext
      apply PiLp.ext
      intro i
      fin_cases i
      · exact h.1
      · exact h.2)
  have hf := rotatedCoords_injective t
  have hS : Set.InjOn Prod.fst ((P.image (rotatedCoords t) : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := by
    intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hpq := @ht ⟨p, hp⟩ ⟨q, hq⟩ ((rotatedCoords_fst_eq_iff t p q).mp hab)
    exact congrArg (rotatedCoords t) (congrArg Subtype.val hpq)
  have hcard := card_incidences_le (P.image (rotatedCoords t)) (Q.image (rotatedCoords t)) hS
  rw [Finset.card_image_of_injective _ hf, Finset.card_image_of_injective _ hf] at hcard
  have hle : E.card ≤ ((P.image (rotatedCoords t) ×ˢ Q.image (rotatedCoords t)).filter
      fun x => OnUnitCircle x.2 x.1).card := by
    refine Finset.card_le_card_of_injOn (fun x => (rotatedCoords t x.1, rotatedCoords t x.2))
      (fun x hx => ?_) (fun x _ y _ hxy => ?_)
    · obtain ⟨hmem, hd⟩ := Finset.mem_filter.mp (hE hx)
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
        Finset.mem_image_of_mem _ hq⟩, (onUnitCircle_rotatedCoords_iff t _ _).mpr hd⟩
    · simp only [Prod.mk.injEq] at hxy
      exact Prod.ext (hf hxy.1) (hf hxy.2)
  exact (Nat.cast_le.mpr hle).trans hcard

end MathlibExt.Geometry.UnitCircleIncidenceBoundWanted
