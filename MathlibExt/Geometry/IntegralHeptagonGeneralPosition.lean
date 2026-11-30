/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integral heptagons in general position

Kreisel and Kurz's first configuration gives seven points in the real Euclidean plane with
integer distances, no collinear triple, and no concyclic quadruple. Their horizontal coordinates
are rational and their vertical coordinates lie in $\sqrt{2002}\,\mathbb{Q}$.
After accounting for this scale, the squared distances and the two determinant tests can all
be checked over $\mathbb{Q}$.

## References

* Tobias Kreisel and Sascha Kurz, *There Are Integral Heptagons, no Three Points on a Line,
  no Four on a Circle*, Discrete & Computational Geometry 39 (2008), 786–790,
  §2, distance matrix (1) and Fig. 1. https://doi.org/10.1007/s00454-007-9038-6
* An earlier Lean formalization by Finn Doolan checks the same distance and determinant
  certificates with integer numerators, `Heptagon/Basic.lean` at commit `9b880985`:
  https://github.com/finndoolan-m/erdos-213-heptagon/blob/9b88098545008bd15b6cf4aaf2cc831337c05d56/Heptagon/Basic.lean
-/

namespace MathlibExt.Geometry.IntegralHeptagonGeneralPositionAMR38Problem0008Wanted

@[expose] public section

/-- Seven points in the plane in general position (no three on a line, no four on a circle) with
all pairwise distances integers. -/
def integralHeptagonInGeneralPosition : Prop :=
  ∃ P : Fin 7 → EuclideanSpace ℝ (Fin 2),
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ Collinear ℝ {P i, P j, P k}) ∧
    (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ EuclideanGeometry.Cospherical {P i, P j, P k, P l}) ∧
    ∀ i j, ∃ d : ℕ, dist (P i) (P j) = d

end

-- Figure 1, in distance-matrix order, with the common vertical scale removed.
private def coordinates : Fin 7 → ℚ × ℚ :=
  ![(0, 0), (22270, 0), (26127018 / 2227, 932064 / 2227), (245363 / 17, 3144 / 17),
    (17615968 / 2227, 238464 / 2227), (56068 / 17, 3144 / 17), (19079044 / 2227, -54168 / 2227)]

private abbrev x (i : Fin 7) : ℚ := (coordinates i).1
private abbrev y (i : Fin 7) : ℚ := (coordinates i).2

-- Matrix (1) of Kreisel and Kurz.
private def distanceTable : Fin 7 → Fin 7 → ℕ :=
  ![![0, 22270, 22098, 16637, 9248, 8908, 8636],
    ![22270, 0, 21488, 11397, 15138, 20698, 13746],
    ![22098, 21488, 0, 10795, 14450, 13430, 20066],
    ![16637, 11397, 10795, 0, 7395, 11135, 11049],
    ![9248, 15138, 14450, 7395, 0, 5780, 5916],
    ![8908, 20698, 13430, 11135, 5780, 0, 10744],
    ![8636, 13746, 20066, 11049, 5916, 10744, 0]]

-- The determinant with rows (1, x, y), after subtracting the first row from the other two.
private def lineDet {R : Type*} [CommRing R] (X Y : Fin 7 → R) (i j k : Fin 7) : R :=
  (X j - X i) * (Y k - Y i) - (X k - X i) * (Y j - Y i)

-- The determinant with rows (1, x, y, q), expanded along the last column after row subtraction.
private def circleDet {R : Type*} [CommRing R] (X Y Q : Fin 7 → R) (i j k l : Fin 7) : R :=
  lineDet X Y i j k * (Q l - Q i) - lineDet X Y i j l * (Q k - Q i) +
    lineDet X Y i k l * (Q j - Q i)

private def radialSq (i : Fin 7) : ℚ := x i ^ 2 + 2002 * y i ^ 2

private theorem distance_certificate : ∀ i j,
    (x i - x j) ^ 2 + 2002 * (y i - y j) ^ 2 = (distanceTable i j : ℚ) ^ 2 := by
  decide +kernel

private theorem line_certificate : ∀ i j k,
    i ≠ j → i ≠ k → j ≠ k → lineDet x y i j k ≠ 0 := by
  decide +kernel

private theorem circle_certificate : ∀ i j k l,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → circleDet x y radialSq i j k l ≠ 0 := by
  decide +kernel

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def point (i : Fin 7) : Plane := !₂[(x i : ℝ), Real.sqrt 2002 * (y i : ℝ)]

private theorem sqrt_scale_sq : Real.sqrt 2002 ^ 2 = 2002 := Real.sq_sqrt (by norm_num)

private theorem dist_point (i j : Fin 7) : dist (point i) (point j) = distanceTable i j := by
  apply (sq_eq_sq₀ dist_nonneg (Nat.cast_nonneg _)).mp
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  change ((x i : ℝ) - x j) ^ 2 + (Real.sqrt 2002 * (y i : ℝ) - Real.sqrt 2002 * y j) ^ 2 = _
  have h : ((x i : ℝ) - x j) ^ 2 + 2002 * ((y i : ℝ) - y j) ^ 2 =
      (distanceTable i j : ℝ) ^ 2 := by exact_mod_cast distance_certificate i j
  linear_combination h + ((y i : ℝ) - y j) ^ 2 * sqrt_scale_sq

private theorem not_collinear_point (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ {point i, point j, point k} := by
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : point i ∈ {point i, point j, point k})).mp hc
  obtain ⟨a, ha⟩ := hv (point j) (by simp)
  obtain ⟨b, hb⟩ := hv (point k) (by simp)
  -- The two displacement vectors are multiples of v, even after undoing the vertical scale.
  have hx (m : Fin 7) (t : ℝ) (ht : point m = t • v +ᵥ point i) :
      (x m : ℝ) - x i = t * v 0 := by
    have h := congrArg (fun p : Plane => p 0) ht
    change (x m : ℝ) = t * v 0 + x i at h
    linear_combination h
  have hy (m : Fin 7) (t : ℝ) (ht : point m = t • v +ᵥ point i) :
      (y m : ℝ) - y i = t * (v 1 / Real.sqrt 2002) := by
    have h := congrArg (fun p : Plane => p 1) ht
    change Real.sqrt 2002 * (y m : ℝ) = t * v 1 + Real.sqrt 2002 * y i at h
    have hs : Real.sqrt 2002 ≠ 0 := by positivity
    rw [← mul_div_assoc]
    apply (eq_div_iff hs).mpr
    linear_combination h
  apply line_certificate i j k hij hik hjk
  apply (Rat.cast_injective (α := ℝ))
  push_cast [lineDet]
  rw [hx j a ha, hx k b hb, hy j a ha, hy k b hb]
  ring

private theorem not_cospherical_point (i j k l : Fin 7)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ EuclideanGeometry.Cospherical {point i, point j, point k, point l} := by
  intro hc
  obtain ⟨c, r, hr⟩ := (EuclideanGeometry.cospherical_def _).mp hc
  -- On a circle, the fourth column is a linear combination of the first three columns.
  have hrad (m : Fin 7) (hm : point m ∈ ({point i, point j, point k, point l} : Set Plane)) :
      (radialSq m : ℝ) = 2 * c 0 * x m + 2 * c 1 * Real.sqrt 2002 * y m +
        (r ^ 2 - (c 0) ^ 2 - (c 1) ^ 2) := by
    have h := congrArg (fun d : ℝ => d ^ 2) (hr _ hm)
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h
    change ((x m : ℝ) - c 0) ^ 2 + (Real.sqrt 2002 * (y m : ℝ) - c 1) ^ 2 = r ^ 2 at h
    push_cast [radialSq]
    linear_combination h - (y m : ℝ) ^ 2 * sqrt_scale_sq
  apply circle_certificate i j k l hij hik hil hjk hjl hkl
  apply (Rat.cast_injective (α := ℝ))
  push_cast [circleDet, lineDet]
  rw [hrad i (by simp), hrad j (by simp), hrad k (by simp), hrad l (by simp)]
  ring

/--
Resolved true: Kreisel and Kurz found seven points in the plane with all pairwise distances
integral, no three on a line and no four on a circle. Source: D. Eppstein, The Geometry Junkyard:
Open Problems, Integer distances, https://ics.uci.edu/~eppstein/junkyard/open.html; resolution: T.
Kreisel and S. Kurz, There are integral heptagons, no three points on a line, no four on a circle,
Discrete Comput. Geom. 39 (2008), 786-790, DOI 10.1007/s00454-007-9038-6, arXiv:0804.1303, main
result: two explicit seven-point sets in the plane with integral distances, no three on a line and
no four on a circle (exhaustive search; minimum diameter 22270), https://arxiv.org/abs/0804.1303.
-/
public theorem integralHeptagonInGeneralPosition_holds : integralHeptagonInGeneralPosition :=
  ⟨point, not_collinear_point, not_cospherical_point,
    fun i j => ⟨distanceTable i j, dist_point i j⟩⟩

end MathlibExt.Geometry.IntegralHeptagonGeneralPositionAMR38Problem0008Wanted
