/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.SphereLocal

/-! # Tests for Euclidean local homology and Euler characteristics of spheres -/

open AlgebraicTopology CategoryTheory Limits ZeroObject Set Topology ContinuousMap

private abbrev F₂ : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## Local homology at a point of Euclidean space -/

-- Every point of `ℝᵐ` has a chart of dimension `m`, from its atlas modelled on itself.
example (m : ℕ) (x : E m) : HasEuclideanChartAt m x := hasEuclideanChartAt_of_chartedSpace x

-- The local homology groups at a point of the plane, in the top degree and below it.
noncomputable example (G : AddCommGrpCat.{0}) (x : E 2) :
    localSingularHomology G 2 (TopCat.of (E 2)) x ≅ G :=
  ((hasEuclideanChartAt_of_chartedSpace (m := 2) x).nonempty_localSingularHomologyIso
    (X := TopCat.of (E 2)) isClosed_singleton G 2).some ≪≫ eqToIso (ite_eq_left rfl)

noncomputable example (G : AddCommGrpCat.{0}) (x : E 2) :
    localSingularHomology G 1 (TopCat.of (E 2)) x ≅ 0 :=
  ((hasEuclideanChartAt_of_chartedSpace (m := 2) x).nonempty_localSingularHomologyIso
    (X := TopCat.of (E 2)) isClosed_singleton G 1).some ≪≫ eqToIso (ite_eq_right (by decide))

-- The chart can be any open neighborhood: here an open set of the line.
noncomputable example (G : AddCommGrpCat.{0}) {U : Set (E 1)} (hU : IsOpen U) (x : E 1)
    (hx : x ∈ U) : localSingularHomology G 1 (TopCat.of (E 1)) x ≅ G :=
  localSingularHomologyIsoOfChart G 1 isClosed_singleton hU hx hU (Homeomorph.refl U)

-- The local Euler characteristic at a point of `ℝᵐ` is `(-1)ᵐ`.
example (m : ℕ) (x : E m) :
    relativeSingularEulerChar F₂ (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (E m)))) =
      (-1) ^ m :=
  (zmodTwo_localEulerChar_of_hasEuclideanChartAt (X := TopCat.of (E m))
    (hasEuclideanChartAt_of_chartedSpace x) isClosed_singleton).2

-- At a point of a zero-dimensional space the local characteristic is `1`.
example (x : E 0) :
    relativeSingularEulerChar F₂ (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (E 0)))) = 1 :=
  (zmodTwo_localEulerChar_of_hasEuclideanChartAt (X := TopCat.of (E 0))
    (hasEuclideanChartAt_of_chartedSpace (m := 0) x) isClosed_singleton).2.trans (pow_zero _)

-- With coefficients of length `ℓ` the local characteristic is `(-1)ᵐ ℓ`.
example (m : ℕ) (x : E m) (G : AddCommGrpCat.{0}) (hG : Module.length ℤ G ≠ ⊤) :
    relativeSingularEulerChar G (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (E m)))) =
      (-1) ^ m * ((Module.length ℤ G).toNat : ℤ) :=
  (localEulerChar_of_hasEuclideanChartAt (X := TopCat.of (E m))
    (hasEuclideanChartAt_of_chartedSpace x) isClosed_singleton G hG).2

/-! ## Invariance of dimension -/

-- No point of the plane has a three-dimensional chart.
example (x : E 2) : ¬ HasEuclideanChartAt 3 x := fun h =>
  absurd ((hasEuclideanChartAt_of_chartedSpace (m := 2) x).dim_eq h) (by decide : (2 : ℕ) ≠ 3)

-- Homeomorphic Euclidean spaces have the same dimension.
example {m n : ℕ} (e : E m ≃ₜ E n) : m = n := by
  have h : HasEuclideanChartAt n (0 : E m) :=
    HasEuclideanChartAt.of_homeomorph e (hasEuclideanChartAt_of_chartedSpace (e 0))
  exact (hasEuclideanChartAt_of_chartedSpace (0 : E m)).dim_eq h

/-! ## Spheres -/

-- `S⁰` is two points: characteristic `2`.
example : singularEulerChar F₂ (TopCat.of (Metric.sphere (0 : E (0 + 1)) 1)) = 2 :=
  (zmodTwo_singularEulerChar_of_homeomorph_sphere (Homeomorph.refl _)).2

-- `S¹` has characteristic `0`, and `S²` has characteristic `2`.
example : singularEulerChar F₂ (TopCat.of (Metric.sphere (0 : E (1 + 1)) 1)) = 0 :=
  (zmodTwo_singularEulerChar_of_homeomorph_sphere (Homeomorph.refl _)).2

example : singularEulerChar F₂ (TopCat.of (Metric.sphere (0 : E (2 + 1)) 1)) = 2 :=
  (zmodTwo_singularEulerChar_of_homeomorph_sphere (Homeomorph.refl _)).2

-- The empty sphere of `ℝ⁰`, through the ambient form.
example : singularEulerChar F₂ (TopCat.of (Metric.sphere (0 : E 0) 1)) = 0 :=
  (zmodTwo_singularEulerChar_of_homeomorph_sphere' (Homeomorph.refl _)).2

-- Every point of `S²` has local characteristic `1` and a two-dimensional chart.
example (x : Metric.sphere (0 : E 3) 1) :
    relativeSingularEulerChar F₂
      (TopPair.ofSubset ({x}ᶜ : Set (TopCat.of (Metric.sphere (0 : E 3) 1)))) = 1 :=
  (zmodTwo_localEulerChar_of_homeomorph_sphere (m := 2) (Homeomorph.refl _) x).2

example (x : Metric.sphere (0 : E 3) 1) : HasEuclideanChartAt 2 x :=
  hasEuclideanChartAt_of_homeomorph_sphere (Homeomorph.refl _) x

/-! ## Downstream shapes: a subset of Euclidean space homeomorphic to a sphere -/

example {d : ℕ} (S : Set (E d)) (h : Nonempty (S ≃ₜ Metric.sphere (0 : E d) 1)) (p : E d)
    (hp : p ∈ S) :
    relativeSingularEulerChar F₂ (TopPair.ofSubset ({⟨p, hp⟩}ᶜ : Set (TopCat.of S))) =
      -(-1) ^ d :=
  (zmodTwo_localEulerChar_of_homeomorph_sphere' h.some ⟨p, hp⟩).2

-- Removing a point: `χ(S) = χ(S \ {p}) + χ(S, S \ {p})`, with the punctured subspace written
-- through the ambient coordinate.
example {d : ℕ} (S : Set (E d)) (h : Nonempty (S ≃ₜ Metric.sphere (0 : E d) 1)) (p : E d)
    (hp : p ∈ S) (A : Set S) (hA : A = {q | q.1 ≠ p}) :
    singularEulerChar F₂ (TopCat.of S) =
      singularEulerChar F₂ (TopCat.of A) +
        relativeSingularEulerChar F₂ (TopPair.ofSubset (X := TopCat.of S) A) := by
  have hA' : A = ({⟨p, hp⟩}ᶜ : Set S) := by
    rw [hA]
    ext q
    simp [Subtype.ext_iff]
  subst hA'
  exact (singularEulerChar_subset_of_pair _ _
    (zmodTwo_singularEulerChar_of_homeomorph_sphere' h.some).1
    (zmodTwo_localEulerChar_of_homeomorph_sphere' h.some ⟨p, hp⟩).1).2

-- The punctured sphere: `χ(S \ {p}) = 1`, consistent with stereographic projection.
example {d : ℕ} (S : Set (E d)) (h : Nonempty (S ≃ₜ Metric.sphere (0 : E d) 1)) (p : E d)
    (hp : p ∈ S) :
    singularEulerChar F₂ (TopCat.of ({⟨p, hp⟩}ᶜ : Set S)) = 1 := by
  have h₃ := (singularEulerChar_subset_of_pair _ _
    (zmodTwo_singularEulerChar_of_homeomorph_sphere' h.some).1
    (zmodTwo_localEulerChar_of_homeomorph_sphere' h.some ⟨p, hp⟩).1).2
  rw [(zmodTwo_singularEulerChar_of_homeomorph_sphere' h.some).2,
    (zmodTwo_localEulerChar_of_homeomorph_sphere' h.some ⟨p, hp⟩).2] at h₃
  linarith

-- Homotopy equivalent subspaces have the same characteristic.
example {d : ℕ} (S T : Set (E d)) (e : S ≃ₕ T) :
    singularEulerChar F₂ (TopCat.of S) = singularEulerChar F₂ (TopCat.of T) :=
  singularEulerChar_eq_of_homotopyEquiv F₂ e
