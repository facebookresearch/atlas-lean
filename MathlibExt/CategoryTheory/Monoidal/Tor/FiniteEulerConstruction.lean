/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEuler
public import MathlibExt.Algebra.Homology.ShortComplex.FiniteLength
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Finite Tor Euler data from bounded projective resolutions

Let R be a commutative ring and M,N modules in the ring's carrier universe. A projective
resolution P of N which is zero from degree c onward, with finite-length terms M⊗P_j for
j<c, constructs finite Tor data with cutoff c. Each Tor group is the homology of the tensor
resolution: finite length comes from its middle term, and vanishing comes from a zero term.

The coefficient M is arbitrary and need not be flat. The bound is an input support bound on
an actual projective resolution, not a supplied vanishing result for Tor. The Euler
characteristic can be computed with that resolution's tensor homology and is independent
of which valid resolution and cutoff are used.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CategoryTheory.FiniteTorData

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)
  {N : ModuleCat.{u} R}

/-- For a commutative ring R and modules M,N in its carrier universe, let P resolve N.
If P_j is zero for j≥c and M⊗P_j has finite length for j<c, the native derived-functor
comparison constructs finite Tor data with cutoff c. The cutoff may be zero, and no
flatness of M or vanishing of Tor is assumed. -/
def ofResolution (P : ProjectiveResolution N) (c : ℕ)
    (hbound : ∀ j : ℕ, c ≤ j → IsZero (P.complex.X j))
    (hterms : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P.complex.X j))) :
    FiniteTorData R M N := by
  let F := (tensoringLeft (ModuleCat.{u} R)).obj M
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  refine
    { cutoff := c
      length_ne_top := ?_
      vanishes := ?_ }
  · intro j hj
    have hH : IsFiniteLength R (K.homology j) :=
      (K.sc j).isFiniteLength_homology (hterms j hj)
    have hlength : Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) =
        Module.length R (K.homology j) :=
      (P.isoLeftDerivedObj F j).toLinearEquiv.length_eq
    rw [hlength]
    exact Module.length_ne_top_iff.mpr hH
  · intro j hj
    have hX : IsZero (K.X j) := F.map_isZero (hbound j hj)
    have hH : IsZero (K.homology j) := (K.sc j).isZero_homology_of_isZero_X₂ hX
    exact hH.of_iso (P.isoLeftDerivedObj F j)

/-- Finite Tor data from a bounded projective resolution retain the chosen cutoff. -/
@[simp]
theorem ofResolution_cutoff (P : ProjectiveResolution N) (c : ℕ)
    (hbound : ∀ j : ℕ, c ≤ j → IsZero (P.complex.X j))
    (hterms : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P.complex.X j))) :
    (ofResolution R M P c hbound hterms).cutoff = c :=
  rfl

/-- The finite Tor Euler characteristic constructed from a bounded projective resolution
is the signed sum of the lengths of its actual tensor homology groups. The same cutoff c
is used on both sides, and the coefficient module need not be flat. -/
theorem euler_eq_tensorHomology (P : ProjectiveResolution N) (c : ℕ)
    (hbound : ∀ j : ℕ, c ≤ j → IsZero (P.complex.X j))
    (hterms : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P.complex.X j))) :
    torEulerCharacteristic R (ofResolution R M P c hbound hterms) =
      ∑ j ∈ Finset.range c, (-1 : ℤ) ^ j *
        (Module.length R
          (((((tensoringLeft (ModuleCat.{u} R)).obj M).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj P.complex).homology j)).toNat := by
  unfold torEulerCharacteristic ofResolution
  apply Finset.sum_congr rfl
  intro j _hj
  let F := (tensoringLeft (ModuleCat.{u} R)).obj M
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have hlength : Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) =
      Module.length R (K.homology j) :=
    (P.isoLeftDerivedObj F j).toLinearEquiv.length_eq
  exact congrArg (fun l : ENat => (-1 : ℤ) ^ j * (l.toNat : ℤ)) hlength

end CategoryTheory.FiniteTorData
