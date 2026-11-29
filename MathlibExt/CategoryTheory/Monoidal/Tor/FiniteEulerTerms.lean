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

public import MathlibExt.Algebra.Homology.ChainComplex.FiniteLengthEuler
public import MathlibExt.CategoryTheory.Monoidal.Tor.FiniteEulerConstruction

/-!
# Computing finite Tor Euler characteristics from resolution terms

A bounded projective resolution P of N with finite-length tensor terms M⊗P_i constructs
finite Tor data. Its Euler characteristic is the alternating sum of these actual term
lengths. The coefficient M need not be flat, and both modules retain the ring's carrier
universe as in the original finite-Tor interface.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CategoryTheory.FiniteTorData

/-- For a commutative ring and modules in its carrier universe, bounded projective-resolution
support and finite-length tensor terms compute the Tor Euler characteristic from those
terms. No Tor output length or vanishing statement is assumed. -/
theorem euler_eq_tensorTerms (R : Type u) [CommRing R]
    (M : ModuleCat.{u} R) {N : ModuleCat.{u} R} (P : ProjectiveResolution N) (c : ℕ)
    (hbound : ∀ j : ℕ, c ≤ j → IsZero (P.complex.X j))
    (hterms : ∀ j : ℕ, j < c →
      IsFiniteLength R (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P.complex.X j))) :
    torEulerCharacteristic R (ofResolution R M P c hbound hterms) =
      ∑ j ∈ Finset.range c, (-1 : ℤ) ^ j *
        (Module.length R
          (((tensoringLeft (ModuleCat.{u} R)).obj M).obj (P.complex.X j))).toNat := by
  let F := (tensoringLeft (ModuleCat.{u} R)).obj M
  let K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
  have hh := euler_eq_tensorHomology R M P c hbound hterms
  have ht := ChainComplex.finiteLengthEuler_eq_homology K c
    (fun j hj => F.map_isZero (hbound j hj)) hterms
  exact hh.trans ht.symm

end CategoryTheory.FiniteTorData
