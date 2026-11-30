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
public import MathlibExt.Algebra.Category.ModuleCat.TorBalancedUniverse

/-!
# Isomorphism invariance and symmetry of finite Tor Euler data

Actual module isomorphisms transport the finite-length and eventual-vanishing data of Tor
at the same cutoff, using the existing bifunctor maps of isomorphisms. The resulting Euler
characteristic is unchanged. The canonical Tor symmetry likewise transports the data after
interchanging the two coefficient modules and preserves the Euler characteristic.

The scalar ring is commutative and both module carriers lie in its universe, as in the
original finite-Tor interface. No Tor isomorphism or Euler equality is supplied as a premise.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.FiniteTorData

variable (R : Type u) [CommRing R]
  {M N M' N' : ModuleCat.{u} R}

private def coefficientIso (eM : M ≅ M') (eN : N ≅ N') (j : ℕ) :
    ((Tor (ModuleCat.{u} R) j).obj M).obj N ≅
      ((Tor (ModuleCat.{u} R) j).obj M').obj N' :=
  ((Tor (ModuleCat.{u} R) j).mapIso eM).app N ≪≫
    ((Tor (ModuleCat.{u} R) j).obj M').mapIso eN

/-- For a commutative ring and modules in its carrier universe, actual isomorphisms in
both module variables transport valid finite Tor data at the same cutoff. The Tor maps
are constructed by the native bifunctor; no desired Tor outcome is assumed. -/
def mapIso (h : FiniteTorData R M N) (eM : M ≅ M') (eN : N ≅ N') :
    FiniteTorData R M' N' where
  cutoff := h.cutoff
  length_ne_top j hj := by
    have hl : Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) =
        Module.length R (((Tor (ModuleCat.{u} R) j).obj M').obj N') :=
      (coefficientIso R eM eN j).toLinearEquiv.length_eq
    rw [← hl]
    exact h.length_ne_top j hj
  vanishes j hj := (h.vanishes j hj).of_iso (coefficientIso R eM eN j).symm

/-- Finite Tor Euler characteristic is invariant under actual module isomorphisms in both
variables. The transported finite data retain the original arbitrary cutoff. -/
theorem euler_mapIso (h : FiniteTorData R M N) (eM : M ≅ M') (eN : N ≅ N') :
    torEulerCharacteristic R h = torEulerCharacteristic R (mapIso R h eM eN) := by
  unfold torEulerCharacteristic mapIso
  apply Finset.sum_congr rfl
  intro j _hj
  have hl : Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) =
      Module.length R (((Tor (ModuleCat.{u} R) j).obj M').obj N') :=
    (coefficientIso R eM eN j).toLinearEquiv.length_eq
  exact congrArg (fun l : ENat => (-1 : ℤ) ^ j * (l.toNat : ℤ)) hl

private def symmetryIso (M N : ModuleCat.{u} R) (j : ℕ) :
    ((Tor (ModuleCat.{u} R) j).obj M).obj N ≅
      ((Tor (ModuleCat.{u} R) j).obj N).obj M :=
  ModuleCat.UniverseTensor.nativeTorSymmetry.{u, 0} R M N j

/-- Canonical Tor symmetry exchanges the two modules of finite Tor data at the same
cutoff. The comparison is computed by the existing balanced-derivation and braiding API,
not assumed as an outcome; both modules retain the original common carrier universe. -/
def symmetry (h : FiniteTorData R M N) : FiniteTorData R N M where
  cutoff := h.cutoff
  length_ne_top j hj := by
    have hl : Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) =
        Module.length R (((Tor (ModuleCat.{u} R) j).obj N).obj M) :=
      (symmetryIso R M N j).toLinearEquiv.length_eq
    rw [← hl]
    exact h.length_ne_top j hj
  vanishes j hj := (h.vanishes j hj).of_iso (symmetryIso R M N j).symm

/-- Tor symmetry retains the original finite-data cutoff. -/
@[simp]
theorem symmetry_cutoff (h : FiniteTorData R M N) :
    (symmetry R h).cutoff = h.cutoff :=
  rfl

/-- The finite Tor Euler characteristic is symmetric over a commutative ring. The
finite-length and vanishing hypotheses are those already recorded by h, and the data for
the reversed pair are constructed by canonical native Tor symmetry. -/
theorem euler_symmetry (h : FiniteTorData R M N) :
    torEulerCharacteristic R h = torEulerCharacteristic R (symmetry R h) := by
  unfold torEulerCharacteristic symmetry
  apply Finset.sum_congr rfl
  intro j _hj
  have hl : Module.length R (((Tor (ModuleCat.{u} R) j).obj M).obj N) =
      Module.length R (((Tor (ModuleCat.{u} R) j).obj N).obj M) :=
    (symmetryIso R M N j).toLinearEquiv.length_eq
  exact congrArg (fun l : ENat => (-1 : ℤ) ^ j * (l.toNat : ℤ)) hl

end CategoryTheory.FiniteTorData
