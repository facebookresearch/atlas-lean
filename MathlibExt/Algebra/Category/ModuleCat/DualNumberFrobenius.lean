/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.DualNumberPeriodicModels

/-!
# Frobenius and fixed-vector coordinates for the dual-number ring

Let `k` be a field and `R = TrivSqZeroExt k k`. The map from the regular
`R`-module to `Hom_k(R,k)` sends `r` to the functional taking `s` to the
`ε`-coefficient of `sr`. Its coinduction coordinates are `(r.fst,r.snd)`,
so it is an `R`-module isomorphism.

Coinduction of `k` is injective, hence the regular `R`-module is injective.
The `ε`-fixed vectors in this regular module identify with `k` by their
second coordinate; the inverse sends `a` to `εa`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace ModuleCat.DualNumberCoinduction

variable (k : Type u) [Field k]

abbrev Regular : ModuleCat.{u} (Ring k) := ModuleCat.of (Ring k) (Ring k)

abbrev Coefficient : ModuleCat.{u} k := ModuleCat.of k k

/-- The epsilon-coordinate functional on `R` defines the `R`-linear map `r ↦ (s ↦ (sr).snd)`
into coextension of `k`. -/
def frobeniusMap : Regular k ⟶ Coinduced.{u, 0} k (Coefficient k) :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction (scalarMap k)
    (ModuleCat.ofHom (fromCoordinates.{u, 0} k (Coefficient k) (1, 0)))

@[simp]
theorem coordinates_frobeniusMap (r : Regular k) :
    coordinates.{u, 0} k (Coefficient k) (frobeniusMap k r) = (r.1, r.2) := by
  apply Prod.ext
  · change fromCoordinates k (Coefficient k) (1, 0) ((epsilon k) * r) = r.1
    rw [mul_comm (epsilon k) r]
    simp [fromCoordinates, epsilon, TrivSqZeroExt.snd_mul, smul_eq_mul]
  · change fromCoordinates k (Coefficient k) (1, 0) ((1 : Ring k) * r) = r.2
    simp [fromCoordinates]

theorem frobeniusMap_bijective : Function.Bijective (frobeniusMap k) := by
  constructor
  · intro r s h
    have hc := congrArg (coordinates k (Coefficient k)) h
    simpa only [coordinates_frobeniusMap] using hc
  · intro g
    refine ⟨((coordinates k (Coefficient k) g).1,
      (coordinates k (Coefficient k) g).2), ?_⟩
    apply (coordinates k (Coefficient k)).injective
    rw [coordinates_frobeniusMap]

/-- For a field `k`, the Frobenius map identifies the regular dual-number module `R` with
coextension of `k`. -/
def frobeniusIso : Regular k ≅ Coinduced.{u, 0} k (Coefficient k) :=
  (LinearEquiv.ofBijective (frobeniusMap k).hom (frobeniusMap_bijective k)).toModuleIso

@[simp]
theorem frobeniusIso_hom : (frobeniusIso k).hom = frobeniusMap k := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  rfl

/-- For a field `k`, the Frobenius comparison with injective coextension makes the regular dual-
number module injective. -/
theorem regular_injective : CategoryTheory.Injective (Regular k) :=
  CategoryTheory.Injective.of_iso (frobeniusIso k).symm
    (coinduced_injective k (Coefficient k))

/-- Epsilon-fixed vectors in the regular dual-number module identify with `k` by their second
coordinate. -/
def fixedRegularEquiv : (fixedFunctor.{u, 0} k).obj (Regular k) ≃ₗ[k] k :=
  ((fixedFunctor k).mapIso (frobeniusIso k)).toLinearEquiv ≪≫ₗ
    fixedCoinducedEquiv k (Coefficient k)

@[simp]
theorem fixedRegularEquiv_apply (x : (fixedFunctor.{u, 0} k).obj (Regular k)) :
    fixedRegularEquiv k x = x.val.2 := by
  change (coordinates k (Coefficient k) (frobeniusMap k x.val)).2 = x.val.2
  rw [coordinates_frobeniusMap]

@[simp]
theorem fixedRegularEquiv_symm_apply (a : k) :
    (fixedRegularEquiv k).symm a =
      ⟨TrivSqZeroExt.inr a, by
        change epsilon k * TrivSqZeroExt.inr a = 0
        simp [epsilon, TrivSqZeroExt.inr_mul_inr]⟩ := by
  apply (fixedRegularEquiv k).injective
  rw [LinearEquiv.apply_symm_apply, fixedRegularEquiv_apply]
  rfl

end ModuleCat.DualNumberCoinduction
