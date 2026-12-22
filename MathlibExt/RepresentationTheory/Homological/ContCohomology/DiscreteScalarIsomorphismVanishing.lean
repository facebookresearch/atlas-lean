/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteCharZeroVanishing
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.MapAdditive
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.LongExactSequence

/-!
# Cohomology vanishing from scalar isomorphisms

Finite-quotient inflation annihilates positive-degree continuous cohomology
classes by positive integers. If every positive integer acts invertibly on
the coefficient object, these classes vanish.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopRep

universe u v w

namespace ContinuousCohomology

variable {R : Type u} [CommRing R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G]
  (A : TopRep.{w} R G) [DiscreteTopology A]

/-- Invertible positive integer scalar maps force positive-degree cohomology classes to vanish. -/
theorem eq_zero_succ_of_discrete_scalarIsomorphisms
    (hA : ∀ a : A, IsOpen {g | A.ρ g a = a})
    (hScalar : ∀ m : ℕ, 0 < m → IsIso (m • (𝟙 A : A ⟶ A)))
    (n : ℕ) (x : continuousCohomology (n + 1) A) : x = 0 := by
  obtain ⟨m, hm, hmx⟩ := exists_nsmul_eq_zero_of_discreteTopology A hA n x
  letI : (forget₂ (TopModuleCat R) (ModuleCat R)).Additive where
    map_add := by
      intro X Y f g
      rfl
  let F := cochainsModuleCatFunctor R G ⋙
    HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℕ) (n + 1)
  let c := toModuleCatHomologyIso A (n + 1)
  let y := c.hom.hom x
  have hy : m • y = 0 := by
    simpa only [y, _root_.map_nsmul, _root_.map_zero] using congrArg c.hom.hom hmx
  letI := hScalar m hm
  let e := F.mapIso (asIso (m • (𝟙 A : A ⟶ A)))
  have he : e.hom.hom y = 0 := by
    change (F.map (m • (𝟙 A : A ⟶ A))).hom y = 0
    rw [Functor.map_nsmul, Functor.map_id, ModuleCat.hom_nsmul, ModuleCat.hom_id]
    exact hy
  have iy : Function.Injective e.hom.hom := (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have hy0 : y = 0 := iy (by simpa only [_root_.map_zero] using he)
  have ix : Function.Injective c.hom.hom := (ModuleCat.mono_iff_injective c.hom).mp inferInstance
  exact ix (by simpa only [y, _root_.map_zero] using hy0)

/-- Invertible positive integer scalar maps force positive-degree cohomology to be zero. -/
theorem isZero_succ_of_discrete_scalarIsomorphisms
    (hA : ∀ a : A, IsOpen {g | A.ρ g a = a})
    (hScalar : ∀ m : ℕ, 0 < m → IsIso (m • (𝟙 A : A ⟶ A))) (n : ℕ) :
    IsZero (continuousCohomology (n + 1) A).toModuleCat := by
  letI : Subsingleton (continuousCohomology (n + 1) A) :=
    ⟨fun x y => (eq_zero_succ_of_discrete_scalarIsomorphisms A hA hScalar n x).trans
      (eq_zero_succ_of_discrete_scalarIsomorphisms A hA hScalar n y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end ContinuousCohomology
