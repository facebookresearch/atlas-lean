/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCoefficientHomology
public import MathlibExt.Algebra.Homology.ShortComplex.LeftHomologyNatTrans

/-!
# Bivariant coefficient homology comparisons

The earned pure-complex comparison is natural in an arbitrary
coefficient map and in an actual chain map. The coefficient module
and its map have no flatness, projectivity or finiteness hypothesis.
The original ring, complex carrier and coefficient carrier worlds
remain independent.

The coefficient maps are the existing heterogeneous tensor maps,
and their homology maps use the native homology functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.FlatCoefficient

variable {R : Type u} [CommRing R]
local notation "Ch" => ChainComplex (ModuleCat.{max u v} R) ℕ
local notation "T" => ModuleCat.tensorBifunctorAt.{u, w, max u v} R

/-- The actual coefficient map on the existing coefficient tensor complex. -/
def complexMap {M N : ModuleCat.{w} R} (g : M ⟶ N) (K : Ch) :
    ModuleCat.originalCoefficientTensorComplex R K M ⟶
      ModuleCat.originalCoefficientTensorComplex R K N where
  f n := (T.map g).app (K.X n)
  comm' i j _ := ((T.map g).naturality (K.d i j)).symm

/-- Its actual term map is the original tensor map on the coefficient factor. -/
@[simp] theorem complexMap_f {M N : ModuleCat.{w} R} (g : M ⟶ N) (K : Ch) (n : ℕ) :
    (complexMap g K).f n = ModuleCat.tensorHomAt R g (𝟙 (K.X n)) := rfl

/-- The actual coefficient identity is the identity chain map. -/
@[simp] theorem complexMap_id (M : ModuleCat.{w} R) (K : Ch) :
    complexMap (𝟙 M) K = 𝟙 _ := by
  ext n
  exact congrArg (fun τ => τ.app (K.X n)) (T.map_id M)

/-- Actual coefficient composition is chain-map composition. -/
@[simp] theorem complexMap_comp {M N P : ModuleCat.{w} R}
    (g : M ⟶ N) (h : N ⟶ P) (K : Ch) :
    complexMap (g ≫ h) K = complexMap g K ≫ complexMap h K := by
  ext n
  exact congrArg (fun τ => τ.app (K.X n)) (T.map_comp g h)

/-- An actual chain map commutes with an independently varying coefficient map. -/
@[reassoc]
theorem complexMap_naturality {M N : ModuleCat.{w} R} (g : M ⟶ N)
    {K L : Ch} (f : K ⟶ L) :
    ((T.obj M).mapHomologicalComplex (.down ℕ)).map f ≫ complexMap g L =
      complexMap g K ≫ ((T.obj N).mapHomologicalComplex (.down ℕ)).map f := by
  ext n
  exact (T.map g).naturality (f.f n)

variable (K : Ch)
  (hX : ∀ n : ℕ, Module.Flat R (K.X n))
  (hH : ∀ n : ℕ, Module.Flat R (K.homology n))

/-- Arbitrary coefficient maps commute with the earned native homology comparisons. -/
@[reassoc]
theorem homologyIso_coefficient_naturality {M N : ModuleCat.{w} R}
    (g : M ⟶ N) (n : ℕ) :
    homologyMap (complexMap g K) n ≫ (flatCoefficientHomologyIso K hX hH N n).hom =
      (flatCoefficientHomologyIso K hX hH M n).hom ≫ (T.map g).app (K.homology n) := by
  letI := coefficient_leftHomology_preserved K hX hH M n
  letI := coefficient_leftHomology_preserved K hX hH N n
  exact ShortComplex.mapHomologyIso_hom_mapNatTrans (K.sc n) (T.map g)

/-- The inverse comparison retains the same arbitrary coefficient map. -/
@[reassoc]
theorem homologyIso_inv_coefficient_naturality {M N : ModuleCat.{w} R}
    (g : M ⟶ N) (n : ℕ) :
    (T.map g).app (K.homology n) ≫ (flatCoefficientHomologyIso K hX hH N n).inv =
      (flatCoefficientHomologyIso K hX hH M n).inv ≫ homologyMap (complexMap g K) n := by
  letI := coefficient_leftHomology_preserved K hX hH M n
  letI := coefficient_leftHomology_preserved K hX hH N n
  exact ShortComplex.mapHomologyIso_inv_mapNatTrans (K.sc n) (T.map g)

/-- The native cycles comparison is natural in an arbitrary coefficient map. -/
@[reassoc]
theorem cyclesIso_coefficient_naturality {M N : ModuleCat.{w} R}
    (g : M ⟶ N) (n : ℕ) :
    cyclesMap (complexMap g K) n ≫ (flatCoefficientCyclesIso K hX hH N n).hom =
      (flatCoefficientCyclesIso K hX hH M n).hom ≫ (T.map g).app (K.cycles n) := by
  letI := coefficient_leftHomology_preserved K hX hH M n
  letI := coefficient_leftHomology_preserved K hX hH N n
  exact ShortComplex.mapCyclesIso_hom_mapNatTrans (K.sc n) (T.map g)

/-- The inverse native cycles comparison is natural in the coefficient map. -/
@[reassoc]
theorem cyclesIso_inv_coefficient_naturality {M N : ModuleCat.{w} R}
    (g : M ⟶ N) (n : ℕ) :
    (T.map g).app (K.cycles n) ≫ (flatCoefficientCyclesIso K hX hH N n).inv =
      (flatCoefficientCyclesIso K hX hH M n).inv ≫ cyclesMap (complexMap g K) n := by
  letI := coefficient_leftHomology_preserved K hX hH M n
  letI := coefficient_leftHomology_preserved K hX hH N n
  exact ShortComplex.mapCyclesIso_inv_mapNatTrans (K.sc n) (T.map g)

variable {K} {L : Ch}
  (hLX : ∀ n : ℕ, Module.Flat R (L.X n))
  (hLH : ∀ n : ℕ, Module.Flat R (L.homology n))

/-- Both actual variables commute with the canonical comparison in the same square. -/
@[reassoc]
theorem homologyIso_bivariant_naturality {M N : ModuleCat.{w} R}
    (g : M ⟶ N) (f : K ⟶ L) (n : ℕ) :
    homologyMap (((T.obj M).mapHomologicalComplex (.down ℕ)).map f ≫ complexMap g L) n ≫
        (flatCoefficientHomologyIso L hLX hLH N n).hom =
      (flatCoefficientHomologyIso K hX hH M n).hom ≫
        (T.obj M).map (homologyMap f n) ≫ (T.map g).app (L.homology n) := by
  rw [homologyMap_comp, Category.assoc, homologyIso_coefficient_naturality,
    ← Category.assoc, flatCoefficientHomologyIso_naturality hX hH M hLX hLH f n]

/-- The actual bivariant map can equivalently change the coefficient first. -/
theorem bivariant_complexMap_eq {M N : ModuleCat.{w} R}
    (g : M ⟶ N) (f : K ⟶ L) :
    ((T.obj M).mapHomologicalComplex (.down ℕ)).map f ≫ complexMap g L =
      complexMap g K ≫ ((T.obj N).mapHomologicalComplex (.down ℕ)).map f :=
  complexMap_naturality g f

end HomologicalComplex.FlatCoefficient
