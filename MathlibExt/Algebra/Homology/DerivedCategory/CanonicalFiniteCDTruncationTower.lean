/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.EventuallyConstantTower
public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalFiniteCohomologicalAmplitude
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Finite cohomological dimension and the actual lower-truncation tower

For an arbitrary full-derived input A, form the inverse tower of the canonical
total right-derived values on τ>−m A and then take cohomology in a fixed integer
degree n. Each truncated input is bounded below, but A need not be. A uniform
ordinary right-derived bound d makes the actual projection on cohomology an
isomorphism whenever d < n+m. The original cohomology object and these actual
projections therefore form a limit cone.

The proof uses the existing finite-CD estimate and exactness of the mapped
truncation triangle. It supplies no limiting, Mittag-Leffler, cohomology or
model-comparison premise. The universal map induced by an original input map
is exactly the map of canonical derived cohomology. This identifies the
cohomology truncation-tower limit; it does not identify a Cartan-Eilenberg
product total or its filtered graded abutment.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

namespace CategoryTheory.DerivedCategory

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

local notation "t" => DerivedCategory.TStructure.t (C := C)

/-- The actual inverse tower of smart lower truncations τ>−m A. -/
def lowerTruncationTower (A : DerivedCategory C) : ℕᵒᵖ ⥤ DerivedCategory C where
  obj j := (t.truncGT (-(unop j : ℤ))).obj A
  map {i j} f :=
    (t.natTransTruncGEOfLE (-(unop i : ℤ) + 1) (-(unop j : ℤ) + 1)
      (by have h := leOfHom f.unop; omega)).app A
  map_id j := by
    exact t.natTransTruncGEOfLE_refl_app (-(unop j : ℤ) + 1) A
  map_comp {i j k} f g := by
    exact (t.natTransTruncGEOfLE_trans_app
      (-(unop i : ℤ) + 1) (-(unop j : ℤ) + 1) (-(unop k : ℤ) + 1)
      (by have h := leOfHom f.unop; omega)
      (by have h := leOfHom g.unop; omega) A).symm

/-- The original derived object maps coherently to every actual lower cut. -/
def lowerTruncationCone (A : DerivedCategory C) : Cone (lowerTruncationTower A) where
  pt := A
  π :=
    { app := fun j => (t.truncGTπ (-(unop j : ℤ))).app A
      naturality := by
        intro i j f
        change 𝟙 A ≫ (t.truncGTπ (-(unop j : ℤ))).app A = _
        rw [Category.id_comp]
        exact (t.π_natTransTruncGEOfLE_app
          (-(unop i : ℤ) + 1) (-(unop j : ℤ) + 1)
          (by have h := leOfHom f.unop; omega) A).symm }

end CategoryTheory.DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "t" => DerivedCategory.TStructure.t (C := C)
local notation "H" => DerivedCategory.homologyFunctor D
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)

/-- Fixed-degree canonical derived cohomology of the actual lower cuts. -/
def canonicalLowerTruncationTower (A : DerivedCategory C) (n : ℤ) : ℕᵒᵖ ⥤ D :=
  DerivedCategory.lowerTruncationTower A ⋙ (RF ⋙ H n)

/-- The cone legs are the cohomology maps of the original truncation projections. -/
def canonicalLowerTruncationCone (A : DerivedCategory C) (n : ℤ) :
    Cone (F.canonicalLowerTruncationTower A n) :=
  (RF ⋙ H n).mapCone (DerivedCategory.lowerTruncationCone A)

private theorem canonicalLowerProjection_isIso (A : DerivedCategory C)
    (b : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (n : ℤ) (hn : b + (d : ℤ) < n) :
    IsIso ((RF ⋙ H n).map ((t.truncGTπ b).app A)) := by
  let T := RF.mapTriangle.obj ((t.triangleLEGT b).obj A)
  have hT : T ∈ distTriang (DerivedCategory D) :=
    RF.map_distinguished _ (t.triangleLEGT_distinguished b A)
  have h₀ : IsZero ((H n).obj T.obj₁) :=
    F.canonicalTotalRightDerived_isZero_above _ b d hF n hn
  have h₁ : IsZero ((H (n + 1)).obj T.obj₁) :=
    F.canonicalTotalRightDerived_isZero_above _ b d hF (n + 1) (by omega)
  haveI : Mono ((H n).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT n).2
      (h₀.eq_of_src _ _)
  haveI : Epi ((H n).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT n (n + 1) rfl).2
      (h₁.eq_of_tgt _ _)
  change IsIso ((H n).map T.mor₂)
  exact isIso_of_mono_of_epi _

/-- Finite CD earns invertibility of the actual cone leg at the precise strict bound. -/
theorem canonicalLowerTruncationCone_isIso_at
    (A : DerivedCategory C) (n : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    (m : ℕ) (hm : (d : ℤ) < n + (m : ℤ)) :
    IsIso ((F.canonicalLowerTruncationCone A n).π.app (op m)) := by
  change IsIso ((RF ⋙ H n).map ((t.truncGTπ (-(m : ℤ))).app A))
  exact F.canonicalLowerProjection_isIso A (-(m : ℤ)) d hF n (by omega)

/-- Canonical derived cohomology is the limit of the actual bounded-below cuts,
even when the original input is unbounded below. -/
def canonicalLowerTruncationConeIsLimit
    (A : DerivedCategory C) (n : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d) :
    IsLimit (F.canonicalLowerTruncationCone A n) := by
  let N := ((d : ℤ) - n + 1).toNat
  apply Cone.isLimitOfTailIsomorphisms (F.canonicalLowerTruncationCone A n) N
  intro m hm
  apply F.canonicalLowerTruncationCone_isIso_at A n d hF m
  dsimp only [N] at hm
  omega

/-- A limit cone constructed from finite CD, not from an assumed limit comparison. -/
def canonicalLowerTruncationLimitCone
    (A : DerivedCategory C) (n : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d) :
    LimitCone (F.canonicalLowerTruncationTower A n) where
  cone := F.canonicalLowerTruncationCone A n
  isLimit := F.canonicalLowerTruncationConeIsLimit A n d hF

/-- The actual cohomology tower has a limit even without a completeness
hypothesis on the coefficient target. -/
theorem canonicalLowerTruncationTower_hasLimit
    (A : DerivedCategory C) (n : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d) :
    HasLimit (F.canonicalLowerTruncationTower A n) :=
  ⟨⟨F.canonicalLowerTruncationLimitCone A n d hF⟩⟩

/-- The isomorphism to any chosen categorical limit is induced by the actual
truncation projections. Limit existence is earned by the preceding theorem. -/
def canonicalLowerTruncationLimitIso
    (A : DerivedCategory C) (n : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    [HasLimit (F.canonicalLowerTruncationTower A n)] :
    (H n).obj (RF.obj A) ≅ limit (F.canonicalLowerTruncationTower A n) :=
  IsLimit.conePointUniqueUpToIso (F.canonicalLowerTruncationConeIsLimit A n d hF)
    (limit.isLimit (F.canonicalLowerTruncationTower A n))

/-- Every projection of the chosen limit reads the original derived projection. -/
@[reassoc]
theorem canonicalLowerTruncationLimitIso_hom_π
    (A : DerivedCategory C) (n : ℤ) (d : ℕ) (hF : F.RightDerivedVanishingAbove d)
    [HasLimit (F.canonicalLowerTruncationTower A n)] (j : ℕᵒᵖ) :
    (F.canonicalLowerTruncationLimitIso A n d hF).hom ≫
        limit.π (F.canonicalLowerTruncationTower A n) j =
      (F.canonicalLowerTruncationCone A n).π.app j :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ j

/-- The actual input map acts at every lower cut before canonical derivation. -/
def canonicalLowerTruncationTowerMap {A B : DerivedCategory C} (f : A ⟶ B) (n : ℤ) :
    F.canonicalLowerTruncationTower A n ⟶ F.canonicalLowerTruncationTower B n where
  app j := (RF ⋙ H n).map ((t.truncGT (-(unop j : ℤ))).map f)
  naturality {i j} g := by
    change (RF ⋙ H n).map _ ≫ (RF ⋙ H n).map _ =
      (RF ⋙ H n).map _ ≫ (RF ⋙ H n).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (RF ⋙ H n).map
      ((t.natTransTruncGEOfLE
        (-(unop i : ℤ) + 1) (-(unop j : ℤ) + 1)
        (by have h := leOfHom g.unop; omega)).naturality f).symm

/-- The original canonical cohomology map commutes with every cone leg. -/
@[reassoc]
theorem canonicalLowerTruncationCone_naturality
    {A B : DerivedCategory C} (f : A ⟶ B) (n : ℤ) (j : ℕᵒᵖ) :
    (RF ⋙ H n).map f ≫ (F.canonicalLowerTruncationCone B n).π.app j =
      (F.canonicalLowerTruncationCone A n).π.app j ≫
        (F.canonicalLowerTruncationTowerMap f n).app j := by
  change (RF ⋙ H n).map f ≫ (RF ⋙ H n).map ((t.truncGTπ (-(unop j : ℤ))).app B) =
    (RF ⋙ H n).map ((t.truncGTπ (-(unop j : ℤ))).app A) ≫
      (RF ⋙ H n).map ((t.truncGT (-(unop j : ℤ))).map f)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (RF ⋙ H n).map ((t.truncGTπ (-(unop j : ℤ))).naturality f)

/-- The universal map between the two earned limits is exactly canonical
derived cohomology of the original map. -/
theorem canonicalLowerTruncationConeIsLimit_map
    {A B : DerivedCategory C} (f : A ⟶ B) (n : ℤ) (d : ℕ)
    (hF : F.RightDerivedVanishingAbove d) :
    (F.canonicalLowerTruncationConeIsLimit B n d hF).map
        (F.canonicalLowerTruncationCone A n) (F.canonicalLowerTruncationTowerMap f n) =
      (RF ⋙ H n).map f := by
  apply (F.canonicalLowerTruncationConeIsLimit B n d hF).hom_ext
  intro j
  rw [IsLimit.map_π]
  exact (F.canonicalLowerTruncationCone_naturality f n j).symm

end CategoryTheory.Functor
