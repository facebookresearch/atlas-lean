/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionComparison
public import MathlibExt.CategoryTheory.Abelian.Projective.RankOnePeriodicHomotopyNormalForm

/-!
# Original periodic normal forms under composition

Actual projected coordinate maps compose through the same original free
charts. Their degree-zero scalar product therefore gives the strict
composition law for the constructed constant-term normal forms. Identity
retains the original native identity map; no functorial choice of native
projective lifts is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ProjectiveResolution.RankOnePeriodic

variable {R : Type u} [CommRing R]
variable {A B D : ModuleCat.{u} R}
variable (P : ProjectiveResolution A) (Q : ProjectiveResolution B) (S : ProjectiveResolution D)
variable (a : R) (eP : ∀ n : ℕ, P.complex.X n ≅ regular R)
variable (eQ : ∀ n : ℕ, Q.complex.X n ≅ regular R)
variable (eS : ∀ n : ℕ, S.complex.X n ≅ regular R)
variable (heP : ∀ n : ℕ, P.complex.d (n + 1) n ≫ (eP n).hom =
  (eP (n + 1)).hom ≫ scalarMap a)
variable (heQ : ∀ n : ℕ, Q.complex.d (n + 1) n ≫ (eQ n).hom =
  (eQ (n + 1)).hom ≫ scalarMap a)
variable (heS : ∀ n : ℕ, S.complex.d (n + 1) n ≫ (eS n).hom =
  (eS (n + 1)).hom ≫ scalarMap a)
variable {f : A ⟶ B} {g : B ⟶ D}
variable (φ : ProjectiveResolution.Hom P Q f) (ψ : ProjectiveResolution.Hom Q S g)

/-- The actual original projected maps compose with no intermediate coordinate replacement. -/
theorem projectedTerm_comp (n : ℕ) :
    projectedTerm P S eP eS (ProjectiveResolution.Hom.comp φ ψ) n =
      projectedTerm P Q eP eQ φ n ≫ projectedTerm Q S eQ eS ψ n := by
  simp only [projectedTerm, ProjectiveResolution.Hom.comp_hom, HomologicalComplex.comp_f,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The original coordinate scalars retain the actual forward composition order. -/
theorem mapCoordinate_comp (n : ℕ) :
    mapCoordinate P S eP eS (ProjectiveResolution.Hom.comp φ ψ) n =
      mapCoordinate P Q eP eQ φ n * mapCoordinate Q S eQ eS ψ n := by
  simpa only [ModuleCat.comp_apply, projectedTerm_scalar, scalarMap_apply,
    mul_one, mul_comm] using ConcreteCategory.congr_hom
      (projectedTerm_comp P Q S eP eQ eS φ ψ n) (1 : R)

/-- Constant-term maps compose through their original intermediate free chart. -/
theorem normalTerm_comp (c d : R) (n : ℕ) :
    normalTerm P Q eP eQ c n ≫ normalTerm Q S eQ eS d n =
      normalTerm P S eP eS (c * d) n := by
  simp only [normalTerm, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (scalarMap c) (scalarMap d) (eS n).inv, scalarMap_comp]

/-- The actual native normal chain maps compose strictly. -/
theorem normalChainMap_comp (c d : R) :
    normalChainMap P Q a eP eQ heP heQ c ≫ normalChainMap Q S a eQ eS heQ heS d =
      normalChainMap P S a eP eS heP heS (c * d) := by
  apply HomologicalComplex.hom_ext
  intro n
  simpa only [HomologicalComplex.comp_f, normalChainMap_f] using
    normalTerm_comp P Q S eP eQ eS c d n

/-- The normal form of the actual composite is the composite of the two actual normal forms. -/
theorem normalFormHom_comp_hom :
    (normalFormHom P S a eP eS heP heS (ProjectiveResolution.Hom.comp φ ψ)).hom =
      (normalFormHom P Q a eP eQ heP heQ φ).hom ≫
        (normalFormHom Q S a eQ eS heQ heS ψ).hom := by
  rw [normalFormHom_hom, normalFormHom_hom, normalFormHom_hom,
    mapCoordinate_comp, normalChainMap_comp]

theorem mapCoordinate_id (n : ℕ) :
    mapCoordinate P P eP eP (ProjectiveResolution.Hom.id P) n = (1 : R) := by
  have h := ConcreteCategory.congr_hom (eP n).inv_hom_id (1 : R)
  simpa only [mapCoordinate, ProjectiveResolution.Hom.id_hom, HomologicalComplex.id_f,
    ModuleCat.id_apply, ModuleCat.comp_apply] using h

/-- The constructed normal chain map on one is the original native identity. -/
theorem normalChainMap_one : normalChainMap P P a eP eP heP heP (1 : R) = 𝟙 P.complex := by
  apply HomologicalComplex.hom_ext
  intro n
  have h : scalarMap (1 : R) = 𝟙 (regular R) := by
    ext r
    exact one_mul r
  simp only [normalChainMap_f, normalTerm, h, Category.id_comp, Iso.hom_inv_id,
    HomologicalComplex.id_f]

/-- Identity is retained by the actual original normal form. -/
theorem normalFormHom_id_hom :
    (normalFormHom P P a eP eP heP heP (ProjectiveResolution.Hom.id P)).hom = 𝟙 P.complex := by
  rw [normalFormHom_hom, mapCoordinate_id, normalChainMap_one]

end CategoryTheory.ProjectiveResolution.RankOnePeriodic
