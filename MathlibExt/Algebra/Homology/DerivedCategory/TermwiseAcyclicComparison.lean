/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.AcyclicCoefficientComplex
public import MathlibExt.Algebra.Homology.DerivedCategory.HyperderivedReplacementCriterion
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Tactic

/-!
# Hyperderived comparison for termwise acyclic bounded-below complexes

An additive left-exact functor preserves a quasi-isomorphism between bounded-below
complexes of acyclic coefficient objects. Its mapping cone is bounded below and acyclic,
and its terms are biproducts of the two original complexes. Additivity identifies the
mapped cone with the cone of the mapped morphism.

For a bounded-below complex of acyclic coefficient objects, the canonical right-derived
unit is therefore invertible. Its homology components give the comparison with the
native bounded-below hyperderived model.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]

private theorem quasiIso_iff_acyclic_mappingCone {K L : CochainComplex D ℤ} (f : K ⟶ L) :
    QuasiIso f ↔ (mappingCone f).Acyclic := by
  have h := (HomotopyCategory.subcategoryAcyclic D).trW_iff_of_distinguished
    (mappingCone.triangleh f) (HomotopyCategory.mappingCone_triangleh_distinguished f)
  change (HomotopyCategory.subcategoryAcyclic D).trW
      ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).map f) ↔
    HomotopyCategory.subcategoryAcyclic D
      ((HomotopyCategory.quotient D (ComplexShape.up ℤ)).obj (mappingCone f)) at h
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic D,
    HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at h
  exact h

variable [HasInjectiveResolutions D] (G : D ⥤ E) [G.Additive]

/-- **Acyclic terms of \(\operatorname{Cone}(f)\).**

Every original mapping-cone term is an acyclic coefficient object when both
original complexes are termwise acyclic coefficient objects.

Source: derived here. -/
theorem rightDerived_isZero_mappingCone_term
    {K L : CochainComplex D ℤ} (f : K ⟶ L)
    (hK : ∀ (i : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (K.X i)))
    (hL : ∀ (i : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (L.X i)))
    (i : ℤ) (p : ℕ) :
    IsZero ((G.rightDerived (p + 1)).obj ((mappingCone f).X i)) := by
  have hsum : IsZero (((G.rightDerived (p + 1)).obj (K.X (i + 1))) ⊞
      ((G.rightDerived (p + 1)).obj (L.X i))) := by
    rw [biprod_isZero_iff]
    exact ⟨hK (i + 1) p, hL i p⟩
  have hsource : IsZero ((G.rightDerived (p + 1)).obj (K.X (i + 1) ⊞ L.X i)) :=
    IsZero.of_iso hsum ((G.rightDerived (p + 1)).mapBiprod _ _)
  exact IsZero.of_iso hsource ((G.rightDerived (p + 1)).mapIso
    (homotopyCofiber.XIsoBiprod f i (i + 1) rfl))

/-- **Preserving quasi-isomorphisms with \(G\).**

An additive left-exact functor preserves an original quasi-isomorphism between
bounded-below complexes of acyclic coefficient objects.

Source: derived here. -/
theorem quasiIso_map_of_termwise_acyclic [PreservesFiniteLimits G]
    {K L : CochainComplex D ℤ} (f : K ⟶ L) [QuasiIso f]
    (bK bL : ℤ) [K.IsStrictlyGE bK] [L.IsStrictlyGE bL]
    (hK : ∀ (i : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (K.X i)))
    (hL : ∀ (i : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (L.X i))) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  let b : ℤ := min bK bL - 1
  haveI : (mappingCone f).IsStrictlyGE b := by
    have h₁ := min_le_left bK bL
    have h₂ := min_le_right bK bL
    exact isStrictlyGE_mappingCone f bK bL b (by dsimp [b]; omega)
      (by dsimp [b]; omega)
  have hc : (mappingCone f).Acyclic := (quasiIso_iff_acyclic_mappingCone f).1 inferInstance
  have hm : ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone f)).Acyclic :=
    acyclic_map_of_termwise_acyclic G (mappingCone f) b hc
      (rightDerived_isZero_mappingCone_term G f hK hL)
  have e : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mappingCone f) ≅
      mappingCone ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
    homotopyCofiber.mapHomologicalComplexObjIso f G
  exact (quasiIso_iff_acyclic_mappingCone _).2 (fun i => (hm i).of_iso e)

end CochainComplex

namespace CategoryTheory.Functor

variable {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
variable [HasDerivedCategory D] [HasDerivedCategory E] [EnoughInjectives D]
variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G]

/-- **The mapped injective replacement.**

The original injective replacement of a bounded-below complex of acyclic
coefficient objects remains a quasi-isomorphism after applying `G`.

Source: derived here. -/
theorem quasiIso_map_injective_replacement_of_termwise_acyclic
    (K : CochainComplex.Plus D) (L : CochainComplex.Plus (InjectiveObject D))
    (i : K ⟶ (InjectiveObject.ι D).mapCochainComplexPlus.obj L) [QuasiIso i.hom]
    (hK : ∀ (q : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (K.obj.X q))) :
    QuasiIso (G.mapCochainComplexPlus.map i).hom := by
  let L' := (InjectiveObject.ι D).mapCochainComplexPlus.obj L
  obtain ⟨bK, hbK⟩ := K.property
  obtain ⟨bL, hbL⟩ := L'.property
  letI : K.obj.IsStrictlyGE bK := hbK
  letI : L'.obj.IsStrictlyGE bL := hbL
  haveI (q : ℤ) : Injective (L'.obj.X q) := by
    dsimp [L']
    infer_instance
  have hL (q : ℤ) (p : ℕ) : IsZero ((G.rightDerived (p + 1)).obj (L'.obj.X q)) :=
    G.isZero_rightDerived_obj_injective_succ p _
  exact CochainComplex.quasiIso_map_of_termwise_acyclic G i.hom bK bL hK hL

/-- **The derived unit on a \(G\)-acyclic complex.**

The canonical bounded-below right-derived unit is invertible on a complex
whose original terms are acyclic coefficient objects.

Source: derived here. -/
theorem isIso_rightDerivedFunctorPlusUnit_of_termwise_acyclic
    (K : CochainComplex.Plus D)
    (hK : ∀ (q : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (K.obj.X q))) :
    IsIso (G.rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨b, hb⟩ := K.property
  letI : K.obj.IsStrictlyGE b := hb
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K b
  letI : QuasiIso i.hom := hi
  exact (isIso_rightDerivedFunctorPlusUnit_iff_quasiIso_mapped_replacement G K L i).2
    (quasiIso_map_injective_replacement_of_termwise_acyclic G K L i hK)

/-- **Cohomology of the \(G\)-acyclic unit.**

Every native hyperderived homology comparison component is invertible under
the original termwise acyclicity condition.

Source: derived here. -/
theorem isIso_homology_rightDerivedFunctorPlusUnit_of_termwise_acyclic
    (K : CochainComplex.Plus D)
    (hK : ∀ (q : ℤ) (p : ℕ), IsZero ((G.rightDerived (p + 1)).obj (K.obj.X q)))
    (n : ℤ) : IsIso ((DerivedCategory.Plus.homologyFunctor E n).map
      (G.rightDerivedFunctorPlusUnit.app K)) := by
  letI := isIso_rightDerivedFunctorPlusUnit_of_termwise_acyclic G K hK
  infer_instance

end CategoryTheory.Functor
