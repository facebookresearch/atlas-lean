/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import MathlibExt.CategoryTheory.Abelian.RightDerived.PostcompositionCoefficientNaturality
public import MathlibExt.CategoryTheory.Abelian.RightDerived.NatIso
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing

/-!
# Ordinary right-derived cohomology under an exact reflective localization

Let `L : E ⥤ D` be left adjoint to a fully faithful `R : D ⥤ E`. If `L`
preserves finite limits, it is exact: finite colimits are preserved by its
adjunction. For every additive `F : C ⥤ E`, the coefficient map induced by the
original localization unit becomes an isomorphism after right derivation and
application of `L`. Its kernel and cokernel are killed by `L`. Thus the support
and cohomological dimension of the two right-derived families after localization
agree. No exactness of the inclusion `R` is required.

The higher right-derived objects of `R` itself are killed by `L`, because the
original counit identifies `R ⋙ L` with the identity functor on `D`.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD

namespace CategoryTheory.Adjunction

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : E ⥤ D} {R : D ⥤ E} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [R.Full] [R.Faithful] (adj : L ⊣ R)

include adj

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  (F : C ⥤ E) [F.Additive]

/-- The ordinary derived map of the original localization unit becomes an
isomorphism after applying the exact reflector, in every degree and at every object. -/
theorem rightDerived_localization_unit_map_isIso (n : ℕ) (X : C) :
    IsIso (L.map ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X)) := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  let α := whiskerLeft F adj.unit
  let β := whiskerRight α L
  letI : IsIso β := by
    change IsIso (whiskerLeft F (whiskerRight adj.unit L))
    infer_instance
  have hβ : IsIso ((NatTrans.rightDerived β n).app X) := by
    change IsIso ((NatIso.rightDerived (asIso β) n).hom.app X)
    infer_instance
  exact (Functor.rightDerived_mapped_coefficient_isIso_iff
    F (F ⋙ (L ⋙ R)) α L n X).mp hβ

/-- The maps obtained by deriving the original localization unit and then
applying the reflector form an isomorphism of functors. -/
theorem rightDerived_localization_unit_isIso (n : ℕ) :
    IsIso (whiskerRight (NatTrans.rightDerived (whiskerLeft F adj.unit) n) L) := by
  letI (X : C) : IsIso ((whiskerRight
      (NatTrans.rightDerived (whiskerLeft F adj.unit) n) L).app X) :=
    adj.rightDerived_localization_unit_map_isIso F n X
  exact NatIso.isIso_of_isIso_app _

/-- The kernel of the ordinary derived localization-unit map is killed by
the exact reflector, in every degree. -/
theorem rightDerived_localization_unit_kernel_isZero (n : ℕ) (X : C) :
    IsZero (L.obj (kernel ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X))) := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  let φ := (NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X
  letI : IsIso (L.map φ) := adj.rightDerived_localization_unit_map_isIso F n X
  have hι : L.map (kernel.ι φ) = 0 := by
    apply (cancel_mono (L.map φ)).mp
    rw [← L.map_comp, kernel.condition, Functor.map_zero, zero_comp]
  exact IsZero.of_mono_eq_zero (L.map (kernel.ι φ)) hι

/-- The cokernel of the ordinary derived localization-unit map is killed by
the exact reflector, in every degree. -/
theorem rightDerived_localization_unit_cokernel_isZero (n : ℕ) (X : C) :
    IsZero (L.obj (cokernel ((NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X))) := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  let φ := (NatTrans.rightDerived (whiskerLeft F adj.unit) n).app X
  letI : IsIso (L.map φ) := adj.rightDerived_localization_unit_map_isIso F n X
  have hπ : L.map (cokernel.π φ) = 0 := by
    apply (cancel_epi (L.map φ)).mp
    rw [← L.map_comp, cokernel.condition, Functor.map_zero, comp_zero]
  exact IsZero.of_epi_eq_zero (L.map (cokernel.π φ)) hπ

/-- The ordinary right-derived families of `F` and of its reflected coefficient
functor have the same support after applying the exact reflector. -/
theorem rightDerived_localized_support_unit :
    FunctorFamily.support (fun n => F.rightDerived n ⋙ L) =
      FunctorFamily.support (fun n => (F ⋙ (L ⋙ R)).rightDerived n ⋙ L) := by
  apply FunctorFamily.support_natIso
  intro n
  letI := adj.rightDerived_localization_unit_isIso F n
  exact asIso (whiskerRight (NatTrans.rightDerived (whiskerLeft F adj.unit) n) L)

/-- Uniform upper bounds for the two ordinary right-derived families agree
after applying the exact reflector. -/
theorem rightDerived_localized_vanishesAbove_unit_iff (d : ℕ) :
    FunctorFamily.VanishesAbove (fun n => F.rightDerived n ⋙ L) d ↔
      FunctorFamily.VanishesAbove (fun n => (F ⋙ (L ⋙ R)).rightDerived n ⋙ L) d := by
  apply FunctorFamily.vanishesAbove_natIso_iff
  intro n
  letI := adj.rightDerived_localization_unit_isIso F n
  exact asIso (whiskerRight (NatTrans.rightDerived (whiskerLeft F adj.unit) n) L)

/-- The top nonzero ordinary derived degree after localization is preserved
by the original reflected-coefficient unit. -/
theorem rightDerived_localized_hasDimension_unit_iff (d : ℕ) :
    FunctorFamily.HasDimension (fun n => F.rightDerived n ⋙ L) d ↔
      FunctorFamily.HasDimension (fun n => (F ⋙ (L ⋙ R)).rightDerived n ⋙ L) d := by
  apply FunctorFamily.hasDimension_natIso_iff
  intro n
  letI := adj.rightDerived_localization_unit_isIso F n
  exact asIso (whiskerRight (NatTrans.rightDerived (whiskerLeft F adj.unit) n) L)

omit [HasInjectiveResolutions C] in
/-- Higher ordinary right-derived objects of the fully faithful inclusion are
killed by the exact reflector, uniformly on all objects of `D`. -/
theorem rightDerived_inclusion_localized_vanishesAbove_zero [EnoughInjectives D] :
    FunctorFamily.VanishesAbove (fun n => R.rightDerived n ⋙ L) 0 := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  let e : R ⋙ L ≅ 𝟭 D := asIso adj.counit
  have h : FunctorFamily.VanishesAbove (R ⋙ L).rightDerived 0 :=
    (FunctorFamily.vanishesAbove_natIso_iff (fun n => NatIso.rightDerived e n) 0).mpr
      (Functor.rightDerived_vanishesAbove_zero_of_exact (𝟭 D))
  exact (FunctorFamily.vanishesAbove_natIso_iff (fun n => R.rightDerivedCompIso L n) 0).mp h

end CategoryTheory.Adjunction
