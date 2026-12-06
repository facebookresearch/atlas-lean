/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MixedCoefficientCokernel
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientCovariantComplex
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# The mixed coefficient Hom snake input

Projectivity of the actual source object `X` earns surjectivity of
`Hom(X, S₂) → Hom(X, S₃)` for the supplied short exact sequence. The lower
row is `Hom(F X, G S₁) → Hom(F X, G S₂) → Hom(F X, G S₃)`; its first map is
monic and its middle is exact by the native Hom/Ext sequence. No
projectivity of `F X` is required.

The coefficient transformation gives the actual vertical map of these
rows. Native kernels and cokernels of this map produce a native snake input.
The source and target Ext universes remain separate before their native
lifts. The snake's cokernel terms are identified with the existing mixed
quotients by their actual universal properties.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups in abelian categories
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian

universe uC vC uD vD eC eD

namespace CategoryTheory.Abelian.Ext.FunctorImageCokernel

section RawHom

variable {A : Type uC} [Category.{vC} A] [Abelian A] [HasExt.{eC} A]

/-- The native homogeneous Hom complex, written with the canonical degree-zero Ext maps. -/
def covariantHomComplex (Z : A) (S : ShortComplex A) : ShortComplex AddCommGrpCat.{eC} :=
  ShortComplex.mk (AddCommGrpCat.ofHom ((Ext.mk₀ S.f).postcomp Z (add_zero 0)))
    (AddCommGrpCat.ofHom ((Ext.mk₀ S.g).postcomp Z (add_zero 0))) (by
      apply AddCommGrpCat.ext
      intro z
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, S.zero,
        Ext.mk₀_zero, Ext.comp_zero])

/-- Native exactness of the Hom complex of an actual short exact sequence. -/
theorem covariantHomComplex_exact (Z : A) {S : ShortComplex A} (hS : S.ShortExact) :
    (covariantHomComplex Z S).Exact :=
  Ext.covariant_sequence_exact₂' Z hS 0

/-- Projectivity of the source object earns the required final epimorphism. -/
theorem covariantHomComplex_g_epi (Z : A) [Projective Z]
    {S : ShortComplex A} (hS : S.ShortExact) : Epi (covariantHomComplex Z S).g := by
  haveI := hS.epi_g
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro z
  let f : Z ⟶ S.X₃ := Ext.addEquiv₀ z
  refine ⟨Ext.mk₀ (Projective.factorThru f S.g), ?_⟩
  change (Ext.mk₀ (Projective.factorThru f S.g)).comp (Ext.mk₀ S.g) (add_zero 0) = z
  rw [Ext.mk₀_comp_mk₀, Projective.factorThru_comp]
  exact Ext.mk₀_addEquiv₀_apply z

/-- The first Hom map is monic because the first map of the supplied sequence is monic. -/
theorem covariantHomComplex_f_mono (Z : A) {S : ShortComplex A} (hS : S.ShortExact) :
    Mono (covariantHomComplex Z S).f := by
  haveI := hS.mono_f
  exact Ext.mono_postcomp_mk₀_of_mono Z S.f

end RawHom

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{eC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{eD} D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {S : ShortComplex C} (hS : S.ShortExact) (X : C) (α : F ⟶ G)

/-- The actual map from the source Hom row to the mixed coefficient Hom row. -/
def mixedHomRowMap :
    (covariantHomComplex X S).map
        AddCommGrpCat.uliftFunctor.{max eC eD, eC} ⟶
      (covariantHomComplex (F.obj X) (S.map G)).map
        AddCommGrpCat.uliftFunctor.{max eC eD, eD} where
  τ₁ := (mixedLiftedArrow α X S.X₁ 0).hom
  τ₂ := (mixedLiftedArrow α X S.X₂ 0).hom
  τ₃ := (mixedLiftedArrow α X S.X₃ 0).hom
  comm₁₂ := by
    apply AddCommGrpCat.ext
    intro z
    apply ULift.ext
    change ((z.down.mapExactFunctor F).comp (Ext.mk₀ (α.app S.X₁)) (add_zero 0)).comp
      (Ext.mk₀ (G.map S.f)) (add_zero 0) =
      ((z.down.comp (Ext.mk₀ S.f) (add_zero 0)).mapExactFunctor F).comp
        (Ext.mk₀ (α.app S.X₂)) (add_zero 0)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, α.naturality S.f]
  comm₂₃ := by
    apply AddCommGrpCat.ext
    intro z
    apply ULift.ext
    change ((z.down.mapExactFunctor F).comp (Ext.mk₀ (α.app S.X₂)) (add_zero 0)).comp
      (Ext.mk₀ (G.map S.g)) (add_zero 0) =
      ((z.down.comp (Ext.mk₀ S.g) (add_zero 0)).mapExactFunctor F).comp
        (Ext.mk₀ (α.app S.X₃)) (add_zero 0)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, α.naturality S.g]

/-- The native snake input earned from the source projectivity and the actual coefficient row map. -/
def mixedHomSnake [Projective X] : ShortComplex.SnakeInput AddCommGrpCat.{max eC eD} where
  L₀ := kernel (mixedHomRowMap (S := S) X α)
  L₁ := (covariantHomComplex X S).map AddCommGrpCat.uliftFunctor.{max eC eD, eC}
  L₂ := (covariantHomComplex (F.obj X) (S.map G)).map
    AddCommGrpCat.uliftFunctor.{max eC eD, eD}
  L₃ := cokernel (mixedHomRowMap (S := S) X α)
  v₀₁ := kernel.ι (mixedHomRowMap (S := S) X α)
  v₁₂ := mixedHomRowMap (S := S) X α
  v₂₃ := cokernel.π (mixedHomRowMap (S := S) X α)
  w₀₂ := kernel.condition _
  w₁₃ := cokernel.condition _
  h₀ := kernelIsKernel _
  h₃ := cokernelIsCokernel _
  L₁_exact := (covariantHomComplex_exact X hS).map_of_exact _
  epi_L₁_g := by
    haveI := covariantHomComplex_g_epi X hS
    change Epi (AddCommGrpCat.uliftFunctor.map (covariantHomComplex X S).g)
    infer_instance
  L₂_exact := (covariantHomComplex_exact (F.obj X) (hS.map_of_exact G)).map_of_exact _
  mono_L₂_f := by
    haveI := covariantHomComplex_f_mono (F.obj X) (hS.map_of_exact G)
    change Mono (AddCommGrpCat.uliftFunctor.map (covariantHomComplex (F.obj X) (S.map G)).f)
    infer_instance

/-- The first snake cokernel term is the actual mixed coefficient quotient, with its projection equation earned by cokernel uniqueness. -/
def mixedHomSnakeFirstQuotientIso [Projective X] :
    (mixedHomSnake hS X α).L₃.X₁ ≅
      AddCommGrpCat.of (ULift.{max eC eD} (MixedCokernel α X S.X₁ 0)) :=
  (mixedHomSnake hS X α).h₃τ₁.coconePointUniqueUpToIso
    (mixedLiftedCoforkIsColimit α X S.X₁ 0)

/-- The middle snake cokernel term has the same canonical source-image quotient interpretation. -/
def mixedHomSnakeMiddleQuotientIso [Projective X] :
    (mixedHomSnake hS X α).L₃.X₂ ≅
      AddCommGrpCat.of (ULift.{max eC eD} (MixedCokernel α X S.X₂ 0)) :=
  (mixedHomSnake hS X α).h₃τ₂.coconePointUniqueUpToIso
    (mixedLiftedCoforkIsColimit α X S.X₂ 0)

/-- The third snake cokernel term uses the actual third endpoint, without an assumed diagonal comparison. -/
def mixedHomSnakeLastQuotientIso [Projective X] :
    (mixedHomSnake hS X α).L₃.X₃ ≅
      AddCommGrpCat.of (ULift.{max eC eD} (MixedCokernel α X S.X₃ 0)) :=
  (mixedHomSnake hS X α).h₃τ₃.coconePointUniqueUpToIso
    (mixedLiftedCoforkIsColimit α X S.X₃ 0)

/-- The actual connecting map from the vertical third kernel to the mixed quotient, normalized by the native cokernel universal property. -/
def mixedHomSnakeBoundary [Projective X] :
    (mixedHomSnake hS X α).L₀.X₃ ⟶
      AddCommGrpCat.of (ULift.{max eC eD} (MixedCokernel α X S.X₁ 0)) :=
  (mixedHomSnake hS X α).δ ≫ (mixedHomSnakeFirstQuotientIso hS X α).hom

end CategoryTheory.Abelian.Ext.FunctorImageCokernel
