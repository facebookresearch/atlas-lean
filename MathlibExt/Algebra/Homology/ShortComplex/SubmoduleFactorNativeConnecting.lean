/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.RelativeSubmoduleQuotientSequenceNaturality
public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaSplittingDetection
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Native connecting morphisms of nested-submodule sequences

The connecting map is native `singleδ` of the earned factor sequence. Original
filtration-preserving coefficient maps give its naturality and composition.
The concrete relative quotient reads the same boundary through the earned
kernel equivalence. The existing native splitting detector applies to the
original factor row; no second connecting-map definition is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR v t

namespace CategoryTheory.ShortComplex

variable {R : Type uR} [Ring R] [HasDerivedCategory.{t} (ModuleCat.{v} R)]
  {M N O : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
  [Module R M] [Module R N] [Module R O]
  {P Q : Submodule R M} {P' Q' : Submodule R N} {P'' Q'' : Submodule R O}

/-- **An original filtration-preserving coefficient map gives the native positive boundary square.**
For `f:M→N`, the first map is its actual restriction between factor kernels
and the last map is native `Q.mapQ Q' f`. Both rows are earned short exact.

Source: derived here.
-/
theorem submoduleFactorRow_singleDelta_naturality (h : P ≤ Q) (h' : P' ≤ Q')
    (f : M →ₗ[R] N) (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    (submoduleFactorRow_shortExact h).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap h h' f hP hQ)))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map (ModuleCat.ofHom (Q.mapQ Q' f hQ)) ≫
        (submoduleFactorRow_shortExact h').singleδ :=
  ((submoduleFactorRow_shortExact h).singleTriangle.map
    (submoduleFactorRow_shortExact h') (submoduleFactorRowMap h h' f hP hQ)).comm₃.symm

/-- **The native boundary square respects successive original coefficient maps.**
The left side retains both actual shifted kernel maps. The right side uses
the final quotient map of the original composite `g.comp f`.

Source: derived here.
-/
theorem submoduleFactorRow_singleDelta_comp
    (h : P ≤ Q) (h' : P' ≤ Q') (h'' : P'' ≤ Q'')
    (f : M →ₗ[R] N) (g : N →ₗ[R] O)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (gP : P' ≤ P''.comap g) (gQ : Q' ≤ Q''.comap g) :
    (submoduleFactorRow_shortExact h).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap h h' f hP hQ)))⟦(1 : ℤ)⟧' ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.factorKernelMap h' h'' g gP gQ)))⟦(1 : ℤ)⟧' =
      (singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Q.mapQ Q'' (g.comp f) (fun _ hx => gQ (hQ hx)))) ≫
        (submoduleFactorRow_shortExact h'').singleδ := by
  rw [← Category.assoc, submoduleFactorRow_singleDelta_naturality h h' f hP hQ,
    Category.assoc, submoduleFactorRow_singleDelta_naturality h' h'' g gP gQ,
    ← Category.assoc, ← Functor.map_comp]
  exact congrArg (fun f => (singleFunctor (ModuleCat.{v} R) 0).map f ≫
    (submoduleFactorRow_shortExact h'').singleδ)
    (ModuleCat.hom_ext (Submodule.mapQ_comp Q Q' Q'' f g hQ gQ)).symm

/-- **The concrete relative row reads the same original native factor boundary.**
The first comparison is the earned relative-kernel equivalence and the
final comparison is identity on the original quotient `M/Q`.

Source: derived here.
-/
theorem relativeSubmoduleRow_singleDelta_comparison (h : P ≤ Q) :
    (relativeSubmoduleRow_shortExact h).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).toLinearMap))⟦(1 : ℤ)⟧' =
      (submoduleFactorRow_shortExact h).singleδ := by
  have hn := ((relativeSubmoduleRow_shortExact h).singleTriangle.map
    (submoduleFactorRow_shortExact h) (relativeSubmoduleRowIso h).hom).comm₃.symm
  change (relativeSubmoduleRow_shortExact h).singleδ ≫
      ((singleFunctor (ModuleCat.{v} R) 0).map
        (ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).toLinearMap))⟦(1 : ℤ)⟧' =
    (singleFunctor (ModuleCat.{v} R) 0).map (𝟙 (ModuleCat.of R (M ⧸ Q))) ≫
      (submoduleFactorRow_shortExact h).singleδ at hn
  simpa only [Functor.map_id, Category.id_comp] using hn

/-- **The concrete relative boundary is the original factor boundary followed by
its inverse chart.**
The inverse is the earned relative-kernel equivalence, so no desired model
isomorphism or separately chosen boundary is assumed.

Source: derived here.
-/
theorem relativeSubmoduleRow_singleDelta_reader (h : P ≤ Q) :
    (relativeSubmoduleRow_shortExact h).singleδ =
      (submoduleFactorRow_shortExact h).singleδ ≫
        ((singleFunctor (ModuleCat.{v} R) 0).map
          (ModuleCat.ofHom
            (Submodule.relativeQuotientKernelEquiv h).symm.toLinearMap))⟦(1 : ℤ)⟧' := by
  have he : ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).toLinearMap ≫
      ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).symm.toLinearMap = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    exact (Submodule.relativeQuotientKernelEquiv h).symm_apply_apply q
  have hn := congrArg (fun f => f ≫
    ((singleFunctor (ModuleCat.{v} R) 0).map
      (ModuleCat.ofHom (Submodule.relativeQuotientKernelEquiv h).symm.toLinearMap))⟦(1 : ℤ)⟧')
    (relativeSubmoduleRow_singleDelta_comparison h)
  simpa only [Category.assoc, ← Functor.map_comp, he,
    Functor.map_id, Category.comp_id] using hn

/-- **The original factor boundary vanishes exactly when that factor row splits.**
This invokes the existing single-delta detector on the earned native row.
There is no flatness or ambient-module splitting assumption.

Source: derived here.
-/
theorem submoduleFactorRow_singleDelta_zero_iff_splitting (h : P ≤ Q) :
    (submoduleFactorRow_shortExact h).singleδ = 0 ↔
      Nonempty (submoduleFactorRow h).Splitting :=
  singleDelta_eq_zero_iff_splitting (submoduleFactorRow_shortExact h)

end CategoryTheory.ShortComplex
