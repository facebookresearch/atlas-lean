/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Exact functors retain the original native snake connecting map

An exact additive functor maps the four original rows of a native snake input.
Exactness and the original monic and epic faces supply the mapped kernel and
cokernel universal properties. The preserved pullback comparison identifies
the original lifting object. Its original projection characteristic then
determines the mapped native connecting morphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (S : SnakeInput C)

/-- **The actual mapped native snake diagram.**

For exact additive \(F:C\to D\), map the four original rows and their actual
vertical morphisms. The resulting \(\mathrm{mapExact}(F,S)\) is a native snake
input in \(D\), with original mapped kernel and cokernel faces.

Source: derived here.
-/
def mapExact : SnakeInput D where
  L₀ := S.L₀.map F
  L₁ := S.L₁.map F
  L₂ := S.L₂.map F
  L₃ := S.L₃.map F
  v₀₁ := F.mapShortComplex.map S.v₀₁
  v₁₂ := F.mapShortComplex.map S.v₁₂
  v₂₃ := F.mapShortComplex.map S.v₂₃
  w₀₂ := by
    rw [← F.mapShortComplex.map_comp, S.w₀₂, Functor.map_zero]
  w₁₃ := by
    rw [← F.mapShortComplex.map_comp, S.w₁₃, Functor.map_zero]
  h₀ := by
    apply ShortComplex.isLimitOfIsLimitπ
    · exact (KernelFork.isLimitMapConeEquiv _ (π₁ : ShortComplex D ⥤ D)).symm
        ((S.exact_C₁_up.map F).fIsKernel)
    · exact (KernelFork.isLimitMapConeEquiv _ (π₂ : ShortComplex D ⥤ D)).symm
        ((S.exact_C₂_up.map F).fIsKernel)
    · exact (KernelFork.isLimitMapConeEquiv _ (π₃ : ShortComplex D ⥤ D)).symm
        ((S.exact_C₃_up.map F).fIsKernel)
  h₃ := by
    apply ShortComplex.isColimitOfIsColimitπ
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ (π₁ : ShortComplex D ⥤ D)).symm
        ((S.exact_C₁_down.map F).gIsCokernel)
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ (π₂ : ShortComplex D ⥤ D)).symm
        ((S.exact_C₂_down.map F).gIsCokernel)
    · exact (CokernelCofork.isColimitMapCoconeEquiv _ (π₃ : ShortComplex D ⥤ D)).symm
        ((S.exact_C₃_down.map F).gIsCokernel)
  L₁_exact := S.L₁_exact.map F
  epi_L₁_g := by
    change Epi (F.map S.L₁.g)
    infer_instance
  L₂_exact := S.L₂_exact.map F
  mono_L₂_f := by
    change Mono (F.map S.L₂.f)
    infer_instance

/-- **The preserved original snake lifting object.**

For \(P_S=L_1.X_2\times_{L_1.X_3}L_0.X_3\), exactness gives the native comparison
\(F(P_S)\simeq P_{\mathrm{mapExact}(F,S)}\).

Source: derived here.
-/
def mapExactPullbackIso : F.obj S.P ≅ (mapExact F S).P :=
  PreservesPullback.iso F S.L₁.g S.v₀₁.τ₃

/-- **Original first projection of the preserved snake pullback.**

The comparison \(e\) satisfies \(\pi_1\circ e=F(\pi_1)\).

Source: derived here.
-/
@[reassoc]
theorem mapExactPullbackIso_hom_fst :
    (mapExactPullbackIso F S).hom ≫ pullback.fst _ _ = F.map (pullback.fst _ _) :=
  PreservesPullback.iso_hom_fst F S.L₁.g S.v₀₁.τ₃

/-- **Original second projection of the preserved snake pullback.**

The comparison \(e\) satisfies \(\pi_2\circ e=F(\pi_2)\).

Source: derived here.
-/
@[reassoc]
theorem mapExactPullbackIso_hom_snd :
    (mapExactPullbackIso F S).hom ≫ pullback.snd _ _ = F.map (pullback.snd _ _) :=
  PreservesPullback.iso_hom_snd F S.L₁.g S.v₀₁.τ₃

/-- **The preserved original snake lift into the second exact row.**

For the original native \(\phi_1:P_S\to L_2.X_1\), the preserved pullback
comparison satisfies \(\phi_1^{F(S)}\circ e=F(\phi_1^S)\).

Source: derived here.
-/
@[reassoc]
theorem mapExactPullbackIso_hom_φ₁ :
    (mapExactPullbackIso F S).hom ≫ (mapExact F S).φ₁ = F.map S.φ₁ := by
  haveI : Mono (F.map S.L₂.f) := inferInstance
  apply (cancel_mono (F.map S.L₂.f)).1
  change ((mapExactPullbackIso F S).hom ≫ (mapExact F S).φ₁) ≫
      (mapExact F S).L₂.f = F.map S.φ₁ ≫ F.map S.L₂.f
  rw [Category.assoc, (mapExact F S).φ₁_L₂_f, ← F.map_comp, S.φ₁_L₂_f]
  change (mapExactPullbackIso F S).hom ≫
      (pullback.fst _ _ ≫ F.map S.v₁₂.τ₂) =
    F.map (pullback.fst _ _ ≫ S.v₁₂.τ₂)
  rw [← Category.assoc, mapExactPullbackIso_hom_fst, F.map_comp]

/-- **Exact functors retain the actual original native snake connecting map.**

For exact additive \(F:C\to D\), the actual native connecting morphism satisfies
\(\delta_{\mathrm{mapExact}(F,S)}=F(\delta_S)\).

Source: derived here.
-/
theorem mapExact_δ : (mapExact F S).δ = F.map S.δ := by
  haveI : Epi (pullback.snd S.L₁.g S.v₀₁.τ₃) :=
    inferInstanceAs (Epi S.L₀'.g)
  haveI : Epi (F.map (pullback.snd S.L₁.g S.v₀₁.τ₃)) := inferInstance
  apply (cancel_epi (F.map (pullback.snd S.L₁.g S.v₀₁.τ₃))).1
  rw [← mapExactPullbackIso_hom_snd]
  rw [Category.assoc, (mapExact F S).snd_δ, ← Category.assoc,
    mapExactPullbackIso_hom_φ₁, ← F.map_comp, S.snd_δ]

end CategoryTheory.ShortComplex.SnakeInput
