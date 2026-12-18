/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeSnakeSelectedFunctorData

/-!
# The actual image of a native snake input under a selected exact functor

For abelian categories \(C,E\), map the four original rows and all three
vertical row morphisms through the native short-complex functor of \(F\).
Preservation of the three actual vertical kernel and cokernel diagrams proves
the two required outer universal properties componentwise.

The two mapped middle-row exactness hypotheses and actual mapped epi/mono
complete the native snake input. Its outer vertices are literally
\(F(S.L_0.X_i)\) and \(F(S.L_3.X_i)\), not substituted kernel or quotient models.
No preservation of countable diagrams or connecting-square premise is used.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : SnakeInput C) (F : C ⥤ E) [F.PreservesZeroMorphisms]
  (h : MapsSelectedRows S F)

/-- **The actual mapped native snake input.** For \(S\), a zero-preserving
\(F:C\to E\), and its actual selected preservation data \(h\), map all four
rows and three original vertical maps:
\[
(FS).L_i=F(S.L_i),\qquad (FS).v_{ij}=F(S.v_{ij}).
\]
The two outer universal properties follow from the three selected kernel and
cokernel preservation facts. The mapped middle exactness and actual epi/mono
are the supplied input-row properties; no output boundary is prescribed.

Source: derived here. -/
def mapSelected : SnakeInput E where
  L₀ := S.L₀.map F
  L₁ := S.L₁.map F
  L₂ := S.L₂.map F
  L₃ := S.L₃.map F
  v₀₁ := F.mapShortComplex.map S.v₀₁
  v₁₂ := F.mapShortComplex.map S.v₁₂
  v₂₃ := F.mapShortComplex.map S.v₂₃
  w₀₂ := by
    apply ShortComplex.Hom.ext
    · change F.map S.v₀₁.τ₁ ≫ F.map S.v₁₂.τ₁ = 0
      rw [← F.map_comp, S.w₀₂_τ₁, F.map_zero]
    · change F.map S.v₀₁.τ₂ ≫ F.map S.v₁₂.τ₂ = 0
      rw [← F.map_comp, S.w₀₂_τ₂, F.map_zero]
    · change F.map S.v₀₁.τ₃ ≫ F.map S.v₁₂.τ₃ = 0
      rw [← F.map_comp, S.w₀₂_τ₃, F.map_zero]
  w₁₃ := by
    apply ShortComplex.Hom.ext
    · change F.map S.v₁₂.τ₁ ≫ F.map S.v₂₃.τ₁ = 0
      rw [← F.map_comp, S.w₁₃_τ₁, F.map_zero]
    · change F.map S.v₁₂.τ₂ ≫ F.map S.v₂₃.τ₂ = 0
      rw [← F.map_comp, S.w₁₃_τ₂, F.map_zero]
    · change F.map S.v₁₂.τ₃ ≫ F.map S.v₂₃.τ₃ = 0
      rw [← F.map_comp, S.w₁₃_τ₃, F.map_zero]
  h₀ := by
    letI := h.kernel₁
    letI := h.kernel₂
    letI := h.kernel₃
    exact isLimitOfIsLimitπ _
      (isLimitForkMapOfIsLimit' F S.w₀₂_τ₁ S.h₀τ₁)
      (isLimitForkMapOfIsLimit' F S.w₀₂_τ₂ S.h₀τ₂)
      (isLimitForkMapOfIsLimit' F S.w₀₂_τ₃ S.h₀τ₃)
  h₃ := by
    letI := h.cokernel₁
    letI := h.cokernel₂
    letI := h.cokernel₃
    exact isColimitOfIsColimitπ _
      (isColimitCoforkMapOfIsColimit' F S.w₁₃_τ₁ S.h₃τ₁)
      (isColimitCoforkMapOfIsColimit' F S.w₁₃_τ₂ S.h₃τ₂)
      (isColimitCoforkMapOfIsColimit' F S.w₁₃_τ₃ S.h₃τ₃)
  L₁_exact := h.middle₁_exact
  epi_L₁_g := h.middle₁_epi
  L₂_exact := h.middle₂_exact
  mono_L₂_f := h.middle₂_mono

/-- **The mapped native primitive uses the actual original pullback.**
For \(S,F,h\), put \(P=S.P\), \(x_3=F(\operatorname{snd})\),
\(x_2=F(\operatorname{fst})\), and \(x_1=F(S.\phi_1)\). The original positive
primitive equations map to
\[
x_2(FS).L_1.g=x_3(FS).v_{01}.\tau_3,\qquad
x_1(FS).L_2.f=x_2(FS).v_{12}.\tau_2.
\]
The test object is \(F(P)\); it need not be the new chosen pullback.

Source: derived here. -/
theorem mapped_primitive_equations :
    F.map (pullback.fst S.L₁.g S.v₀₁.τ₃ : S.P ⟶ S.L₁.X₂) ≫
        (S.mapSelected F h).L₁.g =
      F.map (pullback.snd S.L₁.g S.v₀₁.τ₃ : S.P ⟶ S.L₀.X₃) ≫
        (S.mapSelected F h).v₀₁.τ₃ ∧
    F.map S.φ₁ ≫ (S.mapSelected F h).L₂.f =
      F.map (pullback.fst S.L₁.g S.v₀₁.τ₃ : S.P ⟶ S.L₁.X₂) ≫
        (S.mapSelected F h).v₁₂.τ₂ := by
  constructor
  · change F.map (pullback.fst _ _) ≫ F.map S.L₁.g =
      F.map (pullback.snd _ _) ≫ F.map S.v₀₁.τ₃
    rw [← F.map_comp, pullback.condition, F.map_comp]
  · change F.map S.φ₁ ≫ F.map S.L₂.f =
      F.map (pullback.fst _ _) ≫ F.map S.v₁₂.τ₂
    rw [← F.map_comp, S.φ₁_L₂_f, φ₂, F.map_comp]

/-- **An exact finite functor maps the actual native snake input.** For
abelian \(C,E\), additive \(F\) preserving finite limits and finite colimits,
\[
FS=\operatorname{mapSelected}(S,F).
\]
All selected input data are derived from the native finite preservation
classes. No infinite-limit preservation is required.

Source: derived here. -/
def mapFiniteExact (S : SnakeInput C) (F : C ⥤ E)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] : SnakeInput E :=
  S.mapSelected F (MapsSelectedRows.of_finiteExact S F)

end CategoryTheory.ShortComplex.SnakeInput
