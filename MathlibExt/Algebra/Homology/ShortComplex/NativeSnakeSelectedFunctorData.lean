/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Selected finite preservation data for a native snake diagram

Let \(C,E\) be abelian categories and let \(F:C\to E\) preserve zero morphisms.
For an actual native snake input \(S\), retain preservation of its three
vertical kernels and cokernels. Retain exactness of the two mapped middle rows,
the required mapped epi and mono, and epimorphicity of the mapped primitive
pullback projection.

These are conditions on actual input diagrams and morphisms. They contain no
connecting-map equality or proposed output isomorphism. Finite-exact additive
functors satisfy them; no countable-limit preservation is required.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uE} [Category.{vE} E] [Abelian E]

/-- **Actual selected preservation of a native snake diagram.** Let \(S\)
be a native snake input in \(C\), and \(F:C\to E\) preserve zero morphisms.
Write \(a_i=S.v_{12}.\tau_i\). Retain the six actual finite preservation facts
\[
F(\ker a_i)\cong\ker F(a_i),\qquad
F(\operatorname{coker}a_i)\cong\operatorname{coker}F(a_i),\quad i=1,2,3,
\]
as native preservation classes. The mapped two middle rows are exact,
\(F(S.L_1.g)\) is epic, \(F(S.L_2.f)\) is monic, and the mapped original
pullback second projection is epic. No boundary square is a field.

Source: derived here. -/
structure MapsSelectedRows (S : SnakeInput C) (F : C ⥤ E) [F.PreservesZeroMorphisms] : Prop where
  kernel₁ : PreservesLimit (parallelPair S.v₁₂.τ₁ 0) F
  kernel₂ : PreservesLimit (parallelPair S.v₁₂.τ₂ 0) F
  kernel₃ : PreservesLimit (parallelPair S.v₁₂.τ₃ 0) F
  cokernel₁ : PreservesColimit (parallelPair S.v₁₂.τ₁ 0) F
  cokernel₂ : PreservesColimit (parallelPair S.v₁₂.τ₂ 0) F
  cokernel₃ : PreservesColimit (parallelPair S.v₁₂.τ₃ 0) F
  middle₁_exact : (S.L₁.map F).Exact
  middle₂_exact : (S.L₂.map F).Exact
  middle₁_epi : Epi (F.map S.L₁.g)
  middle₂_mono : Mono (F.map S.L₂.f)
  primitive_epi : Epi (F.map (pullback.snd S.L₁.g S.v₀₁.τ₃ : S.P ⟶ S.L₀.X₃))

/-- **Finite-exact additive functors supply the selected data.** For abelian
\(C,E\), an additive functor \(F:C\to E\) preserving finite limits and
finite colimits has the actual selected preservation data for every native
snake input \(S\):
\[
\operatorname{MapsSelectedRows}(S,F).
\]
The required epimorphic primitive projection is a pullback of the original
middle-row epimorphism; no infinite exactness condition is used.

Source: derived here. -/
theorem MapsSelectedRows.of_finiteExact (S : SnakeInput C) (F : C ⥤ E)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    MapsSelectedRows S F where
  kernel₁ := by infer_instance
  kernel₂ := by infer_instance
  kernel₃ := by infer_instance
  cokernel₁ := by infer_instance
  cokernel₂ := by infer_instance
  cokernel₃ := by infer_instance
  middle₁_exact := S.L₁_exact.map F
  middle₂_exact := S.L₂_exact.map F
  middle₁_epi := by infer_instance
  middle₂_mono := by infer_instance
  primitive_epi := by infer_instance

end CategoryTheory.ShortComplex.SnakeInput
