/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitRoosBoundaryCoordinates

/-!
# Compatible maps of original split-product Roos coordinates

An actual map between short complexes of inverse systems induces the same
positive Roos boundary square regardless of the component splittings chosen on
either side. This includes compatible coefficient maps of module systems.

The first-product representatives may differ. Their difference becomes zero in
the actual Roos cokernel. The resulting coordinate square is linear over the
testing object's opposite endomorphism ring, and is natural under changes of the
testing object. The published provider's exact-product and limit contexts remain explicit.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **Actual source and compatible coefficient maps preserve the positive coordinates.**
For \(\mu:S\to S'\), component splittings \(h,h'\), and coherent
\(x:U\to\lim S.X_3\), the coordinate followed by \(\lim^1\mu_1\) is the
coordinate of \(\lim\mu_3\circ x\). The chosen splittings need not commute with
\(\mu\); the published positive Roos boundary is natural in the original sequence.

Source: derived here. -/
theorem sequentialSplitBoundaryCoordinate_naturality
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    (U : C) (x : U ⟶ limit S.X₃) :
    sequentialSplitBoundaryCoordinate S h U x ≫ sequentialLimOneMap μ.τ₁ =
      sequentialSplitBoundaryCoordinate S' h' U (x ≫ limMap μ.τ₃) := by
  rw [sequentialSplitBoundaryCoordinate_apply, sequentialSplitBoundaryCoordinate_apply,
    Category.assoc, sequentialRoosConnecting_naturality, ← Category.assoc]

/-- **Testing-object precomposition preserves the same actual coordinate.**
For \(u:V\to U\) and \(x:U\to\lim S.X_3\), the coordinate of \(x\circ u\)
is \(u\) followed by the coordinate of \(x\). This retains all original split
maps and the displayed native exact-product and limit contexts.

Source: derived here. -/
theorem sequentialSplitBoundaryCoordinate_precompose
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    sequentialSplitBoundaryCoordinate S h V (u ≫ x) =
      u ≫ sequentialSplitBoundaryCoordinate S h U x := by
  rw [sequentialSplitBoundaryCoordinate_apply, sequentialSplitBoundaryCoordinate_apply,
    Category.assoc]

/-- **The coordinate naturality square is endomorphism-linear.** For actual
\(\mu:S\to S'\), arbitrary component splittings, and fixed testing object \(U\),
the two linear maps from \(\operatorname{Hom}(U,\lim S.X_3)\) to
\(\operatorname{Hom}(U,\lim^1_{\mathrm{Roos}}S'.X_1)\) agree. Its sides are native
coyoneda maps of the original limit and Roos maps. All displayed contexts are retained.

Source: derived here. -/
theorem sequentialSplitBoundaryCoordinate_linear_naturality
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S') (U : C) :
    (((preadditiveCoyonedaObj U).map (sequentialLimOneMap μ.τ₁)).hom).comp
        (sequentialSplitBoundaryCoordinate S h U) =
      (sequentialSplitBoundaryCoordinate S' h' U).comp
        (((preadditiveCoyonedaObj U).map (limMap μ.τ₃)).hom) := by
  apply LinearMap.ext
  intro x
  exact sequentialSplitBoundaryCoordinate_naturality μ h h' U x

/-- **Compatible maps change the representative by a zero actual cokernel class.**
For actual \(\mu:S\to S'\), chosen component splittings, and coherent \(x\),
the transported first-product representative and the representative of its limit
image have the same original Roos cokernel class. Their difference composes to zero
with the native cokernel projection. All displayed provider contexts are retained.

Source: derived here. -/
theorem sequentialSplitBoundaryRepresentative_difference_cokernel_zero
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    {U : C} (x : U ⟶ limit S.X₃) :
    (sequentialSplitBoundaryRepresentative S h x ≫ sequentialProductMap μ.τ₁ -
      sequentialSplitBoundaryRepresentative S' h' (x ≫ limMap μ.τ₃)) ≫
        sequentialLimOneπ S'.X₁ = 0 := by
  rw [Preadditive.sub_comp, Category.assoc, ← sequentialLimOneπ_comp_map,
    ← Category.assoc, ← sequentialSplitBoundaryRepresentative_connecting,
    ← sequentialSplitBoundaryRepresentative_connecting,
    Category.assoc, sequentialRoosConnecting_naturality, ← Category.assoc, sub_self]

/-- **Changing component splitting changes no actual cokernel class.**
For two splittings of the same original \(S\), the difference of the two
first-product representatives lies in the kernel of the native Roos projection.
The testing object and coherent morphism are arbitrary, and all displayed contexts remain.

Source: derived here. -/
theorem sequentialSplitBoundaryRepresentative_choice_difference_zero
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h h' : SequentialObjectwiseSplitting S)
    {U : C} (x : U ⟶ limit S.X₃) :
    (sequentialSplitBoundaryRepresentative S h x -
      sequentialSplitBoundaryRepresentative S h' x) ≫ sequentialLimOneπ S.X₁ = 0 := by
  rw [Preadditive.sub_comp, ← sequentialSplitBoundaryRepresentative_connecting,
    ← sequentialSplitBoundaryRepresentative_connecting, sub_self]

/-- **Compatible source maps commute with testing-object changes on coordinates.**
For actual \(\mu:S\to S'\), chosen splittings, \(u:V\to U\), and coherent \(x\),
the result is the same original morphism in either order. No commutation of the
chosen splitting data with the source map is required.
The displayed native exact-product and limit contexts are retained.

Source: derived here. -/
theorem sequentialSplitBoundaryCoordinate_source_target_interchange
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    u ≫ (sequentialSplitBoundaryCoordinate S h U x ≫ sequentialLimOneMap μ.τ₁) =
      sequentialSplitBoundaryCoordinate S' h' V ((u ≫ x) ≫ limMap μ.τ₃) := by
  rw [sequentialSplitBoundaryCoordinate_naturality,
    ← sequentialSplitBoundaryCoordinate_precompose, Category.assoc]

end CategoryTheory.Limits
