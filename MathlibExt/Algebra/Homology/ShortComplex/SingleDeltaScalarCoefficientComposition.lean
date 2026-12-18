/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaExactChartTransport
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Scalar and iterated coefficient laws for the original intrinsic connecting map

Integer scalars act through the native additive single and shift functors.
More general coefficients are actual natural transformations between exact
functors. Their vertical composition and source composition give original
sequence maps and native δ squares. This introduces no scalar ring action
for an arbitrary noncommutative coefficient ring or replacement δ factory.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC tC uD vD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{tC} C]
  {S : ShortComplex C} (hS : S.ShortExact)

/-- **Integer scalars form an actual coefficient endomorphism of the identity functor.**
For abelian C and n:ℤ, its component at X is n•idX. Preadditive scalar
composition gives the naturality square for every actual f:X→Y. This uses
only the canonical integer action and assumes no noncommutative C-linearity.

Source: derived here.
-/
def singleDeltaIntegerCoefficient (n : ℤ) : 𝟭 C ⟶ 𝟭 C where
  app X := n • 𝟙 X
  naturality X Y f := by
    simp only [Functor.id_map, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

/-- **The original native δ commutes with every integer scalar at its endpoints.**
For genuine hS and n:ℤ, use the actual coefficient transformation
singleDeltaIntegerCoefficient n. Its native connecting square is
δS;single(n•idS₁)[1]=single(n•idS₃);δS, retaining the original shift +1.

Source: derived here.
-/
theorem singleDelta_integer_scalar (n : ℤ) :
    hS.singleδ ≫ ((singleFunctor C 0).map (n • 𝟙 S.X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor C 0).map (n • 𝟙 S.X₃) ≫ hS.singleδ := by
  simpa only [ShortComplex.map_id, singleDeltaIntegerCoefficient] using
    (singleDelta_exact_coefficient_naturality (F := 𝟭 C) (G := 𝟭 C)
      hS (singleDeltaIntegerCoefficient n))

/-- **The same integer scalar square holds in arbitrary actual endpoint charts.**
For genuine S and b₁:S.X₁≅K,b₃:S.X₃≅Q, transport the integer
endpoint maps through those charts. They intertwine the charted intrinsic δ;
the map still represents the same original sequence extension.

Source: derived here.
-/
theorem singleDeltaInCharts_integer_scalar {K Q : C}
    (b₁ : S.X₁ ≅ K) (b₃ : S.X₃ ≅ Q) (n : ℤ) :
    singleDeltaInCharts hS b₁ b₃ ≫
        ((singleFunctor C 0).map (b₁.inv ≫ (n • 𝟙 S.X₁) ≫ b₁.hom))⟦(1 : ℤ)⟧' =
      (singleFunctor C 0).map (b₃.inv ≫ (n • 𝟙 S.X₃) ≫ b₃.hom) ≫
        singleDeltaInCharts hS b₁ b₃ := by
  simpa only [ShortComplex.map_id, singleDeltaIntegerCoefficient] using
    (singleDeltaInCharts_exact_coefficient_naturality (F := 𝟭 C) (G := 𝟭 C)
      hS (singleDeltaIntegerCoefficient n) b₁ b₃ b₁ b₃)

section CoefficientComposition

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- **Vertical coefficient composition gives the same native original δ square.**
For actual τ:F→G and υ:G→H between additive exact functors, the composite
endpoint coefficients are τSᵢ;υSᵢ. The intrinsic connecting maps of S.map F
and S.map H satisfy the direct native square with these coefficients. No
independence or invertibility of τ or υ is required.

Source: derived here.
-/
theorem singleDelta_exact_coefficient_comp (τ : F ⟶ G) (υ : G ⟶ H) :
    (hS.map_of_exact F).singleδ ≫
        ((singleFunctor D 0).map (τ.app S.X₁ ≫ υ.app S.X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map (τ.app S.X₃ ≫ υ.app S.X₃) ≫
        (hS.map_of_exact H).singleδ := by
  simpa only [NatTrans.comp_app] using
    singleDelta_exact_coefficient_naturality hS (τ ≫ υ)

/-- **Composed source squares and coefficients retain the original composed endpoint maps.**
For genuine S,T,U, actual φ:S→T,ψ:T→U and τ:F→G,υ:G→H,
combine φ;ψ and τ;υ in the native joint δ square. Its first endpoint
is F(φ₁;ψ₁);τU₁;υU₁ and its third endpoint is the analogous original map.
This direct statement keeps every source and coefficient order explicit.

Source: derived here.
-/
theorem singleDelta_joint_source_coefficient_comp
    {T U : ShortComplex C} (hT : T.ShortExact) (hU : U.ShortExact)
    (φ : S ⟶ T) (ψ : T ⟶ U) (τ : F ⟶ G) (υ : G ⟶ H) :
    (hS.map_of_exact F).singleδ ≫
        ((singleFunctor D 0).map
          (F.map (φ.τ₁ ≫ ψ.τ₁) ≫ τ.app U.X₁ ≫ υ.app U.X₁))⟦(1 : ℤ)⟧' =
      (singleFunctor D 0).map
          (F.map (φ.τ₃ ≫ ψ.τ₃) ≫ τ.app U.X₃ ≫ υ.app U.X₃) ≫
        (hU.map_of_exact H).singleδ := by
  simpa only [ShortComplex.Hom.comp, NatTrans.comp_app, Category.assoc] using
    singleDelta_joint_exact_naturality hS hU (φ ≫ ψ) (τ ≫ υ)

/-- **An exact coefficient natural isomorphism transports zero detection in both directions.**
For actual e:F≅G and genuine S, the native δ of S.map F is zero iff that
of S.map G is zero. The coefficient endpoint components are actual isomorphisms;
pre- and postcomposition cancel in the native coefficient naturality square.

Source: derived here.
-/
theorem singleDelta_exact_coefficient_iso_eq_zero_iff (e : F ≅ G) :
    (hS.map_of_exact F).singleδ = 0 ↔ (hS.map_of_exact G).singleδ = 0 := by
  have hn := singleDelta_exact_coefficient_naturality hS e.hom
  constructor
  · intro hz
    have he : (singleFunctor D 0).map (e.hom.app S.X₃) ≫
        (hS.map_of_exact G).singleδ = 0 := by
      rw [← hn, hz, zero_comp]
    exact (cancel_epi ((singleFunctor D 0).map (e.hom.app S.X₃))).mp
      (by simpa only [comp_zero] using he)
  · intro hz
    have he : (hS.map_of_exact F).singleδ ≫
        ((singleFunctor D 0).map (e.hom.app S.X₁))⟦(1 : ℤ)⟧' = 0 := by
      rw [hn, hz, comp_zero]
    exact (cancel_mono (((singleFunctor D 0).map (e.hom.app S.X₁))⟦(1 : ℤ)⟧')).mp
      (by simpa only [zero_comp] using he)

end CoefficientComposition

end CategoryTheory.ShortComplex
