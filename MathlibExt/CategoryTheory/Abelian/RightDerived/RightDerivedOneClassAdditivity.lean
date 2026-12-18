/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import MathlibExt.CategoryTheory.Abelian.RightDerived.RightDerivedOneClassCoordinates

/-!
# Additive coefficient actions on first-derived obstruction classes

For an original short exact sequence, the coefficient action on its first-derived
annihilator is additive in the actual natural transformation. The proof uses the
original mapped cokernel projection and the natural linear class coordinates.
It does not require a separate additivity theorem for all first-derived components.

The resulting additive homomorphism preserves integer scalar multiples. Its
restriction to the obstruction kernel is zero precisely when the original
coefficient cokernel map is zero, using one canonical testing object.
All coefficient maps and first-derived components remain the published maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G]

/-- **The zero coefficient gives the zero original cokernel map.** For
\(F,G:C\to D\) additive and left exact and any original short complex \(S\),
the native coefficient cokernel map of \(0:F\Rightarrow G\) is zero.
The categories have the displayed independent native contexts.

Source: derived here. -/
theorem rightDerivedOneCokernelCoefficient_zero (S : ShortComplex C) :
    nativeInjectiveCokernelCoefficient (0 : F ⟶ G) S = 0 := by
  apply (cancel_epi (cokernel.π (F.map S.g))).mp
  rw [nativeInjectiveCokernelCoefficient_projection, comp_zero]
  change (0 : F.obj S.X₃ ⟶ G.obj S.X₃) ≫ cokernel.π (G.map S.g) = 0
  exact zero_comp

/-- **Addition of actual coefficient transformations adds original cokernel maps.**
For \(\alpha,\beta:F\Rightarrow G\), the native map of \(\alpha+\beta\)
is the sum of their native cokernel maps for every original \(S\).
Both functors are additive and left exact in the displayed contexts.

Source: derived here. -/
theorem rightDerivedOneCokernelCoefficient_add (α β : F ⟶ G) (S : ShortComplex C) :
    nativeInjectiveCokernelCoefficient (α + β) S =
      nativeInjectiveCokernelCoefficient α S + nativeInjectiveCokernelCoefficient β S := by
  apply (cancel_epi (cokernel.π (F.map S.g))).mp
  rw [Preadditive.comp_add, nativeInjectiveCokernelCoefficient_projection,
    nativeInjectiveCokernelCoefficient_projection, nativeInjectiveCokernelCoefficient_projection]
  change (α.app S.X₃ + β.app S.X₃) ≫ cokernel.π (G.map S.g) =
    α.app S.X₃ ≫ cokernel.π (G.map S.g) + β.app S.X₃ ≫ cokernel.π (G.map S.g)
  exact Preadditive.add_comp _ _ _ _ _ _

/-- **The zero coefficient kills every first-derived obstruction class.**
For original short exact \(S\), its class map of \(0:F\Rightarrow G\) is zero
at every testing object \(T\). The assertion concerns the actual annihilator
module and uses the original cokernel coordinates. All native contexts are retained.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_zero (S : ShortComplex C)
    (hS : S.ShortExact) (T : D) :
    rightDerivedOneClassCoefficient (0 : F ⟶ G) S T = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨q, rfl⟩ := (F.rightDerivedOneClassLinearEquiv S hS T).surjective v
  change rightDerivedOneClassCoefficient (0 : F ⟶ G) S T
    (F.rightDerivedOneClassLinearEquiv S hS T q) = 0
  rw [← rightDerivedOneClassLinearEquiv_coefficient, rightDerivedOneCokernelCoefficient_zero,
    comp_zero, LinearEquiv.map_zero]

/-- **Coefficient addition is addition on the whole obstruction module.**
For original short exact \(S\) and actual \(\alpha,\beta:F\Rightarrow G\),
the first-derived class map of \(\alpha+\beta\) is the sum of the two class maps
at every \(T\). The coefficient functors are additive and left exact, with the
native contexts displayed above; no additivity of an unspecified derived model is assumed.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_add (α β : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) (T : D) :
    rightDerivedOneClassCoefficient (α + β) S T =
      rightDerivedOneClassCoefficient α S T + rightDerivedOneClassCoefficient β S T := by
  apply LinearMap.ext
  intro v
  obtain ⟨q, rfl⟩ := (F.rightDerivedOneClassLinearEquiv S hS T).surjective v
  change rightDerivedOneClassCoefficient (α + β) S T
      (F.rightDerivedOneClassLinearEquiv S hS T q) =
    rightDerivedOneClassCoefficient α S T (F.rightDerivedOneClassLinearEquiv S hS T q) +
      rightDerivedOneClassCoefficient β S T (F.rightDerivedOneClassLinearEquiv S hS T q)
  rw [← rightDerivedOneClassLinearEquiv_coefficient (α + β) S hS T q,
    ← rightDerivedOneClassLinearEquiv_coefficient α S hS T q,
    ← rightDerivedOneClassLinearEquiv_coefficient β S hS T q,
    rightDerivedOneCokernelCoefficient_add, Preadditive.comp_add, LinearEquiv.map_add]

/-- **Actual coefficient transport is an additive homomorphism.** For original
short exact \(S\) and testing object \(T\), the assignment
\(\alpha\mapsto R^1\alpha|_{\ker(R^1F(S.f)_*)}\) is additive.
Its codomain consists of linear maps over \(\operatorname{End}(T)^{\mathrm{op}}\).
The coefficient functors and categories have the displayed native contexts.

Source: derived here. -/
def rightDerivedOneClassCoefficientAddHom (S : ShortComplex C) (hS : S.ShortExact) (T : D) :
    (F ⟶ G) →+ (F.rightDerivedOneKernelClasses S T →ₗ[(End T)ᵐᵒᵖ]
      G.rightDerivedOneKernelClasses S T) where
  toFun α := rightDerivedOneClassCoefficient α S T
  map_zero' := rightDerivedOneClassCoefficient_zero S hS T
  map_add' α β := rightDerivedOneClassCoefficient_add α β S hS T

/-- **Negative coefficients negate the class map.** For actual
\(\alpha:F\Rightarrow G\), original short exact \(S\), and any \(T\),
transport by \(-\alpha\) is the negative of transport by \(\alpha\).
All displayed native and left-exact contexts are retained.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_neg (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) (T : D) :
    rightDerivedOneClassCoefficient (-α) S T = -rightDerivedOneClassCoefficient α S T :=
  (rightDerivedOneClassCoefficientAddHom S hS T).map_neg α

/-- **Natural scalar coefficients give natural scalar class actions.** For
\(n\in\mathbb N\), actual \(\alpha:F\Rightarrow G\), and original short exact \(S\),
transport by \(n\alpha\) is \(n\) times the class map of \(\alpha\) at every \(T\).
The coefficient functors and categories have the displayed native contexts.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_nsmul (n : ℕ) (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) (T : D) :
    rightDerivedOneClassCoefficient (n • α) S T =
      n • rightDerivedOneClassCoefficient α S T :=
  map_nsmul (rightDerivedOneClassCoefficientAddHom S hS T) n α

/-- **Integer scalar coefficients give integer scalar class actions.** For
\(z\in\mathbb Z\), actual \(\alpha:F\Rightarrow G\), and original short exact \(S\),
transport by \(z\alpha\) is \(z\) times transport by \(\alpha\) at every \(T\).
This includes negative scalars and retains all displayed native contexts.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_zsmul (z : ℤ) (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) (T : D) :
    rightDerivedOneClassCoefficient (z • α) S T =
      z • rightDerivedOneClassCoefficient α S T :=
  map_zsmul (rightDerivedOneClassCoefficientAddHom S hS T) z α

/-- **Derived coefficient addition on actual annihilated morphisms.** For
\(v:T\to R^1F(S.X_1)\) with \(R^1F(S.f)\circ v=0\), actual
\(\alpha,\beta:F\Rightarrow G\) satisfy
\(R^1(\alpha+\beta)\circ v=R^1\alpha\circ v+R^1\beta\circ v\).
The original \(S\) is short exact and all displayed native contexts are retained.

Source: derived here. -/
theorem rightDerivedOneCoefficient_add_on_kernel (α β : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) {T : D}
    (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    v ≫ (NatTrans.rightDerived (α + β) 1).app S.X₁ =
      v ≫ (NatTrans.rightDerived α 1).app S.X₁ +
        v ≫ (NatTrans.rightDerived β 1).app S.X₁ := by
  have h := congrArg (fun k => (k (⟨v, hv⟩ : F.rightDerivedOneKernelClasses S T)).val)
    (rightDerivedOneClassCoefficient_add α β S hS T)
  exact h

/-- **Derived integer coefficients on actual annihilated morphisms.** For
\(v:T\to R^1F(S.X_1)\) annihilated by the first-derived arrow, actual
\(z\in\mathbb Z\) and \(\alpha:F\Rightarrow G\) satisfy
\(R^1(z\alpha)\circ v=z(R^1\alpha\circ v)\).
The original sequence is short exact and both functors have the displayed contexts.

Source: derived here. -/
theorem rightDerivedOneCoefficient_zsmul_on_kernel (z : ℤ) (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) {T : D}
    (v : T ⟶ (F.rightDerived 1).obj S.X₁)
    (hv : v ≫ (F.rightDerived 1).map S.f = 0) :
    v ≫ (NatTrans.rightDerived (z • α) 1).app S.X₁ =
      z • (v ≫ (NatTrans.rightDerived α 1).app S.X₁) := by
  have h := congrArg (fun k => (k (⟨v, hv⟩ : F.rightDerivedOneKernelClasses S T)).val)
    (rightDerivedOneClassCoefficient_zsmul z α S hS T)
  exact h

/-- **One canonical testing object detects a zero coefficient obstruction map.**
For original short exact \(S\), transport by actual \(\alpha:F\Rightarrow G\)
is zero on classes tested by \(\operatorname{coker}(Fg)\) exactly when the original
coefficient cokernel map is zero. This tests the obstruction kernel itself.
Both functors have the displayed native and left-exact contexts.

Source: derived here. -/
theorem rightDerivedOneClassCoefficient_zero_iff_cokernel (α : F ⟶ G)
    (S : ShortComplex C) (hS : S.ShortExact) :
    rightDerivedOneClassCoefficient α S (cokernel (F.map S.g)) = 0 ↔
      nativeInjectiveCokernelCoefficient α S = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun k => k
      (F.rightDerivedOneClassLinearEquiv S hS (cokernel (F.map S.g)) (𝟙 _))) h
    change rightDerivedOneClassCoefficient α S (cokernel (F.map S.g))
      (F.rightDerivedOneClassLinearEquiv S hS (cokernel (F.map S.g)) (𝟙 _)) = 0 at hc
    rw [← rightDerivedOneClassLinearEquiv_coefficient, Category.id_comp] at hc
    apply (G.rightDerivedOneClassLinearEquiv S hS (cokernel (F.map S.g))).injective
    simpa only [LinearEquiv.map_zero] using hc
  · intro h
    apply LinearMap.ext
    intro v
    obtain ⟨q, rfl⟩ :=
      (F.rightDerivedOneClassLinearEquiv S hS (cokernel (F.map S.g))).surjective v
    change rightDerivedOneClassCoefficient α S (cokernel (F.map S.g))
      (F.rightDerivedOneClassLinearEquiv S hS (cokernel (F.map S.g)) q) = 0
    rw [← rightDerivedOneClassLinearEquiv_coefficient, h, comp_zero, LinearEquiv.map_zero]

end CategoryTheory.Functor
