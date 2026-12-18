/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.RegularPrincipalTensorKernelObstruction
public import MathlibExt.Algebra.Category.ModuleCat.EndHomTensorBocksteinNaturality

/-!
# Actual finite relation coefficient maps transport original End-Hom power layers

Actual relation End pairs give their original tensor quotient End maps.
An actual map of relation presentations intertwining coefficient End maps
gives the native integer-linear Hom postcomposition square. Published
End-Hom power and graded-row APIs retain this actual square in every power
and the existing scalar snake maps retain native Bockstein naturality.

The quotient objects have their actual raw tensor carrier height. No
endomorphism complex, noncommutative scalar-linear functor or desired
comparison factory is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe uR vM vP vN

namespace MathlibExt.FiniteRelationCoefficient

variable {R : Type uR} [CommRing R]
variable {M : Type vM} [AddCommGroup M] [Module R M]
variable {P P' : Type vP} [AddCommGroup P] [AddCommGroup P'] [Module R P] [Module R P']
variable {N N' : Type vN} [AddCommGroup N] [AddCommGroup N'] [Module R N] [Module R N']
variable {X : ModuleCat.{max vM vN} R}

/-- **The actual relation tensor action is the original categorical quotient End.**
The End is \(\operatorname{End.of}(T_x)\) on the original
\(Q_A=(M\otimes N)/J_{M,\operatorname{range}A}\).

**Context.** Only native conversion of the already-constructed
relation action to a module-category End is used; the raw carrier is \(\max(v_M,v_N)\).

Source: derived here. -/
def relationTensorCategoryEnd {A : P →ₗ[R] N} (x : relationEndPairs A) :
    End (ModuleCat.of R ((M ⊗[R] N) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range A))) :=
  End.of (ModuleCat.ofHom (tensorRelationEnd M x))

/-- **The actual presentation tensor map gives original integer-linear Hom transport.**
The map sends \(z:X\to Q_A\) to \(z\gg T_g:X\to Q_{A'}\).

**Context.** The original tensor presentation quotient map is used
by canonical integer-linear postcomposition, without an End-ring scalar-linearity premise.

Source: derived here. -/
def relationTensorHomMap (A : P →ₗ[R] N) (A' : P' →ₗ[R] N') (f : P →ₗ[R] P')
    (g : N →ₗ[R] N') (h : g.comp A = A'.comp f) :
    (X ⟶ ModuleCat.of R ((M ⊗[R] N) ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range A))) →ₗ[ℤ]
    (X ⟶ ModuleCat.of R ((M ⊗[R] N') ⧸
      TensorCoefficientQuotient.coefficientRange M (LinearMap.range A'))) :=
  CategoryTheory.Linear.rightComp ℤ X (ModuleCat.ofHom (tensorPresentationMap M A A' f g h))

/-- **The actual presentation Hom transport retains the original End operator square.**
If \(gb_x=b_y g\), then \(L_gP_{T_x}=P_{T_y}L_g\).

**Context.** Original relation tensor action naturality supplies the
actual categorical End intertwining equation; native Hom postcomposition retains it.

Source: derived here. -/
theorem relationTensorHomMap_operator_square (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f)
    (x : relationEndPairs A) (y : relationEndPairs A')
    (hg : g.comp (coefficientEnd x) = (coefficientEnd y).comp g) :
    (relationTensorHomMap (M := M) (X := X) A A' f g h).comp
        (EndHom.postOperator X (relationTensorCategoryEnd (M := M) x)) =
      (EndHom.postOperator X (relationTensorCategoryEnd (M := M) y)).comp
        (relationTensorHomMap A A' f g h) := by
  have hc : (relationTensorCategoryEnd (M := M) x).asHom ≫
      ModuleCat.ofHom (tensorPresentationMap M A A' f g h) =
      ModuleCat.ofHom (tensorPresentationMap M A A' f g h) ≫
        (relationTensorCategoryEnd (M := M) y).asHom := by
    apply ModuleCat.hom_ext
    exact tensorPresentationMap_action A A' f g h x y hg
  apply LinearMap.ext
  intro z
  change (z ≫ _) ≫ _ = (z ≫ _) ≫ _
  rw [Category.assoc, hc, ← Category.assoc]

/-- **Actual relation coefficient maps retain every original End-Hom power square.**
For every \(k\), one has \(L_gP_{T_x^k}=P_{T_y^k}L_g\).

**Context.** The actual original Hom operator square is proved above;
the published general End-Hom power-square API is reused without proof copying.

Source: derived here. -/
theorem relationTensorHomMap_power_square (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f)
    (x : relationEndPairs A) (y : relationEndPairs A')
    (hg : g.comp (coefficientEnd x) = (coefficientEnd y).comp g) (k : ℕ) :
    (relationTensorHomMap (M := M) (X := X) A A' f g h).comp
        (EndHom.postOperator X ((relationTensorCategoryEnd (M := M) x) ^ k)) =
      (EndHom.postOperator X ((relationTensorCategoryEnd (M := M) y) ^ k)).comp
        (relationTensorHomMap A A' f g h) :=
  EndHom.operatorSquare_powers _ _ _ (relationTensorHomMap_operator_square A A' f g h x y hg) k

/-- **Actual relation tensor maps retain the original graded native Bockstein square.**
One has \(\delta_{T_x}\gg C_g=K_g\gg\delta_{T_y}\) for the actual scalar snake-map rows.

**Context.** The existing original scalar snake inputs and published
operator-square map are reused, with the proved original relation coefficient Hom square.

Source: derived here. -/
theorem relationTensor_nativeBoundary_naturality (A : P →ₗ[R] N) (A' : P' →ₗ[R] N')
    (f : P →ₗ[R] P') (g : N →ₗ[R] N') (h : g.comp A = A'.comp f)
    (x : relationEndPairs A) (y : relationEndPairs A')
    (hg : g.comp (coefficientEnd x) = (coefficientEnd y).comp g) (n : ℕ) (z : ℤ) :
    let s := EndHomLayerBockstein.operatorSquareSnakeMap (relationTensorCategoryEnd (M := M) x)
      (relationTensorCategoryEnd (M := M) y) (relationTensorHomMap (X := X) A A' f g h)
      (relationTensorHomMap_operator_square A A' f g h x y hg) n z
    EndHomLayerBockstein.nativeConnecting X (relationTensorCategoryEnd (M := M) x) n z ≫ s.f₃.τ₁ =
      s.f₀.τ₃ ≫
        EndHomLayerBockstein.nativeConnecting X (relationTensorCategoryEnd (M := M) y) n z :=
  EndHomLayerBockstein.nativeConnecting_operatorSquare_naturality _ _ _ _ n z

end MathlibExt.FiniteRelationCoefficient
