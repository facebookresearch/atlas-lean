/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalArrowAdditiveFunctor

/-!
# Actual native two-term double comparisons for arbitrary functor transformations

A transformation between additive coefficient functors gives the original
arrow square on each morphism. Its native double map is the same as the
native complex transformation carried through the actual double/functor
Isos. The actual map need not be invertible, and no preservation of
homology, kernels or cokernels is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] {X₀ X₁ : C} (f : X₀ ⟶ X₁)

/-- **Actual original-arrow double map of an arbitrary coefficient transformation.**
Local data: $C,D$ are preadditive with zero objects and independent universes,
$F:C\to D$ (and $G$ if named) is additive, and $f:X_0\to X_1$, $g:Y_0\to Y_1$ are original arrows.
The native double/functor Iso is
$e_{F,f}:F_*\operatorname{double}(f)\cong\operatorname{double}(Ff)$;
the original input square is $(p,q)$, and $\theta:F\to G$ is arbitrary where named.

Fix preadditive $C,D$ with zero objects and independent universes, additive
$F,G:C\to D$, arbitrary $\theta:F\to G$ and original $f:X_0\to X_1$.
Native naturality gives the original square $(\theta_{X_0},\theta_{X_1})$ and
the actual cochain map $\operatorname{double}(Ff)\to\operatorname{double}(Gf)$.

Source: derived here.
-/
def doubleOriginalFunctorTransformation (θ : F ⟶ G) :
    double (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double (G.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) :=
  doubleOriginalArrowMap (θ.app X₀) (θ.app X₁) (θ.naturality f)

/-- **The actual native complex transformation exchanges with the original double/functor Isos.**
Local data: $C,D$ are preadditive with zero objects and independent universes,
$F:C\to D$ (and $G$ if named) is additive, and $f:X_0\to X_1$, $g:Y_0\to Y_1$ are original arrows.
The native double/functor Iso is
$e_{F,f}:F_*\operatorname{double}(f)\cong\operatorname{double}(Ff)$;
the original input square is $(p,q)$, and $\theta:F\to G$ is arbitrary where named.

Fix $C,D,F,G,\theta,f$ as above. Let $e_{F,f}:F_*\operatorname{double}(f)
\cong\operatorname{double}(Ff)$ be the actual native Iso.
Then $\theta_{\operatorname{double}(f)};e_{G,f}
=e_{F,f};\operatorname{double}(\theta_{X_0},\theta_{X_1})$.
The original component maps, actual source objects and native term Isos are retained.

Source: derived here.
-/
theorem doubleOriginalFunctorTransformation_exchange (θ : F ⟶ G) :
    (θ.mapHomologicalComplex (ComplexShape.up ℤ)).app
        (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) ≫
      (doubleAdditiveFunctorIso G f).hom =
    (doubleAdditiveFunctorIso F f).hom ≫ doubleOriginalFunctorTransformation f θ := by
  apply to_double_hom_ext
  · change θ.app ((double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).X 0) ≫
        (doubleAdditiveFunctorIso G f).hom.f 0 =
      (doubleAdditiveFunctorIso F f).hom.f 0 ≫
        (doubleOriginalFunctorTransformation f θ).f 0
    rw [doubleAdditiveFunctorIso_hom_zero, doubleAdditiveFunctorIso_hom_zero,
      doubleAdditiveTermIso_zero, doubleAdditiveTermIso_zero,
      doubleOriginalFunctorTransformation, doubleOriginalArrowMap_zero]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [Category.assoc] using congrArg
      (fun a => a ≫ (doubleXIso₀ (G.map f)
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv)
      (θ.naturality (doubleXIso₀ f
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).hom).symm
  · change θ.app ((double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).X 1) ≫
        (doubleAdditiveFunctorIso G f).hom.f 1 =
      (doubleAdditiveFunctorIso F f).hom.f 1 ≫
        (doubleOriginalFunctorTransformation f θ).f 1
    rw [doubleAdditiveFunctorIso_hom_one, doubleAdditiveFunctorIso_hom_one,
      doubleAdditiveTermIso_one, doubleAdditiveTermIso_one,
      doubleOriginalFunctorTransformation, doubleOriginalArrowMap_one]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [Category.assoc] using congrArg
      (fun a => a ≫ (doubleXIso₁ (G.map f)
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv)
      (θ.naturality (doubleXIso₁ f
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom).symm

/-- **Actual original-arrow double transformations retain identity coefficient functors.**
Local data: $C,D$ are preadditive with zero objects and independent universes,
$F:C\to D$ (and $G$ if named) is additive, and $f:X_0\to X_1$, $g:Y_0\to Y_1$ are original arrows.
The native double/functor Iso is
$e_{F,f}:F_*\operatorname{double}(f)\cong\operatorname{double}(Ff)$;
the original input square is $(p,q)$, and $\theta:F\to G$ is arbitrary where named.

Fix $C,D,F,f$ as above. For $\theta=1_F$, the actual native map
$\operatorname{double}(Ff)\to\operatorname{double}(Ff)$ is its native identity.

Source: derived here.
-/
theorem doubleOriginalFunctorTransformation_id :
    doubleOriginalFunctorTransformation f (𝟙 F) =
      𝟙 (double (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) := by
  exact doubleOriginalArrowMap_id

/-- **Actual original-arrow double transformations compose in their original coefficient order.**
Local data: $C,D$ are preadditive with zero objects and independent universes,
$F:C\to D$ (and $G$ if named) is additive, and $f:X_0\to X_1$, $g:Y_0\to Y_1$ are original arrows.
The native double/functor Iso is
$e_{F,f}:F_*\operatorname{double}(f)\cong\operatorname{double}(Ff)$;
the original input square is $(p,q)$, and $\theta:F\to G$ is arbitrary where named.

Fix $C,D,F,G,f$ as above, additive $H:C\to D$ and arbitrary $\theta:F\to G$, $\eta:G\to H$.
The actual native maps satisfy
$\operatorname{double}(\theta);\operatorname{double}(\eta)
=\operatorname{double}(\theta;\eta)$, with both original component compositions retained.

Source: derived here.
-/
theorem doubleOriginalFunctorTransformation_comp {H : C ⥤ D} [H.Additive]
    (θ : F ⟶ G) (η : G ⟶ H) :
    doubleOriginalFunctorTransformation f θ ≫ doubleOriginalFunctorTransformation f η =
      doubleOriginalFunctorTransformation f (θ ≫ η) := by
  exact doubleOriginalArrowMap_comp _ _ _ _ _ _

end HomologicalComplex
