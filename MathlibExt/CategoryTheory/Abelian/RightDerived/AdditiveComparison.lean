/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Additivity of the actual native right-derived functor

The native right-derived functor is computed through injective resolutions.
For two maps \(f,g:X\to Y\), their actual native comparison maps
\(\phi,\psi:I_X\to I_Y\) have sum lifting \(f+g\). The native
\(\operatorname{rightDerived\_map\_eq}\) formula compares that sum with
the chosen derived map. Additivity of the cochain and homology functors then
gives the actual map law, without changing the native derived factory.

No exactness of the original additive functor is assumed. The proof does not
identify the zeroth derived functor with the original functor or prescribe
an expected comparison isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace MathlibExt.DerivedCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The native derived map preserves addition.** For the actual native
right-derived functor, \(R^nF(f+g)=R^nF(f)+R^nF(g)\).

**Hypotheses.** \(C,D\) are abelian, \(C\) has injective resolutions, and
\(F:C\to D\) is additive. The proof uses the original chosen resolutions,
their actual augmentation-compatible comparison maps, and native homology.
No left-exactness or desired comparison outcome is assumed.

Source: derived here. -/
instance nativeRightDerivedAdditive (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (F.rightDerived n).Additive := by
  constructor
  intro X Y f g
  let I : InjectiveResolution X := injectiveResolution X
  let J : InjectiveResolution Y := injectiveResolution Y
  let φ : I.cocomplex ⟶ J.cocomplex := InjectiveResolution.desc f J I
  let ψ : I.cocomplex ⟶ J.cocomplex := InjectiveResolution.desc g J I
  have hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι :=
    InjectiveResolution.desc_commutes f J I
  have hψ : I.ι ≫ ψ = (CochainComplex.single₀ C).map g ≫ J.ι :=
    InjectiveResolution.desc_commutes g J I
  have hsum : I.ι ≫ (φ + ψ) = (CochainComplex.single₀ C).map (f + g) ≫ J.ι := by
    rw [Preadditive.comp_add, hφ, hψ, Functor.map_add, Preadditive.add_comp]
  rw [F.rightDerived_map_eq n (f + g) (P := I) (Q := J) (φ + ψ) hsum,
    F.rightDerived_map_eq n f (P := I) (Q := J) φ hφ,
    F.rightDerived_map_eq n g (P := I) (Q := J) ψ hψ,
    Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

end MathlibExt.DerivedCoefficient
