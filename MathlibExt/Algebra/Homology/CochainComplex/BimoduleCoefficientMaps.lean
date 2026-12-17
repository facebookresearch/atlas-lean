/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.Bimodule.TensorFunctor
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Coefficient maps on the actual bimodule tensor complexes

An arbitrary map of the supplied bimodule coefficients acts on every term
of the original tensor complex and on its native homology. The construction
uses the existing tensor functor and coefficient transformation. Flatness,
injectivity and an isomorphism of homology are not required.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace ModuleCat.Bimodule.Tensor

universe r s a b

variable (R : Type r) (S : Type s) [Ring R] [Ring S]

/-- **The actual cochain tensor functor.**

For a supplied coefficient object `B` over `R ⊗[ℤ] Sᵐᵒᵖ`, apply the existing
tensor functor termwise to the original integer-graded cochain complex.

Source: derived here. -/
def coefficientCochainFunctor (B : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ)) :
    CochainComplex (ModuleCat.{a} Rᵐᵒᵖ) ℤ ⥤
      CochainComplex (ModuleCat.{max a b} Sᵐᵒᵖ) ℤ :=
  (functor R S B).mapHomologicalComplex (ComplexShape.up ℤ)

/-- **The actual coefficient transformation of complexes.**

An arbitrary coefficient map `f : B ⟶ B'` induces a termwise map between
the actual tensor complexes; no flatness or injectivity is assumed.

Source: derived here. -/
def coefficientCochainTransformation
    {B B' : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ)} (f : B ⟶ B') :
    coefficientCochainFunctor.{r,s,a,b} R S B ⟶
      coefficientCochainFunctor.{r,s,a,b} R S B' :=
  NatTrans.mapHomologicalComplex (coefficientTransformation R S f) (ComplexShape.up ℤ)

/-- **The original term reader.**

In degree `n`, the actual coefficient transformation is exactly the
existing coefficient map on `K.X n`.

Source: derived here. -/
theorem coefficientCochainTransformation_f
    {B B' : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ)} (f : B ⟶ B')
    (K : CochainComplex (ModuleCat.{a} Rᵐᵒᵖ) ℤ) (n : ℤ) :
    ((coefficientCochainTransformation R S f).app K).f n =
      coefficientMap R S f (K.X n) := rfl

/-- **The native homology map of a coefficient transformation.**

The map acts on the homology of the actual tensor complexes. It does not
identify arbitrary raw tensor terms with homology classes.

Source: derived here. -/
def coefficientCochainHomologyMap
    {B B' : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ)} (f : B ⟶ B')
    (K : CochainComplex (ModuleCat.{a} Rᵐᵒᵖ) ℤ) (n : ℤ) :
    ((coefficientCochainFunctor R S B).obj K).homology n ⟶
      ((coefficientCochainFunctor R S B').obj K).homology n :=
  HomologicalComplex.homologyMap ((coefficientCochainTransformation R S f).app K) n

/-- **Naturality of the actual homology map.**

For an original complex map `g : K ⟶ L`, the coefficient transformation
commutes with the two induced native homology maps.

Source: derived here. -/
theorem coefficientCochainHomologyMap_naturality
    {B B' : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ)} (f : B ⟶ B')
    {K L : CochainComplex (ModuleCat.{a} Rᵐᵒᵖ) ℤ} (g : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap ((coefficientCochainFunctor R S B).map g) n ≫
        coefficientCochainHomologyMap R S f L n =
      coefficientCochainHomologyMap R S f K n ≫
        HomologicalComplex.homologyMap ((coefficientCochainFunctor R S B').map g) n := by
  unfold coefficientCochainHomologyMap
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  exact congrArg (fun h => HomologicalComplex.homologyMap h n)
    ((coefficientCochainTransformation R S f).naturality g)

/-- **The coefficient identity on actual complexes.**

For a coefficient object `B`, the map induced by `𝟙 B` is the identity
transformation of the termwise tensor functor: $T(1_B)=1_{T(B)}$.

Source: derived here. -/
theorem coefficientCochainTransformation_id
    (B : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ)) :
    coefficientCochainTransformation.{r,s,a,b} R S (𝟙 B) =
      𝟙 (coefficientCochainFunctor R S B) := by
  unfold coefficientCochainTransformation
  rw [coefficientTransformation_id, NatTrans.mapHomologicalComplex_id]

/-- **Composition of coefficient maps on actual complexes.**

For `f : B ⟶ B'` and `g : B' ⟶ B''`, the induced maps satisfy
$T(g\circ f)=T(g)\circ T(f)$ in the original coefficient order.

Source: derived here. -/
theorem coefficientCochainTransformation_comp
    {B B' B'' : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ)}
    (f : B ⟶ B') (g : B' ⟶ B'') :
    coefficientCochainTransformation.{r,s,a,b} R S (f ≫ g) =
      coefficientCochainTransformation R S f ≫ coefficientCochainTransformation R S g := by
  unfold coefficientCochainTransformation
  rw [← coefficientTransformation_comp, NatTrans.mapHomologicalComplex_comp]

/-- **The coefficient identity on native homology.**

For an arbitrary cochain complex `K` and integer degree `n`, the coefficient
identity induces $H_n(T(1_B)_K)=1_{H_n(T(B)_K)}$.

Source: derived here. -/
theorem coefficientCochainHomologyMap_id
    (B : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ))
    (K : CochainComplex (ModuleCat.{a} Rᵐᵒᵖ) ℤ) (n : ℤ) :
    coefficientCochainHomologyMap R S (𝟙 B) K n = 𝟙 _ := by
  unfold coefficientCochainHomologyMap
  rw [coefficientCochainTransformation_id, NatTrans.id_app,
    HomologicalComplex.homologyMap_id]

/-- **Composition of the native homology maps.**

For coefficient maps `f : B ⟶ B'` and `g : B' ⟶ B''`, an arbitrary complex
`K` and degree `n`, the maps satisfy
$H_n(T(g\circ f)_K)=H_n(T(g)_K)\circ H_n(T(f)_K)$.

Source: derived here. -/
theorem coefficientCochainHomologyMap_comp
    {B B' B'' : ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ)}
    (f : B ⟶ B') (g : B' ⟶ B'')
    (K : CochainComplex (ModuleCat.{a} Rᵐᵒᵖ) ℤ) (n : ℤ) :
    coefficientCochainHomologyMap R S (f ≫ g) K n =
      coefficientCochainHomologyMap R S f K n ≫ coefficientCochainHomologyMap R S g K n := by
  unfold coefficientCochainHomologyMap
  rw [coefficientCochainTransformation_comp, NatTrans.comp_app,
    HomologicalComplex.homologyMap_comp]

/-- **Native tensor homology as a functor of coefficients.**

Fix an arbitrary cochain complex `K` and integer `n`. The assignment
$B\mapsto H_n(T(B)_K)$, with the actual induced coefficient maps, is a
functor on the original bimodule category. No projectivity or flatness
condition is imposed on `K` or `B`.

Source: derived here. -/
def coefficientCochainHomologyFunctor
    (K : CochainComplex (ModuleCat.{a} Rᵐᵒᵖ) ℤ) (n : ℤ) :
    ModuleCat.{b} (R ⊗[ℤ] Sᵐᵒᵖ) ⥤ ModuleCat.{max a b} Sᵐᵒᵖ where
  obj B := ((coefficientCochainFunctor R S B).obj K).homology n
  map f := coefficientCochainHomologyMap R S f K n
  map_id B := coefficientCochainHomologyMap_id R S B K n
  map_comp f g := coefficientCochainHomologyMap_comp R S f g K n

end ModuleCat.Bimodule.Tensor
