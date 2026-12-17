/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedBimoduleTensor
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.ProjectiveExact
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Derived tensor from actual projective right coefficients

For arbitrary rings, projectivity of the original right coefficient earns the
Tor-one vanishing used by the existing bounded localization construction. No
vanishing, comparison isomorphism or derived outcome is an input hypothesis.

Source: derived here.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace CochainComplex.Bounded

variable {R S : Type u} [Ring R] [Ring S]
    (E : Type u) [AddCommGroup E] [Module S E] [Module Rᵐᵒᵖ E]
    [SMulCommClass S Rᵐᵒᵖ E] [Module.Projective Rᵐᵒᵖ E]

/-- **Projective right coefficients have the actual vanishing Tor-one values.**

For the original right module `E` and every left `R`-module `N`, projectivity
gives $\operatorname{Tor}_1^R(E,N)=0$ through the actual opposite-variable
balance isomorphism. The input modules need not be flat or projective.

Source: derived here. -/
theorem projectiveBimoduleTorOne (N : ModuleCat.{u} R) :
    IsZero (((ModuleCat.BalancedTensor.torFirst R 1).obj
      (ModuleCat.of Rᵐᵒᵖ E)).obj N) := by
  let P : ModuleCat.{u} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ E
  letI : Projective P := inferInstance
  letI : ((ModuleCat.BalancedTensor.groupBifunctor R).obj P).PreservesHomology :=
    ModuleCat.BalancedTensor.groupBifunctor_obj_preservesHomology_of_projective R P
  have hz : IsZero (((ModuleCat.BalancedTensor.torSecond R 1).obj P).obj N) := by
    change IsZero ((((ModuleCat.BalancedTensor.groupBifunctor R).obj P).leftDerived 1).obj N)
    exact Functor.isZero_leftDerived_obj_succ_of_preservesHomology
      ((ModuleCat.BalancedTensor.groupBifunctor R).obj P) N 0
  exact hz.of_iso (ModuleCat.BalancedTensor.torBalanceObjIso R P N 1).symm

variable [Module.Finite S E]

/-- **The actual localized tensor functor for projective right coefficients.**

For finite left `S`-coefficients `E` that are projective over `Rᵐᵒᵖ`, use the
existing functor $D_E:D^b_{\mathrm{FG}}(R)\to D^b_{\mathrm{FG}}(S)$ with its
vanishing input derived from `projectiveBimoduleTorOne`.

Source: derived here. -/
abbrev projectiveBimoduleDerived : FGModuleDerived R ⥤ FGModuleDerived S :=
  bimoduleTensorDerived (R := R) (S := S) E (projectiveBimoduleTorOne E)

/-- **The projective coefficient gives an actual quasi-isomorphism localizer.**

The bounded functor $T_E$ preserves the original ambient quasi-isomorphisms;
its native localizer induces precisely the functor `projectiveBimoduleDerived`.

Source: derived here. -/
abbrev projectiveBimoduleLocalizer :
    LocalizerMorphism (fgModuleQuasiIsomorphisms R) (fgModuleQuasiIsomorphisms S) :=
  bimoduleTensorLocalizer (R := R) (S := S) E (projectiveBimoduleTorOne E)

/-- **The native lifting retains the actual bounded tensor objects.**

For the quotient functors $Q_R,Q_S$, the functor $D_E$ has its native lifting
of the original $T_E;Q_S$ and does not choose a replacement complex.

Source: derived here. -/
instance projectiveBimoduleDerivedLifting :
    Localization.Lifting (fgModuleDerivedQ R) (fgModuleQuasiIsomorphisms R)
      (bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S)
      (projectiveBimoduleDerived (S := S) E) :=
  bimoduleTensorDerivedLifting E (projectiveBimoduleTorOne E)

/-- **The projective derived tensor factors through the original bounded tensor.**

The earned comparison $Q_R;D_E\cong T_E;Q_S$ is the existing native lifting
isomorphism on every original bounded finite-module complex.

Source: derived here. -/
def projectiveBimoduleDerivedFactors :
    fgModuleDerivedQ R ⋙ projectiveBimoduleDerived (S := S) E ≅
      bimoduleTensor (R := R) (S := S) E ⋙ fgModuleDerivedQ S :=
  bimoduleTensorDerivedFactors E (projectiveBimoduleTorOne E)

/-- **The factorization commutes with every original bounded complex map.**

For `f : K ⟶ L`, the two routes from $D_E(Q_RK)$ to $Q_S(T_EL)$ agree under
the actual comparison components.

Source: derived here. -/
theorem projectiveBimoduleDerivedFactors_naturality
    {K L : CochainComplex.Bounded (FGModuleCat.{u} R)} (f : K ⟶ L) :
    (projectiveBimoduleDerived (S := S) E).map ((fgModuleDerivedQ R).map f) ≫
        (projectiveBimoduleDerivedFactors E).hom.app L =
      (projectiveBimoduleDerivedFactors E).hom.app K ≫
        (fgModuleDerivedQ S).map ((bimoduleTensor (S := S) E).map f) :=
  (projectiveBimoduleDerivedFactors E).hom.naturality f

end CochainComplex.Bounded
