/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/Exactness.lean`
(AxiomMath/Stacks, https://github.com/AxiomMath/Stacks,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source file carries no individual author or copyright notice.
Modification notice: isolate the canonical nonnegative singleton comparison.
The integer singleton units and degree-zero exactness are retained in the
original source.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleComparison

/-!
# Right-derived functors on singleton complexes

An object in degree zero is computed by its chosen injective resolution.
Extension by zero identifies the ordinary and bounded-below degree conventions.
For every nonnegative degree the comparison is a natural isomorphism
between ordinary right-derived objects and bounded-below derived cohomology.
It uses the native derived unit on the same injective resolutions.

## References

* C. Weibel, *An Introduction to Homological Algebra* (1994), Chapter 10,
  "The Derived Category".
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe v v' u u' w w'

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

/-- The degree-`n` cohomology of the bounded-below right-derived functor on an object placed
in degree zero is the ordinary `n`th right-derived functor, naturally in the object. -/
def rightDerivedFunctorPlusSingleIso (n : ℕ) :
    DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D (n : ℤ) ≅
      F.rightDerived n :=
  (RightDerivedFunctorPlusSingle.rightDerivedIso F n).symm

end CategoryTheory.Functor
