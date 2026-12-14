/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import MathlibExt.CategoryTheory.FunctorFamily.Dimension

/-!
# Uniform higher right-derived vanishing for exact functors

Let $F:C\to D$ be an additive functor between abelian categories, with enough injectives
in $C$, preserving finite limits and finite colimits. Applying $F$ to an injective
resolution preserves its zero homology in every positive degree. The native comparison
with ordinary right-derived functors therefore gives $R^nF(X)=0$ for every $n>0$ and $X$.

This is the uniform upper bound zero for the actual family $n\mapsto R^nF$. The proof
uses homology preservation and the original resolution comparison; it requires no
preservation of injective objects, choice of an output isomorphism, or nonzero input.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- If $C,D$ are abelian, $C$ has enough injectives, and $F:C\to D$ is additive and
preserves finite limits and finite colimits, then its ordinary right-derived functors
vanish on every object in all degrees above zero. -/
theorem rightDerived_vanishesAbove_zero_of_exact :
    FunctorFamily.VanishesAbove F.rightDerived 0 := by
  letI : F.PreservesHomology := by infer_instance
  intro n hn X
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hn)
  | succ n =>
    let I := injectiveResolution X
    have hI : IsZero (I.cocomplex.homology (n + 1)) := by
      rw [← HomologicalComplex.exactAt_iff_isZero_homology]
      rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
      exact I.exact_succ n
    have hFI : IsZero (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology
        (n + 1)) := by
      change IsZero (((I.cocomplex.sc (n + 1)).map F).homology)
      exact ((I.cocomplex.sc (n + 1)).mapHomologyIso F).isZero_iff.mpr (F.map_isZero hI)
    exact hFI.of_iso (I.isoRightDerivedObj F (n + 1))

end CategoryTheory.Functor
