/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitInjectiveHomotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Unbounded K-injectivity from actual split homology

For an acyclic source, every induced homology map is zero. The actual
target splitting and injective homology objects construct a null
homotopy using the opposite-complex criterion. This supplies the native
definition of K-injectivity without any boundedness assumption.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An unbounded integer cochain complex in an abelian category is
K-injective if it has an actual splitting and injective homology objects.
Maps from acyclic sources have zero original homology maps, and the
split-target criterion constructs their native null homotopies. -/
theorem isKInjective_of_splitting_injective_homology
    (L : CochainComplex C ℤ) (s : HomologicalComplex.Splitting L)
    [∀ n : ℤ, Injective (L.homology n)] : L.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    exact ⟨s.nullHomotopyOfHomologyZeroInjective f (fun n =>
      (hK n).isZero_homology.eq_of_src _ _)⟩

/-- An actual splitting of an unbounded cochain complex with injective
terms makes its homology objects injective by strict retracts. Hence it
is K-injective. A splitting is part of this hypothesis; no boundedness or
quasi-isomorphism assumption is used to produce K-injectivity. -/
theorem isKInjective_of_splitting_injective_terms
    (L : CochainComplex C ℤ) (s : HomologicalComplex.Splitting L)
    [∀ n : ℤ, Injective (L.X n)] : L.IsKInjective := by
  letI : ∀ n : ℤ, Injective (L.homology n) := fun n =>
    s.injectiveHomologyOfInjectiveTerm n
  exact isKInjective_of_splitting_injective_homology L s

end CochainComplex
