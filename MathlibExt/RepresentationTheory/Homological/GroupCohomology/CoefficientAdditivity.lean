/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# **Coefficient additivity of ordinary group cohomology**

The coefficient functor \(A\mapsto H^n(G,A)\) is additive. Its maps are
the existing cochain maps followed by homology, and both stages preserve
addition. Thus all finite coefficient decompositions induce the same
finite decompositions on the original cohomology objects.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open CategoryTheory

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- **The original coefficient cohomology functor is additive.**
For \(\phi,\psi:A\to B\), \(H^n(\phi+\psi)=H^n(\phi)+H^n(\psi)\).
This follows from the original cochain functor and homology-map addition.

Source: derived here.
-/
instance coefficientFunctorAdditive (n : ℕ) : (functor k G n).Additive where
  map_add := by
    intro A B φ ψ
    change HomologicalComplex.homologyMap ((cochainsFunctor k G).map (φ + ψ)) n =
      HomologicalComplex.homologyMap ((cochainsFunctor k G).map φ) n +
        HomologicalComplex.homologyMap ((cochainsFunctor k G).map ψ) n
    rw [Functor.map_add, HomologicalComplex.homologyMap_add]

/-- **A finite coefficient sum gives the original finite sum of maps.**
For \(\phi_i:A\to B\), \(H^n(\sum_i\phi_i)=\sum_iH^n(\phi_i)\).

Source: derived here.
-/
theorem map_coefficient_sum {ι : Type u} [Fintype ι] {A B : Rep k G}
    (φ : ι → (A ⟶ B)) (n : ℕ) :
    map (MonoidHom.id G) (∑ i, φ i) n = ∑ i, map (MonoidHom.id G) (φ i) n :=
  (functor k G n).map_sum φ Finset.univ

end groupCohomology
