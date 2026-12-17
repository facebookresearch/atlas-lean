/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# **Finite sums of short-complex maps and their homology maps**

In a preadditive category, short-complex morphisms have componentwise
addition. Their cycle and left-homology maps preserve finite sums.
The statements below use given left-homology data and their original maps.

Source: derived here.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators

namespace CategoryTheory.ShortComplex

universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {S T : ShortComplex C} {ι : Type w} [Fintype ι]

/-- **The first component of a finite sum.** For maps
\(\phi_i:S\to T\), \((\sum_i\phi_i)_1=\sum_i(\phi_i)_1\).

Source: derived here.
-/
theorem finite_sum_τ₁ (φ : ι → (S ⟶ T)) :
    (∑ i, φ i).τ₁ = ∑ i, (φ i).τ₁ := by
  let p : (S ⟶ T) →+ (S.X₁ ⟶ T.X₁) :=
    { toFun := Hom.τ₁, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact p.map_sum φ Finset.univ

/-- **The middle component of a finite sum.** For maps
\(\phi_i:S\to T\), \((\sum_i\phi_i)_2=\sum_i(\phi_i)_2\).

Source: derived here.
-/
theorem finite_sum_τ₂ (φ : ι → (S ⟶ T)) :
    (∑ i, φ i).τ₂ = ∑ i, (φ i).τ₂ := by
  let p : (S ⟶ T) →+ (S.X₂ ⟶ T.X₂) :=
    { toFun := Hom.τ₂, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact p.map_sum φ Finset.univ

/-- **The last component of a finite sum.** For maps
\(\phi_i:S\to T\), \((\sum_i\phi_i)_3=\sum_i(\phi_i)_3\).

Source: derived here.
-/
theorem finite_sum_τ₃ (φ : ι → (S ⟶ T)) :
    (∑ i, φ i).τ₃ = ∑ i, (φ i).τ₃ := by
  let p : (S ⟶ T) →+ (S.X₃ ⟶ T.X₃) :=
    { toFun := Hom.τ₃, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact p.map_sum φ Finset.univ

/-- **cycle maps preserve finite sums.** For given left-homology
data \(h_S,h_T\),
\(Z(\sum_i\phi_i;h_S,h_T)=\sum_i Z(\phi_i;h_S,h_T)\).

Source: derived here.
-/
theorem finite_sum_cyclesMap' (φ : ι → (S ⟶ T))
    (hS : S.LeftHomologyData) (hT : T.LeftHomologyData) :
    cyclesMap' (∑ i, φ i) hS hT = ∑ i, cyclesMap' (φ i) hS hT := by
  let z : (S ⟶ T) →+ (hS.K ⟶ hT.K) :=
    { toFun := fun f => cyclesMap' f hS hT
      map_zero' := cyclesMap'_zero hS hT
      map_add' := fun _ _ => cyclesMap'_add hS hT }
  exact z.map_sum φ Finset.univ

/-- **left homology preserves the same finite sums.** For the
original data \(h_S,h_T\),
\(H(\sum_i\phi_i;h_S,h_T)=\sum_iH(\phi_i;h_S,h_T)\).

Source: derived here.
-/
theorem finite_sum_leftHomologyMap' (φ : ι → (S ⟶ T))
    (hS : S.LeftHomologyData) (hT : T.LeftHomologyData) :
    leftHomologyMap' (∑ i, φ i) hS hT = ∑ i, leftHomologyMap' (φ i) hS hT := by
  let h : (S ⟶ T) →+ (hS.H ⟶ hT.H) :=
    { toFun := fun f => leftHomologyMap' f hS hT
      map_zero' := leftHomologyMap'_zero hS hT
      map_add' := fun _ _ => leftHomologyMap'_add hS hT }
  exact h.map_sum φ Finset.univ

end CategoryTheory.ShortComplex
