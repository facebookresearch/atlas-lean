/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Homotopy

/-!
# Null homotopies along degreewise split inclusions

Let `i : K ⟶ L` be a morphism of complexes of one shape in a preadditive
category. Suppose `r_a : L_a ⟶ K_a` satisfies `i_a ≫ r_a = 𝟙 K_a` in every
degree. For a null homotopy `h` of `f : K ⟶ M`, extend its components by
`H(a,b) = r_a ≫ h(a,b)` and take the native homotopy boundary `δ(H)`.
This boundary is a chain map `L ⟶ M` whose restriction along `i` equals `f`.
The same components supply its null homotopy.

The degreewise retractions are arbitrary morphisms with the stated
retraction equations; they need not form a morphism of complexes. The
category, its morphism universe and the type indexing the common complex
shape are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι}
  {K L M : HomologicalComplex C c} {f : K ⟶ M}

/-- Let `K,L,M` be complexes of the same shape in a preadditive category. For
degreewise maps `r_a : L_a → K_a`, and a null homotopy `h` of
`f : K → M`, take the native homotopy boundary of the family
`(a,b) ↦ r_a ≫ h(a,b)`. The result is a chain map `L → M`. -/
def extendNullHomotopicMap (h : Homotopy f 0)
    (r : ∀ a, L.X a ⟶ K.X a) : L ⟶ M :=
  nullHomotopicMap (fun a b => r a ≫ h.hom a b)

/-- For complexes `K,L,M` of a common shape in a preadditive category, let
`h` be a null homotopy of `f : K → M` and let `i : K → L`. If the degreewise
maps `r_a : L_a → K_a` satisfy `i_a ≫ r_a = 𝟙 K_a`, the boundary of
`(a,b) ↦ r_a ≫ h(a,b)` extends the actual map `f` along `i`. -/
@[reassoc]
theorem comp_extendNullHomotopicMap (h : Homotopy f 0) (i : K ⟶ L)
    (r : ∀ a, L.X a ⟶ K.X a) (hr : ∀ a, i.f a ≫ r a = 𝟙 (K.X a)) :
    i ≫ extendNullHomotopicMap h r = f := by
  rw [extendNullHomotopicMap, comp_nullHomotopicMap]
  have he : (fun a b => i.f a ≫ (r a ≫ h.hom a b)) = h.hom := by
    funext a b
    rw [← Category.assoc, hr a, Category.id_comp]
  rw [he]
  simpa only [sub_zero] using h.sub_eq_nullHomotopicMap.symm

/-- For complexes of a common shape in a preadditive category, the chain map
obtained as the boundary of `(a,b) ↦ r_a ≫ h(a,b)` has a null homotopy with
exactly those extended components. No injectivity of the target terms is used. -/
def extendedNullHomotopy (h : Homotopy f 0)
    (r : ∀ a, L.X a ⟶ K.X a) :
    Homotopy (extendNullHomotopicMap h r) 0 :=
  nullHomotopy (fun a b => r a ≫ h.hom a b)
    (fun a b hab => by rw [h.zero a b hab, comp_zero])

end Homotopy
