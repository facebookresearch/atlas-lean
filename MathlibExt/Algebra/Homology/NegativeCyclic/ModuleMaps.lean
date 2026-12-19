/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ModuleModel
public import MathlibExt.Algebra.Homology.NegativeCyclic.Functor
public import Mathlib.Algebra.Homology.Additive

/-!
# Original mixed maps on the constructed negative-cyclic module models

A mixed map induces the product of its original weight and degree maps.
Under the concrete product comparisons, this is precisely the prescribed
coefficient-function map. Identity, composition and integral coefficient
actions are determined by those original components.

The initial-weight cochain projection is natural for these actual maps.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.NegativeCyclic

universe u

namespace MathlibExt.Algebra.Homology.GradedMixedCochainModels

variable {k : Type u} [CommRing k]

/-- **Actual cochain map of the negative-cyclic models.**

The original mixed map determines every weighted product component and
commutes with the constructed differential.

Source: derived here. -/
def negativeCyclicMap {G H : GradedMixed k} (f : MixedMap G H) (p : ℤ) :
    negativeCyclicComplex G p ⟶ negativeCyclicComplex H p :=
  weightedProductComplexMap G.weight H.weight G.epsilon H.epsilon f.map
    G.closed G.square H.closed H.square f.epsilon p

/-- **Product component of the negative-cyclic map.**

The degree-$n$ morphism is the product of the original weight-$p+i$ map
in degree $n-2i$.

Source: derived here. -/
@[simp]
theorem negativeCyclicMap_f {G H : GradedMixed k} (f : MixedMap G H) (p n : ℤ) :
    (negativeCyclicMap f p).f n = Pi.map (weightedMapFamily G.weight H.weight f.map p n) :=
  rfl

/-- **Concrete coefficient map on a projection.**

Reading column $i$ after the prescribed coefficient map gives the original
cochain-map component applied to that coefficient.

Source: derived here. -/
theorem termMap_coefficientProjection {G H : GradedMixed k} (f : MixedMap G H)
    (p n : ℤ) (i : ℕ) :
    termMap f p n ≫ coefficientProjection H p n i =
      coefficientProjection G p n i ≫ weightedMapFamily G.weight H.weight f.map p n i := by
  ext x
  rfl

/-- **Original coefficient-function normalization of the constructed map.**

The term isomorphisms identify the actual negative-cyclic cochain map with
the prescribed map of all coefficient functions.

Source: derived here. -/
theorem negativeCyclicMap_normalized {G H : GradedMixed k} (f : MixedMap G H) (p n : ℤ) :
    (negativeCyclicMap f p).f n ≫ (negativeCyclicTermIso H p n).hom =
      (negativeCyclicTermIso G p n).hom ≫ termMap f p n := by
  rw [negativeCyclicMap_f]
  apply (cancel_mono (negativeCyclicTermIso H p n).inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply Pi.hom_ext
  intro i
  rw [Pi.map_π, Category.assoc, Category.assoc, negativeCyclicTermIso_inv_π,
    termMap_coefficientProjection, ← Category.assoc, negativeCyclicTermIso_hom_projection]

/-- **Identity on the original mixed components.**

A mixed endomorphism whose weight maps are identities induces the identity
of the constructed negative-cyclic complex.

Source: derived here. -/
theorem negativeCyclicMap_eq_id {G : GradedMixed k} (f : MixedMap G G)
    (hf : ∀ w : ℤ, f.map w = 𝟙 (G.weight w)) (p : ℤ) :
    negativeCyclicMap f p = 𝟙 (negativeCyclicComplex G p) := by
  apply HomologicalComplex.hom_ext
  intro n
  change Pi.map (weightedMapFamily G.weight G.weight f.map p n) = 𝟙 _
  simp only [weightedMapFamily, hf, HomologicalComplex.id_f, Pi.map_id]

/-- **Composition on the original mixed components.**

When the third mixed map has the composite original weight maps, its
negative-cyclic map is the composite of the first two actual cochain maps.

Source: derived here. -/
theorem negativeCyclicMap_comp {G H K : GradedMixed k}
    (f : MixedMap G H) (g : MixedMap H K) (h : MixedMap G K)
    (hh : ∀ w : ℤ, h.map w = f.map w ≫ g.map w) (p : ℤ) :
    negativeCyclicMap h p = negativeCyclicMap f p ≫ negativeCyclicMap g p := by
  apply HomologicalComplex.hom_ext
  intro n
  change Pi.map (weightedMapFamily G.weight K.weight h.map p n) =
    Pi.map (weightedMapFamily G.weight H.weight f.map p n) ≫
      Pi.map (weightedMapFamily H.weight K.weight g.map p n)
  simpa only [weightedMapFamily, hh, HomologicalComplex.comp_f] using
    (Pi.map_comp_map (weightedMapFamily G.weight H.weight f.map p n)
      (weightedMapFamily H.weight K.weight g.map p n)).symm

/-- **Integral action on the original coefficient maps.**

If the original weight maps are $a$ times the identity, the induced
negative-cyclic map is $a$ times the identity cochain map.

Source: derived here. -/
theorem negativeCyclicMap_zsmul {G : GradedMixed k} (f : MixedMap G G)
    (a : ℤ) (hf : ∀ w : ℤ, f.map w = a • 𝟙 (G.weight w)) (p : ℤ) :
    negativeCyclicMap f p = a • 𝟙 (negativeCyclicComplex G p) := by
  apply HomologicalComplex.hom_ext
  intro n
  change Pi.map (weightedMapFamily G.weight G.weight f.map p n) = a • 𝟙 _
  apply Pi.hom_ext
  intro i
  simp only [Pi.map_π, weightedMapFamily, hf, HomologicalComplex.zsmul_f_apply,
    HomologicalComplex.id_f, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

/-- **Naturality of the original initial-weight readout.**

The actual negative-cyclic map commutes with the constructed projection to
the original weight-$p$ cochain complex.

Source: derived here. -/
theorem negativeCyclicMap_projection {G H : GradedMixed k} (f : MixedMap G H) (p : ℤ) :
    negativeCyclicMap f p ≫ weightedProjection H.weight H.epsilon H.closed H.square p =
      weightedProjection G.weight G.epsilon G.closed G.square p ≫ f.map p :=
  weightedProjection_naturality G.weight H.weight G.epsilon H.epsilon f.map
    G.closed G.square H.closed H.square f.epsilon p

end MathlibExt.Algebra.Homology.GradedMixedCochainModels
