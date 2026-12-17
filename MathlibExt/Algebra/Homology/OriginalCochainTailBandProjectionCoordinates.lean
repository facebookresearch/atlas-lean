/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalCochainTailTermCoordinateChart
public import MathlibExt.Algebra.Homology.CountableProductBand

/-!
# Original cochain band projections in actual absolute tail coordinates

The earned term chart identifies the original prefix-kernel tail with the
product of its absolute coordinates $i\ge p$. The original cochain projection
onto band $[p,N)$ has the same original coordinates. Native product
extensionality identifies it with the actual finite-band projection after that
chart, rather than assuming a term or window comparison.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))
  (p N : ℕ) (n : I)

local notation "pr" => countableProductPrefixProjection K X χ b a hrow p
local notation "Tail" => kernel pr

local instance originalTailAbsoluteCoordinateProduct :
    HasProduct (fun i : {i : ℕ // p ≤ i} => X n i.val) :=
  Pi.originalProductTailCoordinatesHasProduct (X n) p

/-- **Actual finite-band map on absolute tail coordinates.** Retain original
coordinate $i$ at every native band index $p\le i<N$.

Source: derived here. -/
def originalAbsoluteTailFiniteBandProjection :
    (∏ᶜ (fun i : {i : ℕ // p ≤ i} => X n i.val)) ⟶
      ∏ᶜ (fun i : Pi.finiteBandIndex p N => X n i.val.val) :=
  Pi.map' (fun i : Pi.finiteBandIndex p N => (⟨i.val.val, i.property⟩ : {i : ℕ // p ≤ i}))
    (fun _ => 𝟙 _)

/-- **The absolute tail-band map retains its original coordinate projection.**
At every original band index, the map is the same absolute tail coordinate.

Source: derived here. -/
@[reassoc]
lemma originalAbsoluteTailFiniteBandProjection_π (i : Pi.finiteBandIndex p N) :
    originalAbsoluteTailFiniteBandProjection X p N n ≫ Pi.π _ i =
      Pi.π (fun i : {i : ℕ // p ≤ i} => X n i.val) ⟨i.val.val, i.property⟩ := by
  simp only [originalAbsoluteTailFiniteBandProjection, Pi.map'_comp_π, Category.comp_id]

/-- **The original cochain projection equals its actual coordinate-band map.**
The original native tail-to-band cochain component is exactly its earned
absolute tail-term chart followed by the original finite-band projection.
This is proved at each original product coordinate.

Source: derived here. -/
lemma originalCochainBandProjection_coordinate_chart :
    (countableProductBandProjection K X χ b a hrow p N).f n =
      (originalCochainTailTermCoordinateIso K X χ b a hrow p n).hom ≫
        originalAbsoluteTailFiniteBandProjection X p N n := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, originalAbsoluteTailFiniteBandProjection_π,
    originalCochainTailTermCoordinateIso_hom_π, countableProductBandProjection_f,
    Category.assoc, countableProductBandProjectionComponent_π]

end HomologicalComplex
