/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.WeightedCoordinates

/-!
# Functorial negative-cyclic products and the original initial-weight map

Let $K_w$ be diagrams of integer cochain complexes. Natural closed mixed
operators of degree $-1$ raising weight by one give a diagram of actual
negative-cyclic product complexes. Its map in degree $n$ and column $i$
is the original diagram map on $K_{p+i}^{n-2i}$.

The initial-coordinate projection is a natural cochain map to the original
weight-$p$ diagram. The construction uses the specified products at each
diagram object and degree.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v uJ vJ

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- **Naturality of the constructed initial-weight projection.**

Compatible maps of the original weighted complexes commute with the
initial-coordinate cochain projection.

Source: derived here. -/
theorem weightedProjection_naturality
    (K L : ℤ → CochainComplex C ℤ)
    (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
    (η : ∀ w : ℤ, Cochain (L w) (L (w + 1)) (-1))
    (f : ∀ w : ℤ, K w ⟶ L w)
    (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
    (hs : ∀ w : ℤ,
      (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (hc' : ∀ w : ℤ, δ (-1) 0 (η w) = 0)
    (hs' : ∀ w : ℤ,
      (η w).comp (η (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
    (hf : ∀ (w a b : ℤ) (h : a + (-1 : ℤ) = b),
      (ε w).v a b h ≫ (f (w + 1)).f b = (f w).f a ≫ (η w).v a b h)
    (p : ℤ) [∀ n : ℤ, HasProduct (weightedFamily K p n)]
    [∀ n : ℤ, HasProduct (weightedFamily L p n)] :
    weightedProductComplexMap K L ε η f hc hs hc' hs' hf p ≫
        weightedProjection L η hc' hs' p =
      weightedProjection K ε hc hs p ≫ f p := by
  apply HomologicalComplex.hom_ext
  intro n
  change Pi.map (weightedMapFamily K L f p n) ≫ weightedFirstProjection L p n =
    weightedFirstProjection K p n ≫ (f p).f n
  dsimp only [weightedFirstProjection]
  rw [← Category.assoc, Pi.map_π]
  simp only [weightedMapFamily, weightedFamily, Nat.cast_zero, mul_zero,
    add_zero, sub_zero, eqToHom_refl, Category.comp_id]

section Diagrams

variable {J : Type uJ} [Category.{vJ} J]
  (K : ℤ → J ⥤ CochainComplex C ℤ)
  (ε : ∀ (w : ℤ) (j : J), Cochain ((K w).obj j) ((K (w + 1)).obj j) (-1))
  (hc : ∀ (w : ℤ) (j : J), δ (-1) 0 (ε w j) = 0)
  (hs : ∀ (w : ℤ) (j : J),
    (ε w j).comp (ε (w + 1) j) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hf : ∀ (w : ℤ) (i j : J) (f : i ⟶ j) (a b : ℤ) (h : a + (-1 : ℤ) = b),
    (ε w i).v a b h ≫ ((K (w + 1)).map f).f b =
      ((K w).map f).f a ≫ (ε w j).v a b h)
  (p : ℤ)
  [∀ (j : J) (n : ℤ), HasProduct (weightedFamily (fun w => (K w).obj j) p n)]

/-- **Functor of actual negative-cyclic product complexes.**

The original weight diagrams and their natural mixed operators determine
a cochain diagram with product terms and the prescribed differential.

Source: derived here. -/
def weightedProductFunctor : J ⥤ CochainComplex C ℤ where
  obj j := weightedProductComplex (fun w => (K w).obj j) (fun w => ε w j)
    (fun w => hc w j) (fun w => hs w j) p
  map {i j} f := weightedProductComplexMap
    (fun w => (K w).obj i) (fun w => (K w).obj j) (fun w => ε w i) (fun w => ε w j)
    (fun w => (K w).map f) (fun w => hc w i) (fun w => hs w i)
    (fun w => hc w j) (fun w => hs w j) (fun w a b h => hf w i j f a b h) p
  map_id j := by
    apply HomologicalComplex.hom_ext
    intro n
    change Pi.map (fun i => ((K (p + (i : ℤ))).map (𝟙 j)).f (n - 2 * (i : ℤ))) = 𝟙 _
    simp only [Functor.map_id, HomologicalComplex.id_f, Pi.map_id]
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    change Pi.map (fun i => ((K (p + (i : ℤ))).map (f ≫ g)).f (n - 2 * (i : ℤ))) =
      Pi.map (fun i => ((K (p + (i : ℤ))).map f).f (n - 2 * (i : ℤ))) ≫
        Pi.map (fun i => ((K (p + (i : ℤ))).map g).f (n - 2 * (i : ℤ)))
    simpa only [Functor.map_comp, HomologicalComplex.comp_f] using
      (Pi.map_comp_map
        (fun i => ((K (p + (i : ℤ))).map f).f (n - 2 * (i : ℤ)))
        (fun i => ((K (p + (i : ℤ))).map g).f (n - 2 * (i : ℤ)))).symm

/-- **Original cochain object of the product functor.**

At a diagram object $j$, the functor uses the weighted product of the
original complexes $K_w(j)$.

Source: derived here. -/
theorem weightedProductFunctor_obj (j : J) :
    (weightedProductFunctor K ε hc hs hf p).obj j =
      weightedProductComplex (fun w => (K w).obj j) (fun w => ε w j)
        (fun w => hc w j) (fun w => hs w j) p :=
  rfl

/-- **Original diagram map on each product degree.**

The degree-$n$ map is the product of the original diagram maps in column
$i$, weight $p+i$ and degree $n-2i$.

Source: derived here. -/
@[simp]
theorem weightedProductFunctor_map_f {i j : J} (f : i ⟶ j) (n : ℤ) :
    ((weightedProductFunctor K ε hc hs hf p).map f).f n =
      Pi.map (fun a => ((K (p + (a : ℤ))).map f).f (n - 2 * (a : ℤ))) :=
  rfl

/-- **Natural initial-weight cochain map.**

The initial-coordinate projections form a natural transformation from the
constructed product diagram to the original weight-$p$ diagram.

Source: derived here. -/
def weightedProductFunctorProjection : weightedProductFunctor K ε hc hs hf p ⟶ K p where
  app j := weightedProjection (fun w => (K w).obj j) (fun w => ε w j)
    (fun w => hc w j) (fun w => hs w j) p
  naturality i j f := weightedProjection_naturality
    (fun w => (K w).obj i) (fun w => (K w).obj j) (fun w => ε w i) (fun w => ε w j)
    (fun w => (K w).map f) (fun w => hc w i) (fun w => hs w i)
    (fun w => hc w j) (fun w => hs w j) (fun w a b h => hf w i j f a b h) p

end Diagrams

end CochainComplex.NegativeCyclic
