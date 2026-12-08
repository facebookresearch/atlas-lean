/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

@[expose] public section

open CategoryTheory

universe u v

namespace MathlibExt.Topology.SimplicialSmashProductWanted

/-- The smash product of pointed simplicial sets is the quotient of their product by
`(X × {∗}) ∪ ({∗} × Y)`. The chosen basepoints form compatible families of simplices.
In every simplicial degree, the quotient map is surjective and identifies two pairs
exactly when they are equal or both have a basepoint coordinate. All simplicial
structure maps, including faces and degeneracies, are induced from the product.
The collapsed subset supplies a basepoint preserved by these maps.

Source: M. Hovey, B. Shipley and J. Smith, *Symmetric spectra*, Journal of the
American Mathematical Society 13 (2000), §§1.1 and 2.1,
DOI: 10.1090/S0894-0347-99-00320-3. -/
theorem_wanted exists_smash_product (X : SSet.{u}) (Y : SSet.{v})
    (x₀ : ∀ n : SimplexCategoryᵒᵖ, X.obj n)
    (y₀ : ∀ n : SimplexCategoryᵒᵖ, Y.obj n)
    (hx₀ : ∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m), X.map f (x₀ n) = x₀ m)
    (hy₀ : ∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m), Y.map f (y₀ n) = y₀ m) :
    ∃ (Z : SSet.{max u v}) (z₀ : ∀ n : SimplexCategoryᵒᵖ, Z.obj n)
      (q : ∀ n : SimplexCategoryᵒᵖ, X.obj n × Y.obj n → Z.obj n),
      (∀ n : SimplexCategoryᵒᵖ, Function.Surjective (q n)) ∧
      (∀ (n : SimplexCategoryᵒᵖ) (a b : X.obj n × Y.obj n),
        q n a = q n b ↔ a = b ∨
          ((a.1 = x₀ n ∨ a.2 = y₀ n) ∧ (b.1 = x₀ n ∨ b.2 = y₀ n))) ∧
      (∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (a : X.obj n × Y.obj n),
        Z.map f (q n a) = q m (X.map f a.1, Y.map f a.2)) ∧
      (∀ (n : SimplexCategoryᵒᵖ) (a : X.obj n × Y.obj n),
        q n a = z₀ n ↔ a.1 = x₀ n ∨ a.2 = y₀ n) ∧
      (∀ (n m : SimplexCategoryᵒᵖ) (f : n ⟶ m), Z.map f (z₀ n) = z₀ m)

end MathlibExt.Topology.SimplicialSmashProductWanted
