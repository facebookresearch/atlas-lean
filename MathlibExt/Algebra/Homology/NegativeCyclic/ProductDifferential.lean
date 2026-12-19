/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Two-band differentials on countable products

Let $A_i^n$ be objects of a preadditive category, with maps
$d_i^n:A_i^n\to A_i^{n+1}$ and $e_i^n:A_i^n\to A_{i+1}^{n+1}$.
The product differential has coordinates

$$
(D^nx)_0=d_0^nx_0,\qquad
(D^nx)_{i+1}=d_{i+1}^nx_{i+1}+e_i^nx_i.
$$

The identities $d^2=0$, $ed+de=0$ and $e^2=0$ imply $D^2=0$.
Every output coordinate involves at most two input coordinates, so only the
given products in each degree are used. Compatible coordinate maps induce
maps of the resulting cochain complexes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Differential

variable (A : ℤ → ℕ → C) [∀ n : ℤ, HasProduct (A n)]
  (d : ∀ (n : ℤ) (i : ℕ), A n i ⟶ A (n + 1) i)
  (e : ∀ (n : ℤ) (i : ℕ), A n i ⟶ A (n + 1) (i + 1))

/-- **Two-band product row.**

Column zero uses its internal differential. Every later column is the sum
of its internal term and the incoming map from the previous column.

Source: derived here. -/
def bandedRow (n : ℤ) : (i : ℕ) → ∏ᶜ A n ⟶ A (n + 1) i
  | 0 => Pi.π (A n) 0 ≫ d n 0
  | i + 1 => Pi.π (A n) (i + 1) ≫ d n (i + 1) + Pi.π (A n) i ≫ e n i

/-- **Differential on the actual product.**

The morphism $D^n$ is the product lift of the two-band rows.

Source: derived here. -/
def bandedDifferential (n : ℤ) : ∏ᶜ A n ⟶ ∏ᶜ A (n + 1) :=
  Pi.lift (bandedRow A d e n)

/-- **Projection of the product differential.**

The $i$th output projection of $D^n$ is its specified row.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem bandedDifferential_comp_π (n : ℤ) (i : ℕ) :
    bandedDifferential A d e n ≫ Pi.π (A (n + 1)) i = bandedRow A d e n i :=
  Pi.lift_comp_π _ _

/-- **Square of the two-band differential.**

The three coordinate identities $d^2=0$, $ed+de=0$ and $e^2=0$ imply
$D^{n+1}\circ D^n=0$ on the actual countable products.

Source: derived here. -/
theorem bandedDifferential_comp
    (hdd : ∀ (n : ℤ) (i : ℕ), d n i ≫ d (n + 1) i = 0)
    (hed : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ d (n + 1) (i + 1) + d n i ≫ e (n + 1) i = 0)
    (hee : ∀ (n : ℤ) (i : ℕ), e n i ≫ e (n + 1) (i + 1) = 0)
    (n : ℤ) : bandedDifferential A d e n ≫ bandedDifferential A d e (n + 1) = 0 := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, bandedDifferential_comp_π, CategoryTheory.Limits.zero_comp]
  cases i with
  | zero =>
      change bandedDifferential A d e n ≫
        (Pi.π (A (n + 1)) 0 ≫ d (n + 1) 0) = 0
      calc
        _ = (bandedDifferential A d e n ≫ Pi.π (A (n + 1)) 0) ≫
            d (n + 1) 0 := (Category.assoc _ _ _).symm
        _ = (Pi.π (A n) 0 ≫ d n 0) ≫ d (n + 1) 0 := by
            rw [bandedDifferential_comp_π]
        _ = 0 := by rw [Category.assoc, hdd, CategoryTheory.Limits.comp_zero]
  | succ i =>
      change bandedDifferential A d e n ≫
        (Pi.π (A (n + 1)) (i + 1) ≫ d (n + 1) (i + 1) +
          Pi.π (A (n + 1)) i ≫ e (n + 1) i) = 0
      have hrow : bandedDifferential A d e n ≫
          (Pi.π (A (n + 1)) (i + 1) ≫ d (n + 1) (i + 1) +
            Pi.π (A (n + 1)) i ≫ e (n + 1) i) =
          bandedRow A d e n (i + 1) ≫ d (n + 1) (i + 1) +
            bandedRow A d e n i ≫ e (n + 1) i := by
        rw [Preadditive.comp_add]
        congr 1
        · rw [← Category.assoc, bandedDifferential_comp_π]
        · rw [← Category.assoc, bandedDifferential_comp_π]
      rw [hrow]
      cases i with
      | zero =>
          simp only [bandedRow, Preadditive.add_comp, Category.assoc, hdd,
            CategoryTheory.Limits.comp_zero, zero_add]
          rw [← Preadditive.comp_add, hed, CategoryTheory.Limits.comp_zero]
      | succ i =>
          simp only [bandedRow, Preadditive.add_comp, Category.assoc, hdd, hee,
            CategoryTheory.Limits.comp_zero, zero_add, add_zero]
          rw [← Preadditive.comp_add, hed, CategoryTheory.Limits.comp_zero]

/-- **Cochain complex of the two-band product differential.**

The terms are the given products, and square-zero follows from the three
coordinate identities.

Source: derived here. -/
def bandedProductComplex
    (hdd : ∀ (n : ℤ) (i : ℕ), d n i ≫ d (n + 1) i = 0)
    (hed : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ d (n + 1) (i + 1) + d n i ≫ e (n + 1) i = 0)
    (hee : ∀ (n : ℤ) (i : ℕ), e n i ≫ e (n + 1) (i + 1) = 0) :
    CochainComplex C ℤ :=
  CochainComplex.of (fun n => ∏ᶜ A n) (bandedDifferential A d e)
    (bandedDifferential_comp A d e hdd hed hee)

/-- **Terms of the product complex.**

Its degree-$n$ object is the actual product of the degree-$n$ coordinates.

Source: derived here. -/
theorem bandedProductComplex_X
    (hdd : ∀ (n : ℤ) (i : ℕ), d n i ≫ d (n + 1) i = 0)
    (hed : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ d (n + 1) (i + 1) + d n i ≫ e (n + 1) i = 0)
    (hee : ∀ (n : ℤ) (i : ℕ), e n i ≫ e (n + 1) (i + 1) = 0)
    (n : ℤ) : (bandedProductComplex A d e hdd hed hee).X n = ∏ᶜ A n :=
  rfl

/-- **Differential of the product complex.**

In adjacent degrees, the cochain differential is the specified two-band
product morphism.

Source: derived here. -/
@[simp]
theorem bandedProductComplex_d
    (hdd : ∀ (n : ℤ) (i : ℕ), d n i ≫ d (n + 1) i = 0)
    (hed : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ d (n + 1) (i + 1) + d n i ≫ e (n + 1) i = 0)
    (hee : ∀ (n : ℤ) (i : ℕ), e n i ≫ e (n + 1) (i + 1) = 0)
    (n : ℤ) : (bandedProductComplex A d e hdd hed hee).d n (n + 1) =
      bandedDifferential A d e n :=
  by simp only [bandedProductComplex, CochainComplex.of_d]

end Differential

section Maps

variable (A A' : ℤ → ℕ → C) [∀ n : ℤ, HasProduct (A n)]
  [∀ n : ℤ, HasProduct (A' n)]
  (d : ∀ (n : ℤ) (i : ℕ), A n i ⟶ A (n + 1) i)
  (e : ∀ (n : ℤ) (i : ℕ), A n i ⟶ A (n + 1) (i + 1))
  (d' : ∀ (n : ℤ) (i : ℕ), A' n i ⟶ A' (n + 1) i)
  (e' : ∀ (n : ℤ) (i : ℕ), A' n i ⟶ A' (n + 1) (i + 1))
  (φ : ∀ (n : ℤ) (i : ℕ), A n i ⟶ A' n i)

/-- **Naturality of the product differential.**

Coordinate maps commuting with the internal and incoming maps commute with
the actual two-band product differential.

Source: derived here. -/
theorem bandedDifferential_naturality
    (hd : ∀ (n : ℤ) (i : ℕ), d n i ≫ φ (n + 1) i = φ n i ≫ d' n i)
    (he : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ φ (n + 1) (i + 1) = φ n i ≫ e' n i)
    (n : ℤ) :
    bandedDifferential A d e n ≫ Pi.map (φ (n + 1)) =
      Pi.map (φ n) ≫ bandedDifferential A' d' e' n := by
  apply Pi.hom_ext
  intro i
  calc
    _ = (bandedDifferential A d e n ≫ Pi.π (A (n + 1)) i) ≫ φ (n + 1) i := by
      rw [Category.assoc, Pi.map_π, ← Category.assoc]
    _ = bandedRow A d e n i ≫ φ (n + 1) i := by
      rw [bandedDifferential_comp_π]
    _ = Pi.map (φ n) ≫ bandedRow A' d' e' n i := by
      cases i with
      | zero =>
          change (Pi.π (A n) 0 ≫ d n 0) ≫ φ (n + 1) 0 =
            Pi.map (φ n) ≫ (Pi.π (A' n) 0 ≫ d' n 0)
          calc
            _ = Pi.π (A n) 0 ≫ (d n 0 ≫ φ (n + 1) 0) := Category.assoc _ _ _
            _ = Pi.π (A n) 0 ≫ (φ n 0 ≫ d' n 0) := by rw [hd]
            _ = (Pi.map (φ n) ≫ Pi.π (A' n) 0) ≫ d' n 0 := by
              rw [Pi.map_π, Category.assoc]
            _ = _ := Category.assoc _ _ _
      | succ i =>
          simp only [bandedRow, Preadditive.add_comp, Preadditive.comp_add]
          congr 1
          · calc
              _ = Pi.π (A n) (i + 1) ≫
                  (d n (i + 1) ≫ φ (n + 1) (i + 1)) := Category.assoc _ _ _
              _ = Pi.π (A n) (i + 1) ≫ (φ n (i + 1) ≫ d' n (i + 1)) := by rw [hd]
              _ = (Pi.map (φ n) ≫ Pi.π (A' n) (i + 1)) ≫ d' n (i + 1) := by
                rw [Pi.map_π, Category.assoc]
              _ = _ := Category.assoc _ _ _
          · calc
              _ = Pi.π (A n) i ≫ (e n i ≫ φ (n + 1) (i + 1)) := Category.assoc _ _ _
              _ = Pi.π (A n) i ≫ (φ n i ≫ e' n i) := by rw [he]
              _ = (Pi.map (φ n) ≫ Pi.π (A' n) i) ≫ e' n i := by
                rw [Pi.map_π, Category.assoc]
              _ = _ := Category.assoc _ _ _
    _ = _ := by rw [Category.assoc, bandedDifferential_comp_π]

/-- **Map of the earned product complexes.**

The cochain map is the actual product of the compatible coordinate maps.

Source: derived here. -/
def bandedProductComplexMap
    (hdd : ∀ (n : ℤ) (i : ℕ), d n i ≫ d (n + 1) i = 0)
    (hed : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ d (n + 1) (i + 1) + d n i ≫ e (n + 1) i = 0)
    (hee : ∀ (n : ℤ) (i : ℕ), e n i ≫ e (n + 1) (i + 1) = 0)
    (hdd' : ∀ (n : ℤ) (i : ℕ), d' n i ≫ d' (n + 1) i = 0)
    (hed' : ∀ (n : ℤ) (i : ℕ),
      e' n i ≫ d' (n + 1) (i + 1) + d' n i ≫ e' (n + 1) i = 0)
    (hee' : ∀ (n : ℤ) (i : ℕ), e' n i ≫ e' (n + 1) (i + 1) = 0)
    (hd : ∀ (n : ℤ) (i : ℕ), d n i ≫ φ (n + 1) i = φ n i ≫ d' n i)
    (he : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ φ (n + 1) (i + 1) = φ n i ≫ e' n i) :
    bandedProductComplex A d e hdd hed hee ⟶
      bandedProductComplex A' d' e' hdd' hed' hee' :=
  CochainComplex.ofHom (fun n => Pi.map (φ n)) (fun n => by
    simpa only [bandedProductComplex, CochainComplex.of_d] using
      (bandedDifferential_naturality A A' d e d' e' φ hd he n).symm)

/-- **Coordinate of the product-complex map.**

The map in degree $n$ is the product of the given maps in that degree.

Source: derived here. -/
@[simp]
theorem bandedProductComplexMap_f
    (hdd : ∀ (n : ℤ) (i : ℕ), d n i ≫ d (n + 1) i = 0)
    (hed : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ d (n + 1) (i + 1) + d n i ≫ e (n + 1) i = 0)
    (hee : ∀ (n : ℤ) (i : ℕ), e n i ≫ e (n + 1) (i + 1) = 0)
    (hdd' : ∀ (n : ℤ) (i : ℕ), d' n i ≫ d' (n + 1) i = 0)
    (hed' : ∀ (n : ℤ) (i : ℕ),
      e' n i ≫ d' (n + 1) (i + 1) + d' n i ≫ e' (n + 1) i = 0)
    (hee' : ∀ (n : ℤ) (i : ℕ), e' n i ≫ e' (n + 1) (i + 1) = 0)
    (hd : ∀ (n : ℤ) (i : ℕ), d n i ≫ φ (n + 1) i = φ n i ≫ d' n i)
    (he : ∀ (n : ℤ) (i : ℕ),
      e n i ≫ φ (n + 1) (i + 1) = φ n i ≫ e' n i)
    (n : ℤ) :
    (bandedProductComplexMap A A' d e d' e' φ hdd hed hee hdd' hed' hee' hd he).f n =
      Pi.map (φ n) :=
  rfl

end Maps

end CochainComplex.NegativeCyclic
