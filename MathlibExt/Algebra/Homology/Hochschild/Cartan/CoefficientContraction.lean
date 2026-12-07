/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientBoundaryMatrix

/-!
# Contraction on symmetric Hochschild coefficients

For a derivation D of a commutative k-algebra A and a symmetric
A-module M, contraction in degree n+1 is the signed last-factor
derivative acting on M. The native coefficient extension earns its
anticommutation with b. This module transports that calculation to
the existing symmetric Hochschild complex without replacing its
objects, differential or normalization.

The scalar, algebra and coefficient universes remain independent.
No Connes operator on arbitrary coefficient modules is required.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.Coefficients

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

local notation "K" => Symmetric.chainComplex k A M

/-- Contraction on the existing symmetric coefficient complex, with the native signed last face. -/
def contraction (D : Derivation k A A) (n : ℕ) : K.X (n + 1) ⟶ K.X n :=
  CoefficientExtension.contraction k A M D n

/-- The actual tensor formula retains the coefficient action and the alternating sign. -/
theorem contraction_tprod (D : Derivation k A A) (n : ℕ) (m : M) (a : Fin (n + 1) → A) :
    (contraction k A M D n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      (-1 : k) ^ (n + 2) •
        (D (a (Fin.last n)) • m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildDropLast a)) :=
  CoefficientExtension.contraction_tprod k A M D n m a

/-- The symmetric coefficient boundary and contraction anticommute in every degree. -/
theorem contraction_b (D : Derivation k A A) (n : ℕ) :
    K.d (n + 2) (n + 1) ≫ contraction k A M D n +
      contraction k A M D (n + 1) ≫ K.d (n + 1) n = 0 := by
  simpa only [CoefficientExtension.base_boundary, contraction] using
    CoefficientExtension.anticommutation k A M D n

/-- Evaluating the earned graded commutator keeps both actual boundary terms. -/
theorem contraction_b_apply (D : Derivation k A A) (n : ℕ) (x : K.X (n + 2)) :
    (contraction k A M D n).hom (K.d (n + 2) (n + 1) x) +
      K.d (n + 1) n ((contraction k A M D (n + 1)).hom x) = 0 := by
  exact ConcreteCategory.congr_hom (contraction_b k A M D n) x

/-- The lower boundary of a contracted chain is the negative contraction of its boundary. -/
theorem boundary_contraction (D : Derivation k A A) (n : ℕ) (x : K.X (n + 2)) :
    K.d (n + 1) n ((contraction k A M D (n + 1)).hom x) =
      -(contraction k A M D n).hom (K.d (n + 2) (n + 1) x) := by
  have h := contraction_b_apply k A M D n x
  calc
    _ = -(contraction k A M D n).hom (K.d (n + 2) (n + 1) x) +
        ((contraction k A M D n).hom (K.d (n + 2) (n + 1) x) +
          K.d (n + 1) n ((contraction k A M D (n + 1)).hom x)) := by abel
    _ = _ := by rw [h, add_zero]

/-- Contraction takes a cycle of degree n+2 to a cycle of degree n+1. -/
theorem contraction_cycle (D : Derivation k A A) (n : ℕ) (x : K.X (n + 2))
    (hx : K.d (n + 2) (n + 1) x = 0) :
    K.d (n + 1) n ((contraction k A M D (n + 1)).hom x) = 0 := by
  rw [boundary_contraction, hx, map_zero, neg_zero]

/-- Contracting a boundary produces a boundary with the actual negative primitive. -/
theorem contraction_boundary (D : Derivation k A A) (n : ℕ) (x : K.X (n + 2)) :
    (contraction k A M D n).hom (K.d (n + 2) (n + 1) x) =
      K.d (n + 1) n (-((contraction k A M D (n + 1)).hom x)) := by
  rw [map_neg, boundary_contraction, neg_neg]

/-- The bottom boundary is zero for the native symmetric coefficient complex. -/
theorem boundary_one_zero : K.d 1 0 = 0 :=
  Symmetric.boundary_one_zero k A M

/-- Every degree-one coefficient chain is a cycle; contraction still retains its derivative. -/
theorem degree_one_cycle (x : K.X 1) : K.d 1 0 x = 0 := by
  simpa only [boundary_one_zero]

/-- A pure degree-one chain contracts to its coefficient acted on by the derivative. -/
theorem contraction_zero_tprod (D : Derivation k A A) (m : M) (a : Fin 1 → A) :
    (contraction k A M D 0).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      D (a 0) • m ⊗ₜ[k] PiTensorProduct.tprod k (hochschildDropLast a) := by
  simpa using contraction_tprod k A M D 0 m a

end ModuleCat.Algebra.Hochschild.Cartan.Coefficients
