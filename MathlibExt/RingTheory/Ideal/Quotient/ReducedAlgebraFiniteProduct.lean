/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Nilradical reduction of a finite product of algebras

An element of a finite product is nilpotent exactly when each coordinate is nilpotent:
the finitely many coordinate exponents have a common upper bound. The comparison from
the reduction of the product to the product of the reductions is therefore an algebra
equivalence. No nonemptiness assumption is required.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace CommAlgCat

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} [Finite ι] (A : ι → CommAlgCat.{w} R)

local notation "red[" B "]" => (Functor.obj (reductionFunctor R) B : CommAlgCat R)
local notation "q[" X "]" => Ideal.Quotient.mk (nilradical X)

/-- Nilpotence in a finite product is equivalent to nilpotence in each coordinate. The maximum
of the coordinate exponents (zero for an empty family) works in every coordinate. -/
theorem isNilpotent_finitePi_iff (x : ∀ i, A i) : IsNilpotent x ↔ ∀ i, IsNilpotent (x i) := by
  constructor
  · intro h i
    exact h.map (Pi.evalRingHom (fun j ↦ A j) i)
  · intro h
    classical
    let := Fintype.ofFinite ι
    choose n hn using h
    refine ⟨Finset.univ.sup n, funext fun i ↦ ?_⟩
    change (x i) ^ (Finset.univ.sup n) = 0
    exact pow_eq_zero_of_le (Finset.le_sup (f := n) (Finset.mem_univ i)) (hn i)

/-- Equality in the reduction of the product is exactly coordinatewise equality of residue
classes. For the converse, the coordinate differences have a common nilpotence exponent. -/
theorem reductionFinitePi_mk_eq_iff (x y : ∀ i, A i) :
    q[(∀ j, A j)] x = q[(∀ j, A j)] y ↔ ∀ i, q[A i] (x i) = q[A i] (y i) := by
  simp only [Ideal.Quotient.eq, mem_nilradical]
  exact isNilpotent_finitePi_iff A (x - y)

/-- Reduction of a finite product is algebra-equivalent to the product of the reductions.
The forward map is assembled from the algebra projections descended to the quotients. -/
def reductionFinitePiEquiv : ((∀ i, A i) ⧸ nilradical (∀ i, A i)) ≃ₐ[R] (∀ i, red[A i]) := by
  refine AlgEquiv.ofBijective (AlgHom.pi fun i ↦ Ideal.quotientMapₐ (nilradical (A i))
    (Pi.evalAlgHom R (fun j ↦ A j) i) fun _ hx ↦
      mem_nilradical.mpr ((mem_nilradical.mp hx).map (Pi.evalRingHom (fun j ↦ A j) i)))
    ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (reductionFinitePi_mk_eq_iff A x y).2 (fun i ↦ congrFun h i)
  · intro y
    choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    exact ⟨q[(∀ j, A j)] x, funext hx⟩

/-- On a representative tuple, the forward map takes each coordinate's residue class. -/
@[simp]
theorem reductionFinitePiEquiv_mk (x : ∀ i, A i) (i : ι) :
    reductionFinitePiEquiv A (q[(∀ j, A j)] x) i = q[A i] (x i) := rfl

/-- The inverse takes a tuple of residue classes to the residue class of any tuple of
representatives. Coordinatewise equality of classes makes this independent of the choice. -/
@[simp]
theorem reductionFinitePiEquiv_symm_mk (x : ∀ i, A i) :
    (reductionFinitePiEquiv A).symm (fun i ↦ q[A i] (x i)) = q[(∀ j, A j)] x :=
  (reductionFinitePiEquiv A).symm_apply_apply (q[(∀ j, A j)] x)

/-- After bundling the product in the same category as the factors, the projection of the
comparison is exactly the image of the original projection under the reduction functor. -/
theorem evalAlgHom_comp_reductionFinitePiEquiv {κ : Type w} [Finite κ]
    (B : κ → CommAlgCat.{w} R) (i : κ) :
    (Pi.evalAlgHom R (fun j ↦ red[B j]) i).comp (reductionFinitePiEquiv B).toAlgHom =
      ((reductionFunctor R).map (ofHom (Pi.evalAlgHom R (fun j ↦ B j) i))).hom := rfl

/-- Reducing the original `i`th projection of the inverse value reads the input residue
at `i`. -/
theorem reductionMap_evalAlgHom_reductionFinitePiEquiv_symm {κ : Type w} [Finite κ]
    (B : κ → CommAlgCat.{w} R) (y : ∀ j, red[B j]) (i : κ) :
    reductionMap (ofHom (Pi.evalAlgHom R (fun j ↦ B j) i))
      ((reductionFinitePiEquiv B).symm y) = y i :=
  congrFun ((reductionFinitePiEquiv B).apply_symm_apply y) i

end CommAlgCat
