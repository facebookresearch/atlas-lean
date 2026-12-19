/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Order.Setoid.Basic
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebra

/-!
# Nilradical reduction of binary products of commutative algebras

The reductions of the two projections define an algebra equivalence
`(A × B)_red ≃ₐ[R] A_red × B_red`. The inverse pairs representatives. The quotient
relations agree because a pair is nilpotent precisely when both its coordinates are
nilpotent, using the sum of the two nilpotence exponents for the converse.
The nilradical reduction functor therefore preserves the limit of each pair diagram.
-/

@[expose] public section

open CategoryTheory Limits

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] (A B : CommAlgCat.{v} R)

local notation "Red[" A "]" => (Functor.obj (reductionFunctor R) A : CommAlgCat R)
local notation "ProdAlg[" A "," B "]" => CommAlgCat.of R (A × B)

/-- The algebra map from the reduction of `A × B` to `A_red × B_red` has as its two
coordinates the images of the product projections under the reduction functor. -/
def reductionProdMap : Red[ProdAlg[A,B]] →ₐ[R] Red[A] × Red[B] :=
  ((reductionFunctor R).map (ofHom (AlgHom.fst R A B))).hom.prod
    ((reductionFunctor R).map (ofHom (AlgHom.snd R A B))).hom

/-- On a representative `(a,b)`, the two coordinates are the residue classes of `a` and `b`. -/
@[simp]
theorem reductionProdMap_mk (a : A) (b : B) :
    reductionProdMap A B (Ideal.Quotient.mk (nilradical (A × B)) (a, b)) =
      (Ideal.Quotient.mk (nilradical A) a, Ideal.Quotient.mk (nilradical B) b) := rfl

/-- Reduction of the binary product is equivalent to the product of the reductions.
The forward map reads the two quotient coordinates and the inverse pairs representatives. -/
def reductionProdEquiv : Red[ProdAlg[A,B]] ≃ₐ[R] Red[A] × Red[B] := by
  let e₀ : Quotient (nilradical (A × B)).quotientRel ≃
      Quotient ((nilradical A).quotientRel.prod (nilradical B).quotientRel) :=
    Quotient.congrRight fun x y ↦ by
      change (nilradical (A × B)).quotientRel x y ↔
        (nilradical A).quotientRel x.1 y.1 ∧ (nilradical B).quotientRel x.2 y.2
      simp only [Submodule.quotientRel_def, mem_nilradical]
      constructor
      · intro h
        exact ⟨h.map (RingHom.fst A B), h.map (RingHom.snd A B)⟩
      · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
        refine ⟨n + m, Prod.ext ?_ ?_⟩
        · change (x.1 - y.1) ^ (n + m) = 0
          rw [pow_add, hn, zero_mul]
        · change (x.2 - y.2) ^ (n + m) = 0
          rw [pow_add, hm, mul_zero]
  let e : Red[ProdAlg[A,B]] ≃ Red[A] × Red[B] :=
    e₀.trans (Setoid.prodQuotientEquiv (nilradical A).quotientRel (nilradical B).quotientRel).symm
  have h (x : Red[ProdAlg[A,B]]) : e x = reductionProdMap A B x := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  exact
    { e with
      map_mul' := fun x y ↦ by
        change e (x * y) = e x * e y
        rw [h, h, h, map_mul]
      map_add' := fun x y ↦ by
        change e (x + y) = e x + e y
        rw [h, h, h, map_add]
      commutes' := fun r ↦ by
        change e (algebraMap R _ r) = algebraMap R _ r
        rw [h, AlgHom.commutes] }

/-- The algebra equivalence has the actual map induced by reduction of the two projections
as its underlying algebra homomorphism. -/
@[simp]
theorem reductionProdEquiv_toAlgHom :
    (reductionProdEquiv A B).toAlgHom = reductionProdMap A B := by
  apply AlgHom.ext
  intro x
  obtain ⟨⟨a, b⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The inverse sends the two residue classes of `a` and `b` to the residue class of `(a,b)`. -/
@[simp]
theorem reductionProdEquiv_symm_mk (a : A) (b : B) :
    (reductionProdEquiv A B).symm
      (Ideal.Quotient.mk (nilradical A) a, Ideal.Quotient.mk (nilradical B) b) =
      Ideal.Quotient.mk (nilradical (A × B)) (a, b) := rfl

/-- The fan on the two algebra projections with tip the ordinary product algebra. -/
abbrev cartesianBinaryFan : BinaryFan A B :=
  BinaryFan.mk (ofHom (AlgHom.fst R A B)) (ofHom (AlgHom.snd R A B))

/-- Pairing the two algebra maps gives the limit of the fan on the product algebra. -/
def cartesianBinaryFanIsLimit : IsLimit (cartesianBinaryFan A B) := by
  refine BinaryFan.IsLimit.mk _ (fun f g ↦ ofHom (f.hom.prod g.hom)) ?_ ?_ ?_
  · intro T f g
    apply hom_ext
    rfl
  · intro T f g
    apply hom_ext
    rfl
  · intro T f g k hf hg
    apply hom_ext
    apply AlgHom.ext
    intro x
    exact Prod.ext (congrArg (fun m : T ⟶ A ↦ m x) hf) (congrArg (fun m : T ⟶ B ↦ m x) hg)

/-- The reduction functor carries the product-algebra fan to a limit cone. Its comparison with
the product of the reductions is the isomorphism induced by `reductionProdEquiv`. -/
def reductionCartesianBinaryFanIsLimit :
    IsLimit ((reductionFunctor R).mapCone (cartesianBinaryFan A B)) := by
  refine (isLimitMapConeBinaryFanEquiv (reductionFunctor R)
    (ofHom (AlgHom.fst R A B)) (ofHom (AlgHom.snd R A B))).symm ?_
  let e : Red[ProdAlg[A,B]] ≅ ProdAlg[Red[A],Red[B]] := isoMk (reductionProdEquiv A B)
  refine (cartesianBinaryFanIsLimit Red[A] Red[B]).ofIsoLimit (BinaryFan.ext e ?_ ?_).symm
  · apply hom_ext
    change _ = (AlgHom.fst R Red[A] Red[B]).comp (reductionProdEquiv A B).toAlgHom
    rw [reductionProdEquiv_toAlgHom]
    rfl
  · apply hom_ext
    change _ = (AlgHom.snd R Red[A] Red[B]).comp (reductionProdEquiv A B).toAlgHom
    rw [reductionProdEquiv_toAlgHom]
    rfl

/-- The actual nilradical reduction functor preserves the limit of the binary pair diagram
of two commutative `R`-algebras. -/
theorem preservesLimit_pair_reductionFunctor :
    PreservesLimit (pair A B) (reductionFunctor R) :=
  preservesLimit_of_preserves_limit_cone (cartesianBinaryFanIsLimit A B)
    (reductionCartesianBinaryFanIsLimit A B)

end CommAlgCat
