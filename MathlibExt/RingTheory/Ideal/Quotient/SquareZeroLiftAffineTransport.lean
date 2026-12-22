/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.Derivation.ToSquareZero

/-!
# Affine transport of square-zero algebra lifts

For compatible quotient points, postcomposition takes lifts to lifts. In the native
coordinates by derivations, its linear part is the restriction of the algebra map to
the ideals. Its translation is the image of the source origin minus the target origin.
The scalar towers encode the two chosen origin lifts.
-/

@[expose] public section

noncomputable section

namespace Ideal

variable {K P B C : Type*} [CommRing K] [CommRing P] [CommRing B] [CommRing C]
  [Algebra K P] [Algebra K B] [Algebra K C] [Algebra P B] [Algebra P C]
  [IsScalarTower K P B] [IsScalarTower K P C]
  (I : Ideal B) (J : Ideal C) (g : B →ₐ[K] C) (hg : I ≤ J.comap g)
  (hq : (quotientMapₐ J g hg).comp (IsScalarTower.toAlgHom K P (B ⧸ I)) =
    IsScalarTower.toAlgHom K P (C ⧸ J))

include hq in
private theorem origin_difference_mem (x : P) :
    g (algebraMap P B x) - algebraMap P C x ∈ J := by
  apply Quotient.eq.mp
  have h := DFunLike.congr_fun hq x
  change quotientMapₐ J g hg (Quotient.mk I (algebraMap P B x)) =
    Quotient.mk J (algebraMap P C x) at h
  simpa only [quotient_map_mkₐ, Quotient.mkₐ_eq_mk] using h

/-- Postcompose the native lifting fiber by `g`, assuming its quotient map carries the
source quotient point to the target quotient point. -/
def squareZeroLiftFiberMap :
    { f : P →ₐ[K] B // (Quotient.mkₐ K I).comp f = IsScalarTower.toAlgHom K P (B ⧸ I) } →
      { f : P →ₐ[K] C // (Quotient.mkₐ K J).comp f = IsScalarTower.toAlgHom K P (C ⧸ J) } :=
  fun f ↦ ⟨g.comp f.val, by
    rw [← AlgHom.comp_assoc, ← quotient_map_comp_mkₐ J g hg, AlgHom.comp_assoc,
      f.property, hq]⟩

/-- On each lift, the fiber map is the original algebra homomorphism followed by `g`. -/
theorem squareZeroLiftFiberMap_apply
    (f : { f : P →ₐ[K] B // (Quotient.mkₐ K I).comp f = IsScalarTower.toAlgHom K P (B ⧸ I) }) :
    (squareZeroLiftFiberMap I J g hg hq f).val = g.comp f.val := rfl

include hq in
/-- Restriction to the ideals is linear over `P` for the two chosen lifts: their discrepancy
under `g` lies in `J` and therefore acts by zero on `J`. -/
def squareZeroLiftIdealMap (hJ : J ^ 2 = ⊥) : I →ₗ[P] J where
  toFun a := ⟨g a, hg a.property⟩
  map_add' a b := Subtype.ext (g.map_add (a : B) (b : B))
  map_smul' x a := by
    apply Subtype.ext
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Algebra.smul_def]
    change g ((algebraMap P B x) * (a : B)) = (algebraMap P C x) * g a
    rw [map_mul, ← sub_eq_zero, ← sub_mul, ← Ideal.mem_bot, ← hJ, pow_two]
    exact Ideal.mul_mem_mul (origin_difference_mem I J g hg hq x) (hg a.property)

/-- In the native derivation coordinates, postcomposition is affine: apply the restricted
ideal map to the derivation and add the coordinate of the transported source origin. -/
theorem squareZeroLiftFiberMap_affine (hI : I ^ 2 = ⊥) (hJ : J ^ 2 = ⊥) (d : Derivation K P I) :
    (derivationToSquareZeroEquivLift J hJ).symm
        (squareZeroLiftFiberMap I J g hg hq (derivationToSquareZeroEquivLift I hI d)) =
      (squareZeroLiftIdealMap I J g hg hq hJ).compDer d +
        (derivationToSquareZeroEquivLift J hJ).symm
          (squareZeroLiftFiberMap I J g hg hq (derivationToSquareZeroEquivLift I hI 0)) := by
  apply Derivation.ext
  intro x
  apply Subtype.ext
  change g ((d x : B) + algebraMap P B x) - algebraMap P C x =
    g (d x) + (g ((0 : B) + algebraMap P B x) - algebraMap P C x)
  rw [zero_add, map_add, add_sub_assoc]

end Ideal
