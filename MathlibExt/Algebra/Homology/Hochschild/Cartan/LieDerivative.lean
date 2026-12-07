/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.TensorDerivation
public import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoordinates
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Derivations act on the canonical regular Hochschild mixed complex

For a commutative k-algebra A, the Lie derivative is the sum of D in
every tensor factor. The first-face equation is the Leibniz rule.
The existing cyclic conjugation of the faces gives compatibility with
b and b-prime. The cyclic norm and front-unit insertion then give
compatibility with the canonical B=(1-t)sN operator. These equations
construct a mixed-complex endomorphism; they are not input fields.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The Lie derivative on a regular coefficient tensor word. -/
def lieDerivative (D : Derivation k A A) (n : ℕ) :
    NonUnital.chainLevel k A A n ⟶ NonUnital.chainLevel k A A n :=
  ModuleCat.ofHom (TensorDerivation.level D.toLinearMap n)

/-- The Lie derivative applies D to the head and to every tail factor. -/
@[simp]
theorem lieDerivative_tprod (D : Derivation k A A) (n : ℕ) (m : A) (a : Fin n → A) :
    (lieDerivative k A D n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      D m ⊗ₜ[k] PiTensorProduct.tprod k a +
        ∑ i : Fin n, m ⊗ₜ[k] PiTensorProduct.tprod k (Function.update a i (D (a i))) :=
  TensorDerivation.level_tprod D.toLinearMap n m a

/-- The Lie derivative commutes with the original signed rotation. -/
@[reassoc]
theorem lieDerivative_cyclic (D : Derivation k A A) (n : ℕ) :
    lieDerivative k A D n ≫ NonUnital.cyclicMap k A n =
      NonUnital.cyclicMap k A n ≫ lieDerivative k A D n := by
  apply ModuleCat.hom_ext
  exact TensorDerivation.level_cyclic D.toLinearMap n

/-- The Lie derivative commutes with each integer cyclic residue action. -/
@[reassoc]
theorem lieDerivative_cyclicPower (D : Derivation k A A) (n : ℕ) (j : ℤ) :
    lieDerivative k A D n ≫ NonUnital.cyclicPowerMap k A n j =
      NonUnital.cyclicPowerMap k A n j ≫ lieDerivative k A D n := by
  apply ModuleCat.hom_ext
  have hj := ZMod.natCast_zmod_val (j : ZMod (n + 1))
  change (TensorDerivation.level D.toLinearMap n).comp
      (TensorPower.consCyclicRepresentation k A n (Multiplicative.ofAdd (j : ZMod (n + 1)))) = _
  rw [← hj, TensorPower.consCyclicRepresentation_natCast]
  exact TensorDerivation.level_cyclic_pow D.toLinearMap n _

/-- The Lie derivative commutes with the existing cyclic norm. -/
@[reassoc]
theorem lieDerivative_norm (D : Derivation k A A) (n : ℕ) :
    lieDerivative k A D n ≫ NonUnital.normMap k A n =
      NonUnital.normMap k A n ≫ lieDerivative k A D n := by
  apply ModuleCat.hom_ext
  exact TensorDerivation.level_norm D.toLinearMap n

private theorem dropFirst_update_zero (n : ℕ) (a : Fin (n + 1) → A) (b : A) :
    hochschildDropFirst (Function.update a 0 b) = hochschildDropFirst a := by
  funext i
  simp [hochschildDropFirst]

private theorem dropFirst_update_succ (n : ℕ) (a : Fin (n + 1) → A) (i : Fin n) (b : A) :
    hochschildDropFirst (Function.update a i.succ b) =
      Function.update (hochschildDropFirst a) i b := by
  funext j
  by_cases hj : j = i <;> simp [hochschildDropFirst, hj]

/-- The first Hochschild face commutes with the Lie derivative by the actual Leibniz rule. -/
@[reassoc]
theorem lieDerivative_firstFace (D : Derivation k A A) (n : ℕ) :
    lieDerivative k A D (n + 1) ≫ NonUnital.regularFace k A n 0 =
      NonUnital.regularFace k A n 0 ≫ lieDerivative k A D n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, lieDerivative_tprod, map_add, map_sum,
    NonUnital.regularFace_first_tprod, Fin.sum_univ_succ, dropFirst_update_zero,
    dropFirst_update_succ, Function.update_same]
  have hzero (i : Fin n) : Function.update a i.succ (D (a i.succ)) 0 = a 0 := by simp
  simp only [hzero]
  rw [D.leibniz]
  simp only [smul_eq_mul, mul_comm (a 0) (D m), TensorProduct.add_tmul]
  abel

/-- The existing cyclic face formula transports the first-face Leibniz equation to every signed face. -/
@[reassoc]
theorem lieDerivative_weightedFace (D : Derivation k A A) (n : ℕ) (i : Fin (n + 2)) :
    lieDerivative k A D (n + 1) ≫ ((-1 : ℤ) ^ i.val • NonUnital.regularFace k A n i) =
      ((-1 : ℤ) ^ i.val • NonUnital.regularFace k A n i) ≫ lieDerivative k A D n := by
  rw [NonUnital.regularFace_weighted_conjugate]
  rw [← Category.assoc, ← Category.assoc, lieDerivative_cyclicPower, Category.assoc,
    lieDerivative_firstFace, ← Category.assoc, Category.assoc, lieDerivative_cyclicPower]
  simp only [Category.assoc]

/-- The Lie derivative commutes with the canonical Hochschild boundary. -/
@[reassoc]
theorem lieDerivative_boundary (D : Derivation k A A) (n : ℕ) :
    lieDerivative k A D (n + 1) ≫ (NonUnital.bComplex k A).d (n + 1) n =
      (NonUnital.bComplex k A).d (n + 1) n ≫ lieDerivative k A D n := by
  rw [NonUnital.bComplex_d]
  simp only [comp_sum, sum_comp, lieDerivative_weightedFace]

/-- The same signed-face equations commute with the boundary omitting the last cyclic face. -/
@[reassoc]
theorem lieDerivative_boundaryPrime (D : Derivation k A A) (n : ℕ) :
    lieDerivative k A D (n + 1) ≫ (NonUnital.bPrimeComplex k A).d (n + 1) n =
      (NonUnital.bPrimeComplex k A).d (n + 1) n ≫ lieDerivative k A D n := by
  rw [NonUnital.bPrimeComplex_d]
  simp only [comp_sum, sum_comp]
  apply Finset.sum_congr rfl
  intro i hi
  simpa only [Fin.val_castSucc] using lieDerivative_weightedFace k A D n i.castSucc

/-- The Lie derivative gives an actual endomorphism of the regular Hochschild complex. -/
def lieChainMap (D : Derivation k A A) : NonUnital.bComplex k A ⟶ NonUnital.bComplex k A :=
  ChainComplex.ofHom (lieDerivative k A D) (lieDerivative_boundary k A D)

private theorem extraDegeneracy_apply (n : ℕ) (x : NonUnital.chainLevel k A A n) :
    (NonUnital.extraDegeneracy k A n).hom x = 1 ⊗ₜ[k] TensorPower.consEquiv k A n x := by
  rfl

/-- Killing the algebra unit makes the Lie derivative commute with the native front-unit insertion. -/
@[reassoc]
theorem lieDerivative_extraDegeneracy (D : Derivation k A A) (n : ℕ) :
    lieDerivative k A D n ≫ NonUnital.extraDegeneracy k A n =
      NonUnital.extraDegeneracy k A n ≫ lieDerivative k A D (n + 1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change _ = TensorDerivation.level D.toLinearMap (n + 1) _
  rw [extraDegeneracy_apply, extraDegeneracy_apply]
  simp only [TensorDerivation.level, TensorDerivation.head, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, D.map_one_eq_zero, TensorProduct.zero_tmul, zero_add]
  congr 1
  exact (TensorDerivation.level_coordinates D.toLinearMap n x)

/-- The original norm, unit insertion and rotation formulas give compatibility with the actual Connes B. -/
@[reassoc]
theorem lieDerivative_connesBoundary (D : Derivation k A A) (n : ℕ) :
    lieDerivative k A D n ≫ NonUnital.connesBoundary k A n =
      NonUnital.connesBoundary k A n ≫ lieDerivative k A D (n + 1) := by
  rw [NonUnital.connesBoundary_eq]
  rw [← Category.assoc, ← Category.assoc, lieDerivative_norm, Category.assoc,
    lieDerivative_extraDegeneracy]
  simp only [Category.assoc, comp_sub, sub_comp, Category.comp_id, Category.id_comp]
  rw [lieDerivative_cyclic]

/-- A derivation determines an earned endomorphism of the canonical regular Hochschild mixed complex. -/
def lieMixedMap (D : Derivation k A A) : CyclicConnes.regularMixed k A ⟶ CyclicConnes.regularMixed k A where
  underlying := lieChainMap k A D
  comm_B' n := by
    simpa only [CyclicConnes.regularMixed, MixedComplex.ofBoundaryHomotopy_B,
      NonUnital.connesBoundaryHomotopy_hom] using lieDerivative_connesBoundary k A D n

variable {A} {B : Type w} [CommRing B] [Algebra k B]

/-- Intertwining algebra derivations give naturality of their actual regular-word Lie operators. -/
theorem lieDerivative_naturality (f : A →ₐ[k] B) (DA : Derivation k A A) (DB : Derivation k B B)
    (hD : ∀ a, f (DA a) = DB (f a)) (n : ℕ) :
    (TensorPower.consLevelMap f.toLinearMap n).comp (lieDerivative k A DA n).hom =
      (lieDerivative k B DB n).hom.comp (TensorPower.consLevelMap f.toLinearMap n) :=
  TensorDerivation.level_naturality f.toLinearMap DA.toLinearMap DB.toLinearMap
    (LinearMap.ext hD) n

end ModuleCat.Algebra.Hochschild.Cartan
