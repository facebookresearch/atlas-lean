/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.TransgressionBoundary
public import MathlibExt.Algebra.Homology.ChainComplex.ContractionPowers

/-!
# Native unit insertion and the Cartan correction tails

The b-prime contraction gives the actual unit-insertion boundary
equation. The signed last face changes it to
s b = 1-t-b-prime s.
Insertion followed by contraction is t H. The two correction tails
that rotate the inserted unit are killed by the actual normalization
projection, including the degree-zero derivative-of-one endpoint.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.UnitInsertion

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
local notation "W" => NonUnital.chainLevel k A A

/-- The actual contraction value in every tensor degree. -/
theorem contraction_word (D : Derivation k A A) (n : ℕ) (m : A) (a : Fin (n + 1) → A) :
    (contraction k A D n).hom (word k A (n + 1) m a) =
      -((-1 : k) ^ (n + 1) •
        word k A n (D (a (Fin.last n)) * m) (hochschildDropLast a)) := by
  simp only [contraction, ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.neg_apply,
    LinearMap.comp_apply]
  rw [TangentFaces.cycle_word, map_smul, headDerivative_tprod,
    map_smul, NonUnital.regularFace_first_tprod]
  simp only [Fin.cons_zero, hochschildDropFirst, Fin.cons_succ]

/-- The native b-prime contraction's component is the original front-unit map. -/
theorem prime_component (n : ℕ) :
    (NonUnital.bPrimeContraction k A).contractionComponent n =
      NonUnital.extraDegeneracy k A n := by
  exact NonUnital.bPrimeContraction_hom k A n

/-- The actual b-prime contraction equation in positive degree. -/
theorem prime_equation (n : ℕ) :
    (NonUnital.bPrimeComplex k A).d (n + 1) n ≫ NonUnital.extraDegeneracy k A n +
      NonUnital.extraDegeneracy k A (n + 1) ≫ (NonUnital.bPrimeComplex k A).d (n + 2) (n + 1) =
        𝟙 (W (n + 1)) := by
  simpa only [prime_component] using (NonUnital.bPrimeContraction k A).contraction_succ n

/-- The signed last face after unit insertion is minus the existing rotation. -/
theorem signed_last (n : ℕ) :
    NonUnital.extraDegeneracy k A n ≫
      ((-1 : ℤ) ^ (n + 1) • NonUnital.regularFace k A n (Fin.last (n + 1))) =
        -NonUnital.cyclicMap k A n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_neg,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    NonUnital.extraDegeneracy, NonUnital.extraDegeneracyWith_tprod,
    NonUnital.regularFace_last_tprod, mul_one]
  have ht := TensorPower.consCyclicOperator_tmul k A n (Fin.cons m a)
  simpa only [NonUnital.cyclicMap, Fin.cons_zero, Fin.tail_cons, hochschildDropLast,
    ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one,
    pow_succ, mul_neg_one, neg_smul, smul_neg, neg_neg] using congrArg Neg.neg ht

/-- The full native unit-insertion boundary equation retains b-prime and the signed rotation. -/
theorem boundary_equation (n : ℕ) :
    NonUnital.extraDegeneracy k A (n + 1) ≫ (NonUnital.bComplex k A).d (n + 2) (n + 1) =
      𝟙 (W (n + 1)) - NonUnital.cyclicMap k A (n + 1) -
        (NonUnital.bPrimeComplex k A).d (n + 1) n ≫ NonUnital.extraDegeneracy k A n := by
  rw [NonUnital.bComplex_d_eq_bPrime_add_last, comp_add, signed_last]
  have h := prime_equation k A n
  have h' := congrArg (fun f =>
    f - (NonUnital.bPrimeComplex k A).d (n + 1) n ≫ NonUnital.extraDegeneracy k A n) h
  have h'' := congrArg (fun f => f - NonUnital.cyclicMap k A (n + 1)) h'
  convert h'' using 1 <;> abel

/-- Insertion followed by the actual contraction is the cyclic head derivative in every degree. -/
theorem contraction_equation (D : Derivation k A A) (n : ℕ) :
    NonUnital.extraDegeneracy k A n ≫ contraction k A D n =
      NonUnital.cyclicMap k A n ≫ headDerivative k A D n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, NonUnital.extraDegeneracy,
    NonUnital.extraDegeneracyWith_tprod, contraction_word, mul_one]
  have ht := TensorPower.consCyclicOperator_tmul k A n (Fin.cons m a)
  have hd := congrArg (fun x => (headDerivative k A D n).hom x) ht
  simpa only [NonUnital.cyclicMap, Fin.cons_zero, Fin.tail_cons, headDerivative_tprod,
    map_smul, hochschildDropLast, pow_succ, mul_neg_one, neg_smul, neg_neg] using hd.symm

/-- Rotating the inserted unit creates an actual unit tail killed by normalization. -/
@[reassoc]
theorem rotation_normalization (n : ℕ) :
    NonUnital.extraDegeneracy k A n ≫ NonUnital.cyclicMap k A (n + 1) ≫
      normalization k A (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, NonUnital.extraDegeneracy,
    NonUnital.extraDegeneracyWith_tprod, TangentFaces.cycle_word, map_smul,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [normalization_word_unit k A (n + 1) _ _ 0 rfl, smul_zero]

/-- The rotated inserted unit remains a genuine tail after contraction in positive degree. -/
@[reassoc]
theorem rotation_contraction_normalization_succ (D : Derivation k A A) (n : ℕ) :
    NonUnital.extraDegeneracy k A (n + 1) ≫ NonUnital.cyclicMap k A (n + 2) ≫
      contraction k A D (n + 1) ≫ normalization k A (n + 1) = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, NonUnital.extraDegeneracy,
    NonUnital.extraDegeneracyWith_tprod, TangentFaces.cycle_word, map_smul,
    contraction_word, map_neg, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hunit : hochschildDropLast
      (Fin.cons (1 : A) (hochschildDropLast (Fin.cons m a))) 0 = 1 := rfl
  rw [normalization_word_unit k A (n + 1) _ _ 0 hunit, smul_zero, neg_zero, smul_zero]

/-- The degree-zero rotated-unit endpoint vanishes because the actual derivation kills one. -/
@[reassoc]
theorem rotation_contraction_normalization_zero (D : Derivation k A A) :
    NonUnital.extraDegeneracy k A 0 ≫ NonUnital.cyclicMap k A 1 ≫
      contraction k A D 0 ≫ normalization k A 0 = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = fun i : Fin 0 => Fin.elim0 i := by funext i; exact Fin.elim0 i
  rw [ha]
  simp [NonUnital.extraDegeneracy, NonUnital.extraDegeneracyWith_tprod,
    NonUnital.consCyclic_pair_value, contraction_zero_tprod, D.map_one_eq_zero,
    wordZero, wordOne, word, ModuleCat.hom_comp]

end ModuleCat.Algebra.Hochschild.Cartan.UnitInsertion
