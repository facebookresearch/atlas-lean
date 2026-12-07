/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectiveWindow

/-!
# The second upward Cartan component and its first B equation

In degree two the literal upward homotopy is
-(1,D(b),c,a) -(1,b,D(c),a) -(1,D(c),a,b).
All three summands are built from the existing signed rotation,
coefficient derivative and unit insertion. The native degree-two B
formula proves that B E_1 and E_2 B both vanish after normalization.

Only these connective components are asserted. The general higher E
cancellation remains separate from the maps and equations proved here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- A regular degree-three tensor word. -/
abbrev wordThree (a b c d : A) : NonUnital.chainLevel k A A 3 :=
  word k A 3 a (Fin.cons b (Fin.cons c (fun _ : Fin 1 => d)))

/-- The degree-three signed rotation has its native negative sign. -/
theorem cyclic_three_word (a b c d : A) :
    (NonUnital.cyclicMap k A 3).hom (wordThree k A a b c d) = -wordThree k A d a b c := by
  simpa [NonUnital.cyclicMap, wordThree, word, Fin.tail] using
    TensorPower.consCyclicOperator_tmul k A 3
      (Fin.cons a (Fin.cons b (Fin.cons c (fun _ : Fin 1 => d))))

/-- The second upward Cartan component uses three actual cyclic/head/insertion composites. -/
def homotopyTwo (D : Derivation k A A) :
    NonUnital.chainLevel k A A 2 ⟶ NonUnital.chainLevel k A A 3 :=
  -(NonUnital.cyclicMap k A 2 ≫ NonUnital.cyclicMap k A 2 ≫
      headDerivative k A D 2 ≫ NonUnital.extraDegeneracy k A 2) -
    (NonUnital.cyclicMap k A 2 ≫ headDerivative k A D 2 ≫
      NonUnital.cyclicMap k A 2 ≫ NonUnital.extraDegeneracy k A 2) -
    (NonUnital.cyclicMap k A 2 ≫ headDerivative k A D 2 ≫ NonUnital.extraDegeneracy k A 2)

/-- The three actual composites have the source degree-two homotopy values. -/
@[simp]
theorem homotopyTwo_word (D : Derivation k A A) (a b c : A) :
    (homotopyTwo k A D).hom (wordTwo k A a b c) =
      -wordThree k A 1 (D b) c a -
        wordThree k A 1 b (D c) a - wordThree k A 1 (D c) a b := by
  simp only [homotopyTwo, ModuleCat.hom_sub, ModuleCat.hom_neg, ModuleCat.hom_comp,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, NonUnital.cyclicMap]
  simp [NonUnital.consCyclic_triple_value, headDerivative_tprod,
    NonUnital.extraDegeneracy, NonUnital.extraDegeneracyWith_tprod,
    wordThree, wordTwo, word]

/-- The canonical degree-two B is the finite norm followed by native unit insertion and signed rotation. -/
theorem boundaryB_two_word (a b c : A) :
    (NonUnital.connesBoundary k A 2).hom (wordTwo k A a b c) =
      wordThree k A 1 a b c + wordThree k A c 1 a b +
        wordThree k A 1 c a b + wordThree k A b 1 c a +
          wordThree k A 1 b c a + wordThree k A a 1 b c := by
  rw [NonUnital.connesBoundary_eq]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, NonUnital.normMap]
  rw [TensorPower.consNorm_eq_sum]
  simp only [LinearMap.sum_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero, Module.End.one_apply, pow_one, pow_two, Module.End.mul_apply,
    NonUnital.consCyclic_triple_value, zero_add, map_add]
  simp only [NonUnital.extraDegeneracy, NonUnital.extraDegeneracyWith_tprod]
  simp only [ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.sub_apply, LinearMap.id_apply,
    map_add, cyclic_three_word, sub_neg_eq_add]
  abel

/-- Any actual unit tail vanishes under the factorwise normalization projection. -/
theorem normalization_word_unit (n : ℕ) (m : A) (a : Fin n → A)
    (i : Fin n) (hi : a i = 1) :
    (normalization k A n).hom (word k A n m a) = 0 := by
  rw [normalization_word]
  have hunit : (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ 1 = 0 := by
    apply Submodule.Quotient.eq_zero_iff_mem.mpr
    exact Submodule.subset_span (by simp)
  have h : PiTensorProduct.tprod k
      (fun j => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a j)) = 0 :=
    (PiTensorProduct.tprod k).map_coord_zero i (by rw [hi, hunit])
  rw [h, TensorProduct.tmul_zero]

private theorem normalize_three_first_unit (a b c : A) :
    (normalization k A 3).hom (wordThree k A a 1 b c) = 0 :=
  normalization_word_unit k A 3 a _ 0 rfl

private theorem normalize_three_second_unit (a b c : A) :
    (normalization k A 3).hom (wordThree k A a b 1 c) = 0 :=
  normalization_word_unit k A 3 a _ 1 rfl

private theorem normalize_three_last_unit (a b c : A) :
    (normalization k A 3).hom (wordThree k A a b c 1) = 0 :=
  normalization_word_unit k A 3 a _ 2 rfl

/-- Native B kills a unit-head degree-two word after the actual normalization projection. -/
theorem normalized_B_two_unit_head (a b : A) :
    (normalization k A 3).hom
      ((NonUnital.connesBoundary k A 2).hom (wordTwo k A 1 a b)) = 0 := by
  rw [boundaryB_two_word]
  simp only [map_add, normalize_three_first_unit, normalize_three_second_unit,
    normalize_three_last_unit, add_zero]

/-- The second upward component kills the actual degree-one B-image after normalization. -/
@[reassoc]
theorem B_one_homotopyTwo_normalized (D : Derivation k A A) :
    NonUnital.connesBoundary k A 1 ≫ homotopyTwo k A D ≫ normalization k A 3 = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = fun _ : Fin 1 => a 0 := by funext i; exact congrArg a (Subsingleton.elim i 0)
  rw [ha]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, boundaryB_one_word, map_add, map_sub,
    homotopyTwo_word, map_neg, D.map_one_eq_zero, normalize_three_first_unit,
    normalize_three_second_unit, normalize_three_last_unit, wordThree, word,
    TensorProduct.zero_tmul, map_zero, sub_zero, zero_sub, neg_zero, add_zero,
    ModuleCat.hom_zero, LinearMap.zero_apply]

/-- The actual B of the first upward component vanishes after the same normalization. -/
@[reassoc]
theorem homotopyOne_B_two_normalized (D : Derivation k A A) :
    homotopyOne k A D ≫ NonUnital.connesBoundary k A 2 ≫ normalization k A 3 = 0 := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = fun _ : Fin 1 => a 0 := by funext i; exact congrArg a (Subsingleton.elim i 0)
  rw [ha]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, homotopyOne_tprod,
    ModuleCat.hom_zero, LinearMap.zero_apply] using normalized_B_two_unit_head k A (D (a 0)) m

/-- The full degree-one upward-homotopy/B graded commutator vanishes after normalization. -/
theorem homotopy_B_one_normalized (D : Derivation k A A) :
    (NonUnital.connesBoundary k A 1 ≫ homotopyTwo k A D +
      homotopyOne k A D ≫ NonUnital.connesBoundary k A 2) ≫ normalization k A 3 = 0 := by
  rw [add_comp, B_one_homotopyTwo_normalized, homotopyOne_B_two_normalized, add_zero]

end ModuleCat.Algebra.Hochschild.Cartan
