/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.FullNormalization

/-!
# The actual normalized contraction

The raw last-factor contraction sends every scalar-unit tail relation
to zero after target normalization. The existing coefficient tensor
quotient therefore constructs its normalized component. Its defining
projection equation is earned from that unit-tail calculation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- An actual unit tail is killed by contraction followed by target normalization. -/
theorem contraction_unit_normalization (D : Derivation k A A) (n : ℕ)
    (m : A) (a : Fin (n + 1) → A) (i : Fin (n + 1)) (hi : a i = 1) :
    (normalization k A n).hom
      ((contraction k A D n).hom (word k A (n + 1) m a)) = 0 := by
  rw [UnitInsertion.contraction_word, map_neg, map_smul]
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro hi
    rw [hi, D.map_one_eq_zero, zero_mul]
    simp only [word, TensorProduct.zero_tmul, map_zero, smul_zero, neg_zero]
  · intro hi
    have hj : hochschildDropLast a j = 1 := hi
    rw [normalization_word_unit k A n _ _ j hj, smul_zero, neg_zero]

/-- Every scalar-unit tensor relation is killed by the actual normalized contraction. -/
theorem contraction_unitSubmodule_normalization (D : Derivation k A A) (n : ℕ)
    (m : A) (a : Fin (n + 1) → A) (i : Fin (n + 1))
    (hi : a i ∈ ModuleCat.Algebra.Hochschild.unitSubmodule k A) :
    (normalization k A n).hom
      ((contraction k A D n).hom (word k A (n + 1) m a)) = 0 := by
  change a i ∈ Submodule.span k ({1} : Set A) at hi
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hi
  let b : Fin (n + 1) → A := Function.update a i 1
  have hb : b i = 1 := by simp [b]
  have ha : a = Function.update b i (r • (1 : A)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp only [Function.update_same]; exact hr.symm
    · simp [b, hj]
  have hupdate : Function.update b i 1 = b := by
    funext j
    by_cases hj : j = i
    · subst j; simp [hb]
    · simp [hj]
  rw [ha]
  have ht : word k A (n + 1) m (Function.update b i (r • (1 : A))) =
      r • word k A (n + 1) m b := by
    rw [word, MultilinearMap.map_update_smul, hupdate, TensorProduct.tmul_smul]
  rw [ht, map_smul, map_smul, contraction_unit_normalization k A D n m b i hb, smul_zero]

/-- The normalized contraction is the existing coefficient-quotient descent of the actual raw map. -/
def normalizedContraction (D : Derivation k A A) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A A).X (n + 1) ⟶
      (Symmetric.normalizedChainComplex k A A).X n :=
  ModuleCat.ofHom (TensorPower.liftCoefficientQuotient
    (ModuleCat.Algebra.Hochschild.unitSubmodule k A) A (n + 1)
    ((normalization k A n).hom.comp (contraction k A D n).hom)
    ((TensorPower.coefficientQuotientRelations_le_ker_iff _ _ _ _).2
      (fun m a i hi => contraction_unitSubmodule_normalization k A D n m a i hi)))

/-- The normalized component has its actual source/target projection equation in every degree. -/
@[reassoc]
theorem normalization_contraction (D : Derivation k A A) (n : ℕ) :
    normalization k A (n + 1) ≫ normalizedContraction k A D n =
      contraction k A D n ≫ normalization k A n := by
  apply ModuleCat.hom_ext
  rw [normalizedContraction, normalization, Symmetric.nativeNormalizationProjection_f,
    Symmetric.algebraNormalizationLevelMap_restrictScalars]
  change (TensorPower.liftCoefficientQuotient
      (ModuleCat.Algebra.Hochschild.unitSubmodule k A) A (n + 1)
      ((normalization k A n).hom.comp (contraction k A D n).hom) _).comp
      (TensorPower.coefficientQuotientMap (ModuleCat.Algebra.Hochschild.unitSubmodule k A) A (n + 1)) =
        (normalization k A n).hom.comp (contraction k A D n).hom
  exact TensorPower.liftCoefficientQuotient_comp _ _ _ _ _

end ModuleCat.Algebra.Hochschild.Cartan
