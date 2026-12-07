/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientContraction

/-!
# Normalizing contraction with symmetric coefficients

Contraction followed by normalization kills every scalar-unit tail
relation. A unit in the last position is killed by D(1)=0; a unit
in any preceding position survives as a unit tail in the target.
Linearity then kills the complete relation submodule, allowing
the existing coefficient tensor quotient to construct contraction.

The quotient projection is the native normalization chain map.
Its surjectivity transfers contraction/b anticommutation to the
actual normalized symmetric coefficient complex.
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
local notation "N" => Symmetric.normalizedChainComplex k A M

/-- The actual native coefficient normalization component. -/
abbrev normalization (n : ℕ) : K.X n ⟶ N.X n :=
  (Symmetric.normalizationProjection k A M).f n

/-- The native component is precisely the existing factorwise tensor quotient. -/
theorem normalization_hom (n : ℕ) :
    (normalization k A M n).hom = TensorPower.coefficientQuotientMap
      (ModuleCat.Algebra.Hochschild.unitSubmodule k A) M n := by
  rw [normalization, Symmetric.nativeNormalizationProjection_f,
    Symmetric.algebraNormalizationLevelMap_restrictScalars]
  rfl

/-- Normalization retains the coefficient and quotients every tail factor. -/
theorem normalization_tprod (n : ℕ) (m : M) (a : Fin n → A) :
    (normalization k A M n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      m ⊗ₜ[k] PiTensorProduct.tprod k
        (fun i => (ModuleCat.Algebra.Hochschild.unitSubmodule k A).mkQ (a i)) := by
  rw [normalization_hom, TensorPower.coefficientQuotientMap_tmul_tprod]

/-- A scalar-unit tail is zero under the actual normalization map. -/
theorem normalization_unitSubmodule (n : ℕ) (m : M) (a : Fin n → A) (i : Fin n)
    (hi : a i ∈ ModuleCat.Algebra.Hochschild.unitSubmodule k A) :
    (normalization k A M n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) = 0 := by
  rw [normalization_tprod, (PiTensorProduct.tprod k).map_coord_zero i
    ((Submodule.Quotient.mk_eq_zero _).2 hi), TensorProduct.tmul_zero]

/-- In particular, a literal unit tail is annihilated in every coefficient degree. -/
theorem normalization_unit (n : ℕ) (m : M) (a : Fin n → A) (i : Fin n) (hi : a i = 1) :
    (normalization k A M n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) = 0 := by
  apply normalization_unitSubmodule k A M n m a i
  rw [hi]
  exact Submodule.subset_span (by simp)

/-- The actual native normalization component is an epimorphism in every degree. -/
instance normalization_epi (n : ℕ) : Epi (normalization k A M n) := by
  rw [ModuleCat.epi_iff_surjective]
  rw [normalization_hom]
  exact TensorPower.coefficientQuotientMap_surjective _ _ _

/-- The native normalization chain map supplies the b/q comparison. -/
@[reassoc]
theorem normalization_boundary (n : ℕ) :
    normalization k A M (n + 1) ≫ N.d (n + 1) n =
      K.d (n + 1) n ≫ normalization k A M n :=
  (Symmetric.normalizationProjection k A M).comm (n + 1) n

/-- Contraction followed by normalization kills a literal unit in any source tail. -/
theorem contraction_unit_normalization (D : Derivation k A A) (n : ℕ)
    (m : M) (a : Fin (n + 1) → A) (i : Fin (n + 1)) (hi : a i = 1) :
    (normalization k A M n).hom
      ((contraction k A M D n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a)) = 0 := by
  rw [contraction_tprod, map_smul]
  revert hi
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro hi
    rw [hi, D.map_one_eq_zero, zero_smul, TensorProduct.zero_tmul, map_zero, smul_zero]
  · intro hi
    have hj : hochschildDropLast a j = 1 := hi
    rw [normalization_unit k A M n _ _ j hj, smul_zero]

/-- Linearity kills every scalar-unit relation, including a last scalar-unit factor. -/
theorem contraction_unitSubmodule_normalization (D : Derivation k A A) (n : ℕ)
    (m : M) (a : Fin (n + 1) → A) (i : Fin (n + 1))
    (hi : a i ∈ ModuleCat.Algebra.Hochschild.unitSubmodule k A) :
    (normalization k A M n).hom
      ((contraction k A M D n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a)) = 0 := by
  change a i ∈ Submodule.span k ({1} : Set A) at hi
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hi
  let b : Fin (n + 1) → A := Function.update a i 1
  have hb : b i = 1 := by simp [b]
  have ha : a = Function.update b i (r • (1 : A)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp only [Function.update_same]; exact hr.symm
    · simp [b, hj]
  have hu : Function.update b i 1 = b := by
    funext j
    by_cases hj : j = i
    · subst j; simp [hb]
    · simp [hj]
  have ht : m ⊗ₜ[k] PiTensorProduct.tprod k
      (Function.update b i (r • (1 : A))) =
      r • (m ⊗ₜ[k] PiTensorProduct.tprod k b) := by
    rw [MultilinearMap.map_update_smul, hu, TensorProduct.tmul_smul]
  rw [ha, ht, map_smul, map_smul,
    contraction_unit_normalization k A M D n m b i hb, smul_zero]

/-- The actual normalized coefficient contraction is supplied by the existing tensor quotient. -/
def normalizedContraction (D : Derivation k A A) (n : ℕ) : N.X (n + 1) ⟶ N.X n :=
  ModuleCat.ofHom (TensorPower.liftCoefficientQuotient
    (ModuleCat.Algebra.Hochschild.unitSubmodule k A) M (n + 1)
    ((normalization k A M n).hom.comp (contraction k A M D n).hom)
    ((TensorPower.coefficientQuotientRelations_le_ker_iff _ _ _ _).2
      (fun m a i hi => contraction_unitSubmodule_normalization k A M D n m a i hi)))

/-- The constructed normalized contraction has its earned quotient projection equation. -/
@[reassoc]
theorem normalization_contraction (D : Derivation k A A) (n : ℕ) :
    normalization k A M (n + 1) ≫ normalizedContraction k A M D n =
      contraction k A M D n ≫ normalization k A M n := by
  apply ModuleCat.hom_ext
  rw [normalizedContraction, normalization_hom]
  exact TensorPower.liftCoefficientQuotient_comp _ _ _ _ _

/-- The native projection uniquely determines the normalized coefficient contraction. -/
theorem normalizedContraction_unique (D : Derivation k A A) (n : ℕ)
    (f : N.X (n + 1) ⟶ N.X n)
    (hf : normalization k A M (n + 1) ≫ f = contraction k A M D n ≫ normalization k A M n) :
    f = normalizedContraction k A M D n := by
  apply (cancel_epi (normalization k A M (n + 1))).1
  rw [hf, normalization_contraction]

/-- The normalized coefficient contraction anticommutes with the existing normalized boundary. -/
theorem normalizedContraction_b (D : Derivation k A A) (n : ℕ) :
    N.d (n + 2) (n + 1) ≫ normalizedContraction k A M D n +
      normalizedContraction k A M D (n + 1) ≫ N.d (n + 1) n = 0 := by
  apply (cancel_epi (normalization k A M (n + 2))).1
  rw [comp_add, ← Category.assoc, normalization_boundary,
    Category.assoc, normalization_contraction, ← Category.assoc,
    normalization_contraction, Category.assoc, normalization_boundary]
  have h := congrArg (fun f => f ≫ normalization k A M n) (contraction_b k A M D n)
  simpa only [add_comp, Category.assoc, zero_comp, comp_zero] using h

/-- The normalized graded commutator evaluates to zero on every actual quotient chain. -/
theorem normalizedContraction_b_apply (D : Derivation k A A) (n : ℕ) (x : N.X (n + 2)) :
    (normalizedContraction k A M D n).hom (N.d (n + 2) (n + 1) x) +
      N.d (n + 1) n ((normalizedContraction k A M D (n + 1)).hom x) = 0 :=
  ConcreteCategory.congr_hom (normalizedContraction_b k A M D n) x

end ModuleCat.Algebra.Hochschild.Cartan.Coefficients
