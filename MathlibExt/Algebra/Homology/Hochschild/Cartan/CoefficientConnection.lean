/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.NormalizedLie
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.Commutators

/-!
# Derivation-compatible Hochschild coefficients

Differentiating a coefficient head requires a k-linear D-connection on
the specified A-module M. Its input law is the module Leibniz equation,
not a Cartan identity. The coefficient tensor action differentiates that
head and the original algebra tails. The existing degree-one contraction
reader then satisfies its coefficient Cartan commutator.

Only the Hochschild tensor and normalization models are used for a
general coefficient module. No Connes B is assigned to such a module.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- A coefficient connection is actual linear data with the module Leibniz law along D. -/
structure CoefficientConnection (D : Derivation k A A) where
  /-- The k-linear coefficient-head derivative. -/
  map : M →ₗ[k] M
  /-- Compatibility with the specified A-module action. -/
  leibniz : ∀ a m, map (a • m) = D a • m + a • map m

/-- The degreewise coefficient Lie operator uses the supplied connection and the original factor sum. -/
def coefficientLie (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    (Symmetric.chainComplex k A M).X n ⟶ (Symmetric.chainComplex k A M).X n :=
  ModuleCat.ofHom
    (TensorProduct.map c.map LinearMap.id +
      TensorProduct.map LinearMap.id (TensorDerivation.sum D.toLinearMap n))

/-- The coefficient Lie formula retains its actual coefficient-head and tail derivatives. -/
theorem coefficientLie_tprod (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (n : ℕ) (m : M) (a : Fin n → A) :
    (coefficientLie k A M D c n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      c.map m ⊗ₜ[k] PiTensorProduct.tprod k a +
        ∑ i : Fin n, m ⊗ₜ[k] PiTensorProduct.tprod k (Function.update a i (D (a i))) := by
  simp [coefficientLie, TensorDerivation.sum_tprod, TensorProduct.tmul_sum]

/-- The same connection and earned quotient derivative act on the existing normalized coefficient terms. -/
def coefficientNormalizedLie (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    (Symmetric.normalizedChainComplex k A M).X n ⟶ (Symmetric.normalizedChainComplex k A M).X n :=
  ModuleCat.ofHom
    (TensorProduct.map c.map LinearMap.id +
      TensorProduct.map LinearMap.id (TensorDerivation.sum (quotientDerivative k A D) n))

/-- The normalized coefficient action has the specified coefficient and quotient-tail values. -/
theorem coefficientNormalizedLie_tprod (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (n : ℕ) (m : M) (a : Fin n → ModuleCat.Algebra.Hochschild.quotientCarrier k A) :
    (coefficientNormalizedLie k A M D c n).hom (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      c.map m ⊗ₜ[k] PiTensorProduct.tprod k a +
        ∑ i : Fin n, m ⊗ₜ[k] PiTensorProduct.tprod k
          (Function.update a i (quotientDerivative k A D (a i))) := by
  simp [coefficientNormalizedLie, TensorDerivation.sum_tprod, TensorProduct.tmul_sum]

/-- Actual factorwise normalization intertwines the coefficient actions in every tensor degree. -/
theorem coefficientLie_normalization (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    (Symmetric.normalizationProjection k A M).f n ≫ coefficientNormalizedLie k A M D c n =
      coefficientLie k A M D c n ≫ (Symmetric.normalizationProjection k A M).f n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  rw [Symmetric.nativeNormalizationProjection_f, Symmetric.algebraNormalizationLevelMap_restrictScalars]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, coefficientLie_tprod,
    coefficientNormalizedLie_tprod, ModuleCat.Algebra.Hochschild.normalizationLevelMap,
    TensorProduct.map_tmul, PiTensorProduct.map_tprod, map_add, map_sum, quotientDerivative_mkQ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext j
  by_cases hj : j = i <;> simp [hj]

/-- The genuine module Leibniz law earns the degree-one coefficient Cartan commutator
with the existing derivation contraction reader. -/
theorem coefficientLie_contraction_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    c.map.comp (Symmetric.degreeOneDerivation k A M E) -
      (Symmetric.degreeOneDerivation k A M E).comp (coefficientLie k A M D c 1).hom =
        Symmetric.degreeOneDerivation k A M ⁅D, E⁆ := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  have ha : a = fun _ : Fin 1 => a 0 := by funext i; exact congrArg a (Subsingleton.elim i 0)
  rw [ha]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Symmetric.degreeOneDerivation_tprod,
    coefficientLie_tprod, Fin.sum_univ_one, map_add]
  rw [c.leibniz]
  simp only [Derivation.commutator_apply, sub_smul]
  abel

/-- The normalized degree-one contraction satisfies the same earned coefficient commutator. -/
theorem coefficientNormalizedLie_contraction_commutator (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    c.map.comp (Symmetric.normalizedDegreeOneDerivation k A M E) -
      (Symmetric.normalizedDegreeOneDerivation k A M E).comp
        (coefficientNormalizedLie k A M D c 1).hom =
          Symmetric.normalizedDegreeOneDerivation k A M ⁅D, E⁆ := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Symmetric.algebraNormalizationLevelMap_surjective k A M 1 y
  have hn := ConcreteCategory.congr_hom (coefficientLie_normalization k A M D c 1) x
  change (coefficientNormalizedLie k A M D c 1).hom
      (Symmetric.algebraNormalizationLevelMap k A M 1 x) =
    Symmetric.algebraNormalizationLevelMap k A M 1 ((coefficientLie k A M D c 1).hom x) at hn
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  rw [Symmetric.normalizedDegreeOneDerivation_normalization_apply, hn,
    Symmetric.normalizedDegreeOneDerivation_normalization_apply,
    Symmetric.normalizedDegreeOneDerivation_normalization_apply]
  exact DFunLike.congr_fun (coefficientLie_contraction_commutator k A M D E c) x

variable {M}

/-- The regular coefficient connection is the original algebra derivation, with its earned Leibniz law. -/
def regularConnection (D : Derivation k A A) : CoefficientConnection k A A D where
  map := D.toLinearMap
  leibniz a m := by simpa only [smul_eq_mul, mul_comm] using D.leibniz a m

/-- For regular coefficients the connection action is exactly the existing regular Lie operator. -/
theorem coefficientLie_regular (D : Derivation k A A) (n : ℕ) :
    (coefficientLie k A A D (regularConnection k A D) n).hom = (lieDerivative k A D n).hom := rfl

/-- For regular coefficients its normalized action is exactly the earned normalized Lie operator. -/
theorem coefficientNormalizedLie_regular (D : Derivation k A A) (n : ℕ) :
    (coefficientNormalizedLie k A A D (regularConnection k A D) n).hom =
      (normalizedLieDerivative k A D n).hom := rfl

variable {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- Actual A-linear coefficient maps intertwining connections give naturality of the coefficient action. -/
theorem coefficientLie_naturality (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (f : M →ₗ[A] N) (hf : ∀ m, f (cM.map m) = cN.map (f m)) (n : ℕ) :
    (TensorProduct.map (f.restrictScalars k) LinearMap.id).comp (coefficientLie k A M D cM n).hom =
      (coefficientLie k A N D cN n).hom.comp (TensorProduct.map (f.restrictScalars k) LinearMap.id) := by
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  simp [coefficientLie_tprod, TensorProduct.map_tmul, hf, TensorProduct.tmul_sum]

/-- The connection hypothesis is necessary: a coefficient module annihilated by a with D(a)=1
cannot have a D-connection unless it is zero. -/
theorem connection_forces_zero (D : Derivation k A A) (a : A) (hDa : D a = 1)
    (ha : ∀ m : M, a • m = 0) (c : CoefficientConnection k A M D) (m : M) : m = 0 := by
  have h := c.leibniz a m
  rw [ha, map_zero, hDa, one_smul, ha, add_zero] at h
  exact h.symm

/-- A nonzero annihilated coefficient module has no connection along such a derivation. -/
theorem no_connection_of_annihilator [Nontrivial M] (D : Derivation k A A) (a : A)
    (hDa : D a = 1) (ha : ∀ m : M, a • m = 0) :
    ¬ Nonempty (CoefficientConnection k A M D) := by
  rintro ⟨c⟩
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact hm (connection_forces_zero k A D a hDa ha c m)

end ModuleCat.Algebra.Hochschild.Cartan
