/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.SuperAlgebra.TensorFiltration
import MathlibExt.LinearAlgebra.ExteriorAlgebra.SuperWeil
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum

/-! Clients of the total augmentation filtration for arbitrary native `ZMod 2` gradings: the
generic API over a commutative ring; homogeneity over the integers, where two is not invertible;
the eigenspace specialization and its failure without a grading in characteristic two; and the
Koszul tensor of the exterior algebras on one and on two generators over `ZMod 2`, with their
native even/odd gradings, where the filtration vanishes in degree `1 + 2 + 1 = 4` and a nonzero
product of three augmentation-zero elements shows that this degree is exact. -/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.TensorFiltration

section Generic

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
variable (𝒜 : ZMod 2 → Submodule R A) (ℬ : ZMod 2 → Submodule R B)
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
variable (ε : A →ₐ[R] R) (δ : B →ₐ[R] R)

local notation "T" => 𝒜 ᵍ⊗[R] ℬ
local notation "F" => GradedTensorProduct.tensorFiltration 𝒜 ℬ ε δ

example (hδ : ∀ y ∈ ℬ 1, δ y = 0) (n : ℕ) :
    (δ.augmentationIdealFiltration n).IsHomogeneous ℬ :=
  δ.augmentationIdealFiltration_isHomogeneous ℬ hδ n

example {n : ℕ} (h : RingHom.ker ε.toRingHom ^ (n + 1) = ⊥) (x : Fin (n + 1) → A)
    (hx : ∀ i, ε (x i) = 0) : (List.ofFn x).prod = 0 :=
  ε.list_ofFn_prod_eq_zero_of_pow_eq_bot h x hx

example {U U' : Submodule R A} {V V' : Submodule R B} (hU : U ≤ U') (hV : V ≤ V') :
    GradedTensorProduct.tensorSubmodule 𝒜 ℬ U V ≤ GradedTensorProduct.tensorSubmodule 𝒜 ℬ U' V' :=
  GradedTensorProduct.tensorSubmodule_mono 𝒜 ℬ hU hV

example (V : Submodule R B) : GradedTensorProduct.tensorSubmodule 𝒜 ℬ (⊥ : Submodule R A) V = ⊥ :=
  by simp

example (U : Submodule R A) : GradedTensorProduct.tensorSubmodule 𝒜 ℬ U (⊥ : Submodule R B) = ⊥ :=
  by simp

example (a : A) (b : B) (hb : δ b = 0) : (a ᵍ⊗ₜ[R] b : T) ∈ F 1 := by
  refine GradedTensorProduct.tensorSubmodule_le_tensorFiltration 𝒜 ℬ ε δ (i := 0) (j := 1) rfl
    (GradedTensorProduct.tmul_mem_tensorSubmodule 𝒜 ℬ _ _ ?_ ?_)
  · rw [AlgHom.augmentationIdealFiltration_zero]
    exact Submodule.mem_top
  · rw [δ.augmentationIdealFiltration_eq_kernel_pow one_ne_zero, pow_one]
    exact hb

example (hε : ∀ x ∈ 𝒜 1, ε x = 0) (hδ : ∀ y ∈ ℬ 1, δ y = 0) (m n : ℕ) :
    F m * F n ≤ F (m + n) :=
  GradedTensorProduct.tensorFiltration_mul_le 𝒜 ℬ ε δ hε hδ m n

example (hε : ∀ x ∈ 𝒜 1, ε x = 0) (hδ : ∀ y ∈ ℬ 1, δ y = 0) (n : ℕ) : F 1 ^ n ≤ F n :=
  GradedTensorProduct.tensorFiltration_one_pow_le 𝒜 ℬ ε δ hε hδ n

example {m n : ℕ} (hA : RingHom.ker ε.toRingHom ^ (m + 1) = ⊥)
    (hB : RingHom.ker δ.toRingHom ^ (n + 1) = ⊥) : F (m + n + 1) = ⊥ :=
  GradedTensorProduct.tensorFiltration_eq_bot 𝒜 ℬ ε δ hA hB

example (τ : T →ₗ[R] R) (hτ : ∀ a b, τ (a ᵍ⊗ₜ[R] b) = ε a * δ b) : F 1 = LinearMap.ker τ :=
  GradedTensorProduct.tensorFiltration_one 𝒜 ℬ ε δ τ hτ

example (hε : ∀ x ∈ 𝒜 1, ε x = 0) (hδ : ∀ y ∈ ℬ 1, δ y = 0) (τ : T →ₐ[R] R)
    (hτ : ∀ a b, τ (a ᵍ⊗ₜ[R] b) = ε a * δ b) {m n : ℕ}
    (hA : RingHom.ker ε.toRingHom ^ (m + 1) = ⊥) (hB : RingHom.ker δ.toRingHom ^ (n + 1) = ⊥) :
    RingHom.ker τ.toRingHom ^ (m + n + 1) = ⊥ :=
  GradedTensorProduct.ker_pow_eq_bot 𝒜 ℬ ε δ hε hδ τ hτ hA hB

end Generic

section Eigenspace

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (p : A →ₐ[R] A) [GradedAlgebra p.parityPiece] (δ : A →ₐ[R] R)

-- For an eigenspace grading, parity invariance gives odd-piece vanishing.
example (hδ : ∀ x, δ (p x) = δ x) {x : A} (hx : x ∈ p.parityPiece 1) : δ x = 0 :=
  δ.apply_eq_zero_of_mem_parityPiece_one p hδ hx

end Eigenspace

section Integers

/-! Over `ℤ` two is not invertible. The native even/odd grading of an exterior algebra over `ℤ`
has homogeneous augmentation filtrations. The integral exterior algebra is free, so its native
pieces are also the parity eigenspaces, which then carry the transported grading. -/

abbrev EZ := ExteriorAlgebra ℤ (Fin 2 → ℤ)

abbrev GZ : ZMod 2 → Submodule ℤ EZ := CliffordAlgebra.evenOdd (0 : QuadraticForm ℤ (Fin 2 → ℤ))

example : ¬ IsUnit (2 : ℤ) := by decide

-- An element killed by the augmentation splits into two killed native pieces.
example (x : EZ)
    (hx : x ∈ (ExteriorAlgebra.algebraMapInv : EZ →ₐ[ℤ] ℤ).augmentationIdealFiltration 1)
    (i : ZMod 2) :
    ExteriorAlgebra.algebraMapInv (DirectSum.decompose GZ x i : EZ) = 0 := by
  have h := AlgHom.augmentationIdealFiltration_isHomogeneous _ GZ
    (fun _ hy ↦ ExteriorAlgebra.algebraMapInv_eq_zero_of_mem_evenOdd_one hy) 1 i hx
  rwa [AlgHom.augmentationIdealFiltration_eq_kernel_pow _ one_ne_zero, pow_one,
    LinearMap.mem_ker] at h

instance : Module.Free ℤ EZ := Module.Free.of_basis (Pi.basisFun ℤ (Fin 2)).ExteriorAlgebra

lemma cancelTwo (x : EZ) (hx : (2 : ℤ) • x = 0) : x = 0 :=
  (smul_eq_zero_iff_right (by norm_num : (2 : ℤ) ≠ 0)).mp hx

lemma evenOdd_eq : GZ = (CliffordAlgebra.involute : EZ →ₐ[ℤ] EZ).parityPiece :=
  funext (CliffordAlgebra.evenOdd_eq_parityPiece _ cancelTwo)

@[instance_reducible]
def integerGrading : GradedAlgebra (CliffordAlgebra.involute : EZ →ₐ[ℤ] EZ).parityPiece :=
  evenOdd_eq ▸ CliffordAlgebra.gradedAlgebra (0 : QuadraticForm ℤ (Fin 2 → ℤ))

-- The eigenspace odd-vanishing lemma needs no inverse of two.
example (m : Fin 2 → ℤ) : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℤ m : EZ) = 0 :=
  letI := integerGrading
  AlgHom.apply_eq_zero_of_mem_parityPiece_one _ _
    (ExteriorAlgebra.algebraMapInv_involute ℤ (Fin 2 → ℤ))
    (by rw [AlgHom.mem_parityPiece_one]; exact CliffordAlgebra.involute_ι m)

end Integers

section CharacteristicTwoEigenspaces

/-! Without a grading of the parity eigenspaces, a parity-invariant augmentation need not kill the
elements negated by parity: in characteristic two the identity of `ZMod 2` negates `1`. -/

example : (1 : ZMod 2) ∈ (AlgHom.id (ZMod 2) (ZMod 2)).parityPiece 1 ∧
    (AlgHom.id (ZMod 2) (ZMod 2)) 1 ≠ 0 := by
  rw [AlgHom.mem_parityPiece_one]
  decide

-- Hence these eigenspaces carry no grading.
example : IsEmpty (GradedAlgebra (AlgHom.id (ZMod 2) (ZMod 2)).parityPiece) := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : (1 : ZMod 2) ∈ (AlgHom.id (ZMod 2) (ZMod 2)).parityPiece 1 := by
    rw [AlgHom.mem_parityPiece_one]
    decide
  exact one_ne_zero (@AlgHom.apply_eq_zero_of_mem_parityPiece_one _ _ _ _ _
    (AlgHom.id (ZMod 2) (ZMod 2)) (AlgHom.id (ZMod 2) (ZMod 2)) h (fun _ ↦ rfl) _ h1)

end CharacteristicTwoEigenspaces

section CharacteristicTwo

/-! The exterior algebras on one and on two generators over the field `ZMod 2`, with their
native even/odd gradings. -/

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev E (n : ℕ) := ExteriorAlgebra (ZMod 2) (Fin n → ZMod 2)

abbrev G (n : ℕ) : ZMod 2 → Submodule (ZMod 2) (E n) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm (ZMod 2) (Fin n → ZMod 2))

abbrev aug (n : ℕ) : E n →ₐ[ZMod 2] ZMod 2 := ExteriorAlgebra.algebraMapInv

lemma aug_odd (n : ℕ) : ∀ x ∈ G n 1, aug n x = 0 :=
  fun _ hx ↦ ExteriorAlgebra.algebraMapInv_eq_zero_of_mem_evenOdd_one hx

lemma aug_ker_pow (n : ℕ) : RingHom.ker (aug n).toRingHom ^ (n + 1) = ⊥ := by
  have h := ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot (Pi.basisFun (ZMod 2) (Fin n))
    (Pi.basisFun (ZMod 2) (Fin n)).span_eq
  rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h

/-- The tensor augmentation `a ⊗ b ↦ aug a * aug b` of the native gradings. -/
abbrev tau : G 1 ᵍ⊗[ZMod 2] G 2 →ₐ[ZMod 2] ZMod 2 :=
  GradedTensorProduct.tensorAugmentation (G 1) (G 2)
    (AlgHom.toTriviallyGradedHom _ (aug 1) (aug_odd 1))
    (AlgHom.toTriviallyGradedHom _ (aug 2) (aug_odd 2))

example : GradedTensorProduct.tensorFiltration (G 1) (G 2) (aug 1) (aug 2) (1 + 2 + 1) = ⊥ :=
  GradedTensorProduct.tensorFiltration_eq_bot (G 1) (G 2) (aug 1) (aug 2) (m := 1) (n := 2)
    (aug_ker_pow 1) (aug_ker_pow 2)

example : GradedTensorProduct.tensorFiltration (G 1) (G 2) (aug 1) (aug 2) 1 =
    LinearMap.ker tau.toLinearMap :=
  GradedTensorProduct.tensorFiltration_one _ _ _ _ _ fun _ _ ↦ rfl

-- The nilpotence bound of the Koszul tensor in characteristic two.
lemma tau_ker_pow : RingHom.ker tau.toRingHom ^ (1 + 2 + 1) = ⊥ :=
  GradedTensorProduct.ker_pow_eq_bot _ _ _ _ (aug_odd 1) (aug_odd 2) _ (fun _ _ ↦ rfl)
    (m := 1) (n := 2) (aug_ker_pow 1) (aug_ker_pow 2)

example (x : Fin 4 → G 1 ᵍ⊗[ZMod 2] G 2) (hx : ∀ i, tau (x i) = 0) :
    (List.ofFn x).prod = 0 :=
  AlgHom.list_ofFn_prod_eq_zero_of_pow_eq_bot _ tau_ker_pow x hx

lemma tmul_ne_zero {V V' : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup V']
    [Module (ZMod 2) V'] {x : V} {y : V'} (hx : x ≠ 0) (hy : y ≠ 0) : x ⊗ₜ[ZMod 2] y ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hx
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hy
  intro h
  have h' := congrArg ((TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap ∘ₗ
    TensorProduct.map f g) h
  simp [hf, hg] at h'

/-- The generators `e i` of the exterior algebra on `n` generators. -/
abbrev e (n : ℕ) (i : Fin n) : E n := ExteriorAlgebra.ι (ZMod 2) (Pi.single i 1)

lemma e_mem (n : ℕ) (i : Fin n) : e n i ∈ G n 1 := CliffordAlgebra.ι_mem_evenOdd_one _ _

lemma e_ne_zero (i : Fin 1) : e 1 i ≠ 0 := by
  intro h
  have h' := congrArg (ExteriorAlgebra.ιInv (R := ZMod 2)) h
  rw [ExteriorAlgebra.ι_leftInverse, map_zero] at h'
  have h'' := congrFun h' i
  simp at h''

lemma e_mul_ne_zero : e 2 0 * e 2 1 ≠ 0 := by
  have hb (i : Fin 2) : e 2 i = (Pi.basisFun (ZMod 2) (Fin 2)).ExteriorAlgebra {i} := by
    let s : Set.powersetCard (Fin 2) 1 := ⟨{i}, Finset.card_singleton i⟩
    rw [ExteriorAlgebra.basis_apply_powersetCard (Pi.basisFun (ZMod 2) (Fin 2)) s]
    change _ = ExteriorAlgebra.ιMulti (ZMod 2) 1 _
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    simp [s, e, Set.powersetCard.ofFinEmbEquiv]
  let s : Set.powersetCard (Fin 2) 1 := ⟨{0}, by simp⟩
  let t : Set.powersetCard (Fin 2) 1 := ⟨{1}, by simp⟩
  have hd : Disjoint s.val t.val := by decide
  have h := ExteriorAlgebra.basis_mul_of_disjoint (Pi.basisFun (ZMod 2) (Fin 2)) s t hd
  rw [hb 0, hb 1]
  intro hz
  have hzero : (Set.powersetCard.permOfDisjoint hd).sign •
      (Pi.basisFun (ZMod 2) (Fin 2)).ExteriorAlgebra (Set.powersetCard.disjUnion hd) = 0 :=
    h.symm.trans hz
  have hc := congrArg (fun x : E 2 ↦ (Set.powersetCard.permOfDisjoint hd).sign⁻¹ • x) hzero
  apply (Pi.basisFun (ZMod 2) (Fin 2)).ExteriorAlgebra.ne_zero (Set.powersetCard.disjUnion hd)
  simpa only [smul_smul, inv_mul_cancel, one_smul, smul_zero] using hc

/-- The three augmentation-zero elements `e₀ ⊗ 1`, `1 ⊗ e₀` and `1 ⊗ e₁`. -/
def sharp : Fin 3 → G 1 ᵍ⊗[ZMod 2] G 2 :=
  ![e 1 0 ᵍ⊗ₜ[ZMod 2] 1, 1 ᵍ⊗ₜ[ZMod 2] e 2 0, 1 ᵍ⊗ₜ[ZMod 2] e 2 1]

lemma sharp_aug (i : Fin 3) : tau (sharp i) = 0 := by
  fin_cases i <;> simp only [sharp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      GradedTensorProduct.tensorAugmentation_tmul, map_one, mul_one, one_mul] <;>
    exact ExteriorAlgebra.algebraMapInv_ι (ZMod 2) _ _

-- The degree `1 + 2 + 1` is exact: this ordered product of three kernel elements is nonzero.
example : (List.ofFn sharp).prod ≠ 0 := by
  have h1 : ((1 : E 1) ᵍ⊗ₜ[ZMod 2] e 2 0 : G 1 ᵍ⊗[ZMod 2] G 2) * (1 ᵍ⊗ₜ[ZMod 2] e 2 1) =
      1 ᵍ⊗ₜ[ZMod 2] (e 2 0 * e 2 1) := by
    have h := map_mul (GradedTensorProduct.includeRight (G 1) (G 2)) (e 2 0) (e 2 1)
    simpa only [GradedTensorProduct.includeRight_apply] using h.symm
  simp only [sharp, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [h1, GradedTensorProduct.tmul_one_mul_one_tmul]
  exact tmul_ne_zero (e_ne_zero 0) e_mul_ne_zero

end CharacteristicTwo

end MathlibExtTest.TensorFiltration
