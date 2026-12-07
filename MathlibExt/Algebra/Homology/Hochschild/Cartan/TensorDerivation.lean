/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.NonUnital.Cyclic
public meta import Mathlib.Tactic

/-!
# Infinitesimal linear operators on tensor words

A linear operator acts on a tensor word by summing its action in each
factor. The tensor maps, word identification and signed cyclic rotation
are the existing ones. Reindexing permutes the summands, so the resulting
operator commutes with rotation and its cyclic norm. Compatibility with
an algebra's Hochschild boundary will use the Leibniz rule separately.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.TensorDerivation

variable {k : Type u} [CommRing k] {A : Type v} [AddCommGroup A] [Module k A]

/-- Apply a linear operator in a single tensor factor. -/
def partial (f : A →ₗ[k] A) (n : ℕ) (i : Fin n) : Module.End k (TensorPower k n A) :=
  PiTensorProduct.map (Function.update (fun _ : Fin n => LinearMap.id) i f)

/-- Sum a linear operator's action over every tensor factor. -/
def sum (f : A →ₗ[k] A) (n : ℕ) : Module.End k (TensorPower k n A) :=
  ∑ i : Fin n, partial f n i

/-- The single-factor operator retains its specified tensor coordinate. -/
@[simp]
theorem partial_tprod (f : A →ₗ[k] A) (n : ℕ) (i : Fin n) (a : Fin n → A) :
    partial f n i (PiTensorProduct.tprod k a) =
      PiTensorProduct.tprod k (Function.update a i (f (a i))) := by
  rw [partial, PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h]

/-- The tensor operator is the literal sum of the single-factor values. -/
@[simp]
theorem sum_tprod (f : A →ₗ[k] A) (n : ℕ) (a : Fin n → A) :
    sum f n (PiTensorProduct.tprod k a) =
      ∑ i : Fin n, PiTensorProduct.tprod k (Function.update a i (f (a i))) := by
  simp [sum]

/-- The empty tensor word has no infinitesimal factor action. -/
@[simp]
theorem sum_zero (f : A →ₗ[k] A) : sum f 0 = 0 := by simp [sum]

/-- Each factor action is additive in the supplied linear operator. -/
theorem partial_add (f g : A →ₗ[k] A) (n : ℕ) (i : Fin n) :
    partial (f + g) n i = partial f n i + partial g n i :=
  PiTensorProduct.map_update_add _ i f g

/-- The full tensor action is additive in the supplied operator. -/
theorem sum_add (f g : A →ₗ[k] A) (n : ℕ) :
    sum (f + g) n = sum f n + sum g n := by
  simp only [sum, partial_add, Finset.sum_add_distrib]

/-- Each factor action is linear in the supplied operator. -/
theorem partial_smul (r : k) (f : A →ₗ[k] A) (n : ℕ) (i : Fin n) :
    partial (r • f) n i = r • partial f n i :=
  PiTensorProduct.map_update_smul _ i r f

/-- The full tensor action is linear in the supplied operator. -/
theorem sum_smul (r : k) (f : A →ₗ[k] A) (n : ℕ) :
    sum (r • f) n = r • sum f n := by
  simp only [sum, partial_smul, Finset.smul_sum]

/-- Reindexing transports the specified factor action to its reindexed factor. -/
theorem partial_reindex (f : A →ₗ[k] A) (n : ℕ) (e : Fin n ≃ Fin n)
    (i : Fin n) (x : TensorPower k n A) :
    partial f n (e i) (PiTensorProduct.reindex k (fun _ : Fin n => A) e x) =
      PiTensorProduct.reindex k (fun _ : Fin n => A) e (partial f n i x) := by
  have h : (fun j => Function.update (fun _ : Fin n => LinearMap.id) i f (e.symm j)) =
      Function.update (fun _ : Fin n => LinearMap.id) (e i) f := by
    funext j
    by_cases hj : j = e i
    · subst j; simp
    · have hi : e.symm j ≠ i := by
        intro hi
        apply hj
        exact (e.apply_symm_apply j).symm.trans (congrArg e hi)
      simp [hj, hi]
  simpa only [partial, h] using PiTensorProduct.map_reindex
    (Function.update (fun _ : Fin n => LinearMap.id) i f) e x

/-- The full tensor action commutes with every permutation of its factors. -/
theorem sum_reindex (f : A →ₗ[k] A) (n : ℕ) (e : Fin n ≃ Fin n)
    (x : TensorPower k n A) :
    sum f n (PiTensorProduct.reindex k (fun _ : Fin n => A) e x) =
      PiTensorProduct.reindex k (fun _ : Fin n => A) e (sum f n x) := by
  change (∑ i : Fin n, partial f n i _) = _
  rw [← Equiv.sum_comp e]
  simp only [partial_reindex]
  exact (map_sum _ _ _).symm

/-- A compatible linear map intertwines the infinitesimal action on every tensor factor. -/
theorem sum_naturality {B : Type w} [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (dA : A →ₗ[k] A) (dB : B →ₗ[k] B)
    (h : f.comp dA = dB.comp f) (n : ℕ) :
    (PiTensorProduct.map (fun _ : Fin n => f)).comp (sum dA n) =
      (sum dB n).comp (PiTensorProduct.map (fun _ : Fin n => f)) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, sum_tprod, map_sum,
    PiTensorProduct.map_tprod]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext j
  by_cases hij : j = i
  · subst j
    simpa using DFunLike.congr_fun h (a i)
  · simp [hij]

/-- Apply an operator in the coefficient head of a regular Hochschild word. -/
def head (f : A →ₗ[k] A) (n : ℕ) : Module.End k (A ⊗[k] TensorPower k n A) :=
  TensorProduct.map f LinearMap.id

/-- The regular-word infinitesimal operator acts in its coefficient and in every tail factor. -/
def level (f : A →ₗ[k] A) (n : ℕ) : Module.End k (A ⊗[k] TensorPower k n A) :=
  head f n + TensorProduct.map LinearMap.id (sum f n)

/-- The regular word formula retains the coefficient contribution and each tail contribution. -/
@[simp]
theorem level_tprod (f : A →ₗ[k] A) (n : ℕ) (m : A) (a : Fin n → A) :
    level f n (m ⊗ₜ[k] PiTensorProduct.tprod k a) =
      f m ⊗ₜ[k] PiTensorProduct.tprod k a +
        ∑ i : Fin n, m ⊗ₜ[k] PiTensorProduct.tprod k (Function.update a i (f (a i))) := by
  simp [level, head, TensorProduct.tmul_sum]

/-- The existing word identification turns the regular-word operator into the full tensor-factor sum. -/
theorem level_coordinates (f : A →ₗ[k] A) (n : ℕ)
    (x : A ⊗[k] TensorPower k n A) :
    TensorPower.consEquiv k A n (level f n x) =
      sum f (n + 1) (TensorPower.consEquiv k A n x) := by
  have h : (TensorPower.consEquiv k A n).toLinearMap.comp (level f n) =
      (sum f (n + 1)).comp (TensorPower.consEquiv k A n).toLinearMap := by
    apply ModuleCat.Algebra.Hochschild.tensorPower_ext
    intro m a
    simp only [LinearMap.comp_apply, level_tprod, map_add, map_sum,
      TensorPower.consEquiv_tmul, sum_tprod, Fin.sum_univ_succ]
    congr 1
    · congr 1; funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp
    · apply Finset.sum_congr rfl
      intro i hi
      congr 1
      funext j
      refine Fin.cases ?_ (fun l => ?_) j <;> simp
  exact DFunLike.congr_fun h x

/-- The regular-word operator commutes with the canonical signed cyclic rotation. -/
theorem level_cyclic (f : A →ₗ[k] A) (n : ℕ) :
    (level f n).comp (TensorPower.consCyclicOperator k A n) =
      (TensorPower.consCyclicOperator k A n).comp (level f n) := by
  apply LinearMap.ext
  intro x
  apply (TensorPower.consEquiv k A n).injective
  rw [level_coordinates, TensorPower.consCyclicOperator_coordinates,
    TensorPower.consCyclicOperator_coordinates, level_coordinates]
  change sum f (n + 1) (TensorPower.cyclicEquiv k A n _) =
    TensorPower.cyclicEquiv k A n _
  rw [TensorPower.cyclicEquiv_apply, TensorPower.cyclicEquiv_apply, map_smul]
  congr 1
  exact sum_reindex f (n + 1) (finRotate (n + 1)) _

/-- The regular-word operator commutes with every power of signed rotation. -/
theorem level_cyclic_pow (f : A →ₗ[k] A) (n j : ℕ) :
    (level f n).comp (TensorPower.consCyclicOperator k A n ^ j) =
      (TensorPower.consCyclicOperator k A n ^ j).comp (level f n) := by
  exact (show Commute (level f n) (TensorPower.consCyclicOperator k A n) from
    level_cyclic f n).pow_right j

/-- The regular-word operator commutes with the existing cyclic norm. -/
theorem level_norm (f : A →ₗ[k] A) (n : ℕ) :
    (level f n).comp (TensorPower.consNorm k A n) =
      (TensorPower.consNorm k A n).comp (level f n) := by
  rw [TensorPower.consNorm_eq_sum]
  simp only [LinearMap.comp_sum, LinearMap.sum_comp, level_cyclic_pow]

/-- Compatible coefficient and factor operators give naturality of the regular-word action. -/
theorem level_naturality {B : Type w} [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) (dA : A →ₗ[k] A) (dB : B →ₗ[k] B)
    (h : f.comp dA = dB.comp f) (n : ℕ) :
    (TensorPower.consLevelMap f n).comp (level dA n) =
      (level dB n).comp (TensorPower.consLevelMap f n) := by
  apply LinearMap.ext
  intro x
  apply (TensorPower.consEquiv k B n).injective
  rw [TensorPower.consLevelMap_coordinates, level_coordinates,
    level_coordinates, TensorPower.consLevelMap_coordinates]
  exact DFunLike.congr_fun (sum_naturality f dA dB h (n + 1)) _

end ModuleCat.Algebra.Hochschild.Cartan.TensorDerivation
