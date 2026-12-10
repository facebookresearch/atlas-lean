/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.Linear

/-!
# Actual coefficient maps of countable Roos data

A linear map intertwining two endomorphisms transports their original
countable differences, tail differences and power-range quotients. The
induced cokernel maps retain the first-coordinate boundary, drop and every
finite completion projection. No invertibility or surjectivity is assumed
for the coefficient map.
-/

@[expose] public noncomputable section

open scoped BigOperators

universe u v w

namespace LinearMap.CountableRoos

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type w} [AddCommGroup W] [Module k W]
  (ρ : V →ₗ[k] V) (σ : W →ₗ[k] W) (φ : V →ₗ[k] W)
  (hφ : φ.comp ρ = σ.comp φ)

def sequenceMap : Sequences V →ₗ[k] Sequences W :=
  LinearMap.pi (fun n => φ.comp (LinearMap.proj n))

@[simp]
theorem sequenceMap_apply (a : Sequences V) (n : ℕ) : sequenceMap φ a n = φ (a n) := rfl

theorem intertwines_apply (x : V) : φ (ρ x) = σ (φ x) :=
  congrArg (fun f => f x) hφ

theorem intertwines_pow (n : ℕ) (x : V) : φ ((ρ ^ n) x) = (σ ^ n) (φ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, intertwines_apply ρ σ φ hφ,
        ih, pow_succ', Module.End.mul_apply]

theorem difference_naturality :
    (sequenceMap φ).comp (difference ρ) = (difference σ).comp (sequenceMap φ) := by
  ext a n
  simp only [LinearMap.comp_apply, sequenceMap_apply, difference_apply, map_sub]
  rw [intertwines_apply ρ σ φ hφ]

theorem tailDifference_naturality :
    (sequenceMap φ).comp (tailDifference ρ) =
      (tailDifference σ).comp (sequenceMap φ) := by
  ext a n
  cases n <;> simp only [LinearMap.comp_apply, sequenceMap_apply,
    tailDifference_apply_zero, tailDifference_apply_succ, difference_apply, map_sub]
  · exact intertwines_apply ρ σ φ hφ _
  · rw [intertwines_apply ρ σ φ hφ]

def cokernelMap : Cokernel ρ →ₗ[k] Cokernel σ :=
  Submodule.mapQ (difference ρ).range (difference σ).range (sequenceMap φ) (by
    rintro _ ⟨a, rfl⟩
    refine ⟨sequenceMap φ a, ?_⟩
    exact (congrArg (fun f => f a) (difference_naturality ρ σ φ hφ)).symm)

@[simp]
theorem cokernelMap_mkQ (a : Sequences V) :
    cokernelMap ρ σ φ hφ ((difference ρ).range.mkQ a) =
      (difference σ).range.mkQ (sequenceMap φ a) := rfl

def tailCokernelMap : TailCokernel ρ →ₗ[k] TailCokernel σ :=
  Submodule.mapQ (tailDifference ρ).range (tailDifference σ).range (sequenceMap φ) (by
    rintro _ ⟨a, rfl⟩
    refine ⟨sequenceMap φ a, ?_⟩
    exact (congrArg (fun f => f a) (tailDifference_naturality ρ σ φ hφ)).symm)

@[simp]
theorem tailCokernelMap_mkQ (a : Sequences V) :
    tailCokernelMap ρ σ φ hφ ((tailDifference ρ).range.mkQ a) =
      (tailDifference σ).range.mkQ (sequenceMap φ a) := rfl

theorem boundary_naturality (x : V) :
    tailCokernelMap ρ σ φ hφ (boundary ρ x) = boundary σ (φ x) := by
  rw [boundary_apply, tailCokernelMap_mkQ, boundary_apply]
  congr 1
  funext n
  cases n <;> simp [sequenceMap_apply, Pi.single_apply]

theorem tailToCokernel_naturality :
    (cokernelMap ρ σ φ hφ).comp (tailToCokernel ρ) =
      (tailToCokernel σ).comp (tailCokernelMap ρ σ φ hφ) := by
  ext q
  obtain ⟨a, rfl⟩ := (tailDifference ρ).range.mkQ_surjective q
  rfl

def powerQuotientMap (n : ℕ) : (V ⧸ powerRange ρ n) →ₗ[k] (W ⧸ powerRange σ n) :=
  Submodule.mapQ (powerRange ρ n) (powerRange σ n) φ (by
    rintro _ ⟨x, rfl⟩
    refine ⟨φ x, ?_⟩
    exact (intertwines_pow ρ σ φ hφ n x).symm)

@[simp]
theorem powerQuotientMap_mkQ (n : ℕ) (x : V) :
    powerQuotientMap ρ σ φ hφ n ((powerRange ρ n).mkQ x) =
      (powerRange σ n).mkQ (φ x) := rfl

theorem approximation_naturality (n : ℕ) (a : Sequences V) :
    φ (approximation ρ n a) = approximation σ n (sequenceMap φ a) := by
  simp only [approximation, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sub, map_sum, sequenceMap_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact intertwines_pow ρ σ φ hφ (j + 1) (a (j + 1))

theorem finiteProjection_naturality (n : ℕ) :
    (powerQuotientMap ρ σ φ hφ (n + 1)).comp (finiteProjection ρ n) =
      (finiteProjection σ n).comp (tailCokernelMap ρ σ φ hφ) := by
  ext q
  obtain ⟨a, rfl⟩ := (tailDifference ρ).range.mkQ_surjective q
  rw [LinearMap.comp_apply, finiteProjection_mkQ, powerQuotientMap_mkQ,
    LinearMap.comp_apply, tailCokernelMap_mkQ, finiteProjection_mkQ,
    approximation_naturality ρ σ φ hφ]

end LinearMap.CountableRoos
