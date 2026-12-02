/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionReductionFrobenius
import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality

open WeierstrassCurve WeierstrassCurve.Affine MathlibExt.Algebra.Module.Torsion

#check @WeierstrassCurve.IsGoodModel.reducePoint_map_of_isFrobeniusAt
#check @WeierstrassCurve.IsGoodModel.reduceTateModule_map_of_isFrobeniusAt
#check @WeierstrassCurve.IsGoodModel.trace_mapLinearMap_of_isFrobeniusAt
#check @WeierstrassCurve.IsGoodModel.det_mapLinearMap_of_isFrobeniusAt
#check @WeierstrassCurve.IsGoodModel.exists_isFrobeniusAt_reduceTateModule_map

-- The arithmetic Frobenius of `L` raises both coordinates of an affine point to the `q`-th power.
example {k L : Type*} [Field k] [Fintype k] [Field L] [Algebra k L] [DecidableEq L]
    (Er : WeierstrassCurve k) {x y : L} (h : (Er⁄L).Nonsingular x y)
    (h' : (Er⁄L).Nonsingular (x ^ Fintype.card k) (y ^ Fintype.card k)) :
    Point.map (W' := Er) (FiniteField.frobeniusAlgHom k L) (.some x y h) = .some _ _ h' := by
  rw [Point.map_some, Point.some.injEq, FiniteField.frobeniusAlgHom_apply,
    FiniteField.frobeniusAlgHom_apply]
  exact ⟨rfl, rfl⟩

-- Over `ℚ`, some Frobenius element at `O` has, on the `ℓ`-adic Tate module, the trace of the
-- arithmetic Frobenius of the reduction.
example {p : ℕ} [Fact p.Prime] {O : ValuationSubring (AlgebraicClosure ℚ)}
    (hO : O.LiesOverPrime p) {W : WeierstrassCurve ℚ} {hW : W.IsGoodModel O} {L : Type*}
    [Field L] [IsAlgClosed L] [Algebra (ZMod p) L] {Er : WeierstrassCurve (ZMod p)}
    {ρ : O →+* L} (hρ : hW.model.toAffine.map ρ = Er⁄L)
    (hρm : IsLocalRing.maximalIdeal O ≤ RingHom.ker ρ) [DecidableEq (AlgebraicClosure ℚ)]
    [DecidableEq L] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : AlgebraicClosure ℚ) ∉ O.nonunits) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, O.IsFrobeniusAt σ p ∧
      LinearMap.trace ℤ_[ℓ] (TateModule ℓ (W⁄(AlgebraicClosure ℚ)).Point)
          (TateModule.mapLinearMap
            (Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ))) =
        LinearMap.trace ℤ_[ℓ] (TateModule ℓ (Er⁄L).Point)
          (TateModule.mapLinearMap
            (Point.map (W' := Er) (FiniteField.frobeniusAlgHom (ZMod p) L))) := by
  obtain ⟨σ, hσ, -⟩ := IsGoodModel.exists_isFrobeniusAt_reduceTateModule_map hO hρ hρm hℓ
  have hσ' : O.IsFrobeniusAt σ (Fintype.card (ZMod p)) := by rwa [ZMod.card]
  exact ⟨σ, hσ, IsGoodModel.trace_mapLinearMap_of_isFrobeniusAt hρ hℓ hρm hσ'⟩

-- A prime `ℓ ≠ p` is a unit of a valuation subring lying over the prime `p`: it satisfies the
-- hypothesis `hℓ` of the statements above.
example {L : Type*} [Field L] {O : ValuationSubring L} {p ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hne : ℓ ≠ p) (hO : O.LiesOverPrime p) : (ℓ : L) ∉ O.nonunits := by
  intro h
  have h1 : ((ℓ : O) : L) ∈ O.nonunits := by simpa using h
  have h2 : ((p : O) : L) ∈ O.nonunits := by
    have hO' : (p : L) ∈ O.nonunits := hO
    simpa using hO'
  rw [ValuationSubring.coe_mem_nonunits_iff] at h1 h2
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hℓ hp).mpr hne)
  have h3 : ((a * ℓ + b * p : ℤ) : O) ∈ IsLocalRing.maximalIdeal O := by
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  rw [hab, Int.cast_one] at h3
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h3)

-- In the setting of the Tate-module statements, `T_ℓ(W(K))` is free of rank `2` over `ℤ_ℓ`, so the
-- traces and determinants compared above are those of `2 × 2` matrices.
example {F K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K]
    {O : ValuationSubring K} {W : WeierstrassCurve F} (hW : W.IsGoodModel O) {ℓ : ℕ}
    [Fact ℓ.Prime] (hℓ : (ℓ : K) ∉ O.nonunits) :
    Module.Free ℤ_[ℓ] (TateModule ℓ (W⁄K).Point) ∧
      Module.finrank ℤ_[ℓ] (TateModule ℓ (W⁄K).Point) = 2 := by
  have hWe : W.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    intro h0
    have h := hW.isElliptic.isUnit
    rw [show (W⁄K).Δ = algebraMap F K W.Δ from WeierstrassCurve.map_Δ _ _, h0, map_zero] at h
    exact not_isUnit_zero h
  have hℓ0 : (ℓ : K) ≠ 0 := fun h0 ↦ hℓ (by
    rw [h0, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  obtain ⟨-, hfree, hrank, -⟩ :=
    TateModule.finite_free_finrank_eq_of_natCard_torsionBy_pow_eq ℓ (W⁄K).Point 2 fun n ↦
      WeierstrassCurve.card_torsion_of_isAlgClosed W (n := ℓ ^ n)
        (by rw [Nat.cast_pow]; exact pow_ne_zero n hℓ0)
  exact ⟨hfree, hrank⟩
