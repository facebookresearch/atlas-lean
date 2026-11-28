/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

/-!
# Uniqueness of minimal Weierstrass equations

Let `R` be a discrete valuation ring with fraction field `K`. Two minimal Weierstrass equations of
the same curve over `K` with nonzero discriminant differ by a change of variables
`(u, r, s, t)` with `u ∈ Rˣ` and `r, s, t ∈ R`, and conversely such a change of variables preserves
minimality. Both equations being minimal, their discriminants have the same valuation, so `u` has
valuation one; Mathlib's `WeierstrassCurve.variableChange_integral_of_u_integral` then gives the
integrality of `r`, `s` and `t`.

## Main results

* `WeierstrassCurve.isMinimal_smul_iff`: for minimal `W` with `Δ ≠ 0`, `C • W` is minimal if and
  only if `C` is a change of variables over `R`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Chapter VII, Proposition 1.3 (cited as stated).
* B. Conrad, "Minimal models for elliptic curves", notes (version of 21 November 2015),
  Corollary 2.9, p. 5, and p. 6.
-/

@[expose] public section

open IsDedekindDomain IsDiscreteValuationRing

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

variable (R) in
-- Every height-one prime of a discrete valuation ring is its maximal ideal.
theorem heightOneSpectrum_eq_maximalIdeal (v : HeightOneSpectrum R) :
    v = maximalIdeal R := by
  apply HeightOneSpectrum.ext
  have hmax : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have hmax' : (maximalIdeal R).asIdeal.IsMaximal :=
    (maximalIdeal R).isPrime.isMaximal (maximalIdeal R).ne_bot
  exact (IsLocalRing.eq_maximalIdeal hmax).trans (IsLocalRing.eq_maximalIdeal hmax').symm

variable (R) in
-- An element of valuation at most one lies in the discrete valuation ring.
theorem mem_range_of_valuation_le_one {x : K}
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x ≤ 1) :
    x ∈ (algebraMap R K).range :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun v => by
    rw [heightOneSpectrum_eq_maximalIdeal R v]; exact hx

variable (R) in
-- An element of valuation one is a unit of the discrete valuation ring.
theorem exists_unit_of_valuation_eq_one {x : K}
    (hx : HeightOneSpectrum.valuation K (maximalIdeal R) x = 1) :
    ∃ u : Rˣ, algebraMap R K u = x := by
  have hx0 : x ≠ 0 := by
    intro h; rw [h, map_zero] at hx; exact zero_ne_one hx
  obtain ⟨a, ha⟩ := mem_range_of_valuation_le_one R hx.le
  obtain ⟨b, hb⟩ :=
    mem_range_of_valuation_le_one R (x := x⁻¹) (by rw [map_inv₀, hx, inv_one])
  have hab : a * b = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, ha, hb, mul_inv_cancel₀ hx0, map_one]
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩

-- Two minimal equations of the same curve have discriminants of the same valuation.
theorem valuation_Δ_aux_eq_of_isMinimal {W : WeierstrassCurve K} [IsMinimal R W]
    (C : VariableChange K) [IsMinimal R (C • W)] :
    valuation_Δ_aux R (C • W) = valuation_Δ_aux R W := by
  have hW := (isMinimal_iff R W).mp ‹_›
  have hCW := (isMinimal_iff R (C • W)).mp ‹_›
  have hP : IsIntegral R (C • W) := inferInstance
  have hP' : IsIntegral R (C⁻¹ • (C • W)) := by
    rw [smul_smul, inv_mul_cancel, one_smul]; infer_instance
  have h1 := hW.2 hP
  have h2 := hCW.2 hP'
  simp only [one_smul] at h1 h2
  rw [smul_smul, inv_mul_cancel, one_smul] at h2
  rcases le_total (valuation_Δ_aux R W) (valuation_Δ_aux R (C • W)) with h | h
  · exact le_antisymm (h1 h) h
  · exact le_antisymm h (h2 h)

-- The scaling factor between two minimal equations has valuation one.
theorem valuation_u_eq_one_of_isMinimal {W : WeierstrassCurve K} [IsMinimal R W] (hΔ : W.Δ ≠ 0)
    (C : VariableChange K) [IsMinimal R (C • W)] :
    HeightOneSpectrum.valuation K (maximalIdeal R) (C.u : K) = 1 := by
  have h := congrArg Subtype.val (valuation_Δ_aux_eq_of_isMinimal (R := R) (W := W) C)
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ,
    map_mul, map_pow] at h
  have hv0 : HeightOneSpectrum.valuation K (maximalIdeal R) W.Δ ≠ 0 := by
    rwa [ne_eq, map_eq_zero]
  have h12 : HeightOneSpectrum.valuation K (maximalIdeal R) (↑C.u⁻¹ : K) ^ 12 = 1 := by
    have := mul_right_cancel₀ hv0 (h.trans (one_mul _).symm)
    exact this
  have h1 : HeightOneSpectrum.valuation K (maximalIdeal R) (↑C.u⁻¹ : K) = 1 := by
    rcases lt_trichotomy (HeightOneSpectrum.valuation K (maximalIdeal R) (↑C.u⁻¹ : K)) 1 with
      hlt | heq | hgt
    · exact absurd h12 (pow_lt_one₀ zero_le hlt (by norm_num)).ne
    · exact heq
    · exact absurd h12 (one_lt_pow₀ hgt (by norm_num)).ne'
  rwa [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at h1

-- A variable change between two minimal equations is integral.
theorem exists_baseChange_eq_of_isMinimal {W : WeierstrassCurve K} [IsMinimal R W]
    (hΔ : W.Δ ≠ 0) (C : VariableChange K) [IsMinimal R (C • W)] :
    ∃ CR : VariableChange R, CR.baseChange K = C := by
  obtain ⟨u, hu⟩ := exists_unit_of_valuation_eq_one R (valuation_u_eq_one_of_isMinimal hΔ C)
  exact variableChange_integral_of_u_integral (W := W) (W' := C • W) rfl hu

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
-- An integral variable change of an integral equation is integral.
theorem isIntegral_baseChange_smul {W : WeierstrassCurve K} [hW : IsIntegral R W]
    (CR : VariableChange R) : IsIntegral R (CR.baseChange K • W) := by
  obtain ⟨W₀, rfl⟩ := hW.integral
  exact ⟨⟨CR • W₀, map_variableChange _ _ _⟩⟩

-- An integral variable change does not change the valuation of the discriminant.
theorem valuation_Δ_aux_baseChange_smul {W : WeierstrassCurve K} [IsIntegral R W]
    (CR : VariableChange R) : valuation_Δ_aux R (CR.baseChange K • W) = valuation_Δ_aux R W := by
  have := isIntegral_baseChange_smul (R := R) (W := W) CR
  apply Subtype.ext
  rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ,
    map_mul, map_pow]
  have hu : HeightOneSpectrum.valuation K (maximalIdeal R) (↑(CR.baseChange K).u⁻¹ : K) = 1 := by
    change HeightOneSpectrum.valuation K (maximalIdeal R) (algebraMap R K ↑CR.u⁻¹) = 1
    rw [HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hmem
    exact (maximalIdeal R).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (Units.isUnit _))
  rw [hu, one_pow, one_mul]

-- An integral variable change of a minimal equation is minimal.
theorem isMinimal_baseChange_smul {W : WeierstrassCurve K} [IsMinimal R W]
    (CR : VariableChange R) : IsMinimal R (CR.baseChange K • W) := by
  have hW := (isMinimal_iff R W).mp ‹_›
  have hval := valuation_Δ_aux_baseChange_smul (R := R) (W := W) CR
  refine ⟨⟨by simp only [one_smul]; exact isIntegral_baseChange_smul CR, fun j hj hle => ?_⟩⟩
  dsimp only at hj hle ⊢
  rw [one_smul, hval] at hle
  rw [smul_smul] at hj hle ⊢
  have h := hW.2 hj (by simp only [one_smul]; exact hle)
  simp only [one_smul] at h
  rw [one_smul, hval]
  exact h

/-- **Minimal Weierstrass equations are unique up to integral changes of variables.** Let `R` be a
discrete valuation ring with fraction field `K`, `W` a minimal Weierstrass equation over `K` with
nonzero discriminant, and `C = (u, r, s, t)` a change of variables over `K`. Then `C • W` is again
minimal if and only if `C` comes from a change of variables over `R`, that is, `u ∈ Rˣ` and
`r, s, t ∈ R`.

Sources: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
Chapter VII, Proposition 1.3 (cited as stated); B. Conrad, "Minimal models for elliptic curves",
notes (version of 21 November 2015), Corollary 2.9, p. 5, and p. 6. -/
theorem isMinimal_smul_iff {W : WeierstrassCurve K} [IsMinimal R W] (hΔ : W.Δ ≠ 0)
    (C : VariableChange K) :
    IsMinimal R (C • W) ↔ ∃ CR : VariableChange R, CR.baseChange K = C := by
  refine ⟨fun _ => exists_baseChange_eq_of_isMinimal hΔ C, ?_⟩
  rintro ⟨CR, rfl⟩
  exact isMinimal_baseChange_smul CR

end WeierstrassCurve
