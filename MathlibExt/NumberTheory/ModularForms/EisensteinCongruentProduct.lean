/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon
public import MathlibExt.NumberTheory.ModularForms.EisensteinQCoeffIntegral
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq

/-!
# Eisenstein series congruent to `1` modulo `ℓ`

* `MetaMathlibExt.eisenstein_congruent_mul`: for a prime `ℓ`, an even `n > 2` with `ℓ - 1 ∣ n`, and
  a local subring `O` of `ℂ` with `ℓ` in its maximal ideal `𝔪`, `E_n ≡ 1 (mod 𝔪)` (its constant term
  is `1` and its coefficients of positive index lie in `𝔪`), and for a modular form `f` of type
  `(k, ε)` with coefficients in `O`, `f · E_n` has type `(k + n, ε)`, coefficients in `O`, and is
  congruent to `f` modulo `𝔪`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §6.9, p. 522.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane CongruenceSubgroup ModularFormClass
open scoped MatrixGroups

namespace MetaMathlibExt

variable {N : ℕ} {k : ℤ}

/-- Let `f` be a modular form of weight `k` on `Γ₁(N)` of type `(k, ε)`
(`ModularForm.HasNebentypus ε f`) and `E` a modular form of weight `n` on `SL₂(ℤ)`. Then the product
`f · E`, with `E` restricted to `Γ₁(N)`, has type `(k + n, ε)`. -/
theorem hasNebentypus_mul_restrict {ε : DirichletCharacter ℂ N}
    {f : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k}
    (hf : ModularForm.HasNebentypus ε f) {n : ℤ}
    (E : ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range n) :
    ModularForm.HasNebentypus ε (f.mul (E.restrict (Subgroup.map_le_range _ _))) := by
  intro γ hγ τ
  have hE := SlashInvariantForm.slash_action_eqn_SL'' (E.restrict (Subgroup.map_le_range _ _)) hγ τ
  simp only [ModularForm.coe_restrict] at hE
  set j : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ) with hjdef
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) (τ : ℂ) = j := by
    simp [UpperHalfPlane.denom, j]
  have hj : j ≠ 0 := by
    rw [← hden]
    exact UpperHalfPlane.denom_ne_zero _ τ
  rw [hden] at hE
  simp only [ModularForm.coe_mul, ModularForm.coe_restrict, Pi.mul_apply, hf γ hγ τ, hE,
    zpow_add₀ hj]
  ring


/-- Let `O` be a local subring of `ℂ` and `ℓ` a prime lying in the maximal ideal of `O`. Then every
natural number `s` not divisible by `ℓ` is a unit of `O`. -/
theorem isUnit_natCast_of_not_dvd (O : Subring ℂ) [IsLocalRing O] {ℓ : ℕ} (hℓp : ℓ.Prime)
    (hℓ : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) {s : ℕ} (hs : ¬ℓ ∣ s) : IsUnit (s : O) := by
  by_contra h
  have hsm : (s : O) ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 h
  have hcop : Nat.Coprime s ℓ := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hℓp).2 hs))
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, (s : ℤ) * a + (ℓ : ℤ) * b = 1 := by
    refine ⟨Nat.gcdA s ℓ, Nat.gcdB s ℓ, ?_⟩
    rw [← Nat.gcd_eq_gcd_ab, hcop]
    rfl
  have h1 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
    have : ((s : ℤ) * a + (ℓ : ℤ) * b : O) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → O) hab
    rw [← this]
    push_cast
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hsm) (Ideal.mul_mem_right _ _ hℓ)
  exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- Let `O` be a local subring of `ℂ`, `ℓ` a prime lying in the maximal ideal `𝔪` of `O`, and
`n ≥ 3` even with `ℓ - 1 ∣ n`. Then for every `m > 0` the coefficient of `q^m` in the Eisenstein
series `E_n` (`ModularForm.E`) is the image in `ℂ` of an element of `𝔪`. -/
theorem exists_mem_maximalIdeal_coeff_E (O : Subring ℂ) [IsLocalRing O] (ℓ : ℕ) [hℓp : Fact ℓ.Prime]
    (hℓ : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) {n : ℕ} (hn : 3 ≤ n) (hev : Even n)
    (hdvd : ℓ - 1 ∣ n) {m : ℕ} (hm : 0 < m) :
    ∃ y ∈ IsLocalRing.maximalIdeal O,
      (y : ℂ) = PowerSeries.coeff m (qExpansion 1 (ModularForm.E hn)) := by
  obtain ⟨x, s, hs, hxs, hx⟩ := ModularForm.eisenstein_qCoeff_p_integral_dvd ℓ hn hev hdvd m hm
  obtain ⟨u, hu⟩ := isUnit_natCast_of_not_dvd O hℓp.out hℓ hs
  obtain ⟨z, rfl⟩ := hx
  refine ⟨((u⁻¹ : Oˣ) : O) * ((ℓ : O) * (z : O)), Ideal.mul_mem_left _ _
    (Ideal.mul_mem_right _ _ hℓ), ?_⟩
  have hsC : (s : ℂ) ≠ 0 := by
    have : (s : ℕ) ≠ 0 := fun h => hs (h ▸ dvd_zero ℓ)
    exact_mod_cast this
  have hu' : ((u : O) : ℂ) = s := by rw [hu]; rfl
  have hinv : (((u⁻¹ : Oˣ) : O) : ℂ) = (s : ℂ)⁻¹ := by
    rw [← hu']
    exact (eq_inv_of_mul_eq_one_left (by
      rw [← Subring.coe_mul, Units.inv_mul, Subring.coe_one])).trans rfl
  rw [Subring.coe_mul, hinv, Subring.coe_mul]
  push_cast at hxs ⊢
  rw [hxs]
  field_simp

/-- **Eisenstein series congruent to `1` modulo `ℓ`** (Deligne–Serre, §6.9). Let `ℓ` be a prime and
`n > 2` an even integer divisible by `ℓ - 1`, and let `E_n = ∑ c_m q^m` be the Eisenstein series of
weight `n` on `SL₂(ℤ)` with constant term `1` (`ModularForm.E`). Let `O` be a local subring of `ℂ`
whose maximal ideal `𝔪` contains `ℓ`; for instance the valuation ring of a finite place `λ` above
`ℓ` of a number field `K ⊂ ℂ`. Then:
* `c_0 = 1` and `c_m ∈ 𝔪` for every `m ≥ 1`, that is, `E_n ≡ 1 (mod 𝔪)`;
* for every modular form `f = ∑ a_m q^m` of type `(k, ε)` on `Γ₀(N)` with every `a_m ∈ O`, the
  product `f · E_n` (with `E_n` restricted to `Γ₁(N)`) is a modular form of type `(k + n, ε)` whose
  coefficients lie in `O` and are congruent to those of `f` modulo `𝔪`, and `k + n ≡ k` modulo
  `ℓ - 1`.

The coefficients `c_m`, `m ≥ 1`, are `ℓ`-integral and divisible by `ℓ` by
`ModularForm.eisenstein_qCoeff_p_integral_dvd`; the `q`-expansion of the product is the product of
the `q`-expansions (`ModularForm.qExpansion_mul`).

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §6.9, p. 522. -/
theorem eisenstein_congruent_mul (ℓ : ℕ) [hℓp : Fact ℓ.Prime] {n : ℕ} (hn : 3 ≤ n) (hev : Even n)
    (hdvd : ℓ - 1 ∣ n) (O : Subring ℂ) [IsLocalRing O]
    (hℓ : (ℓ : O) ∈ IsLocalRing.maximalIdeal O) :
    (qCoeff (ModularForm.E hn) 0 = 1 ∧ ∀ m : ℕ, 0 < m →
      ∃ y ∈ IsLocalRing.maximalIdeal O, (y : ℂ) = qCoeff (ModularForm.E hn) m) ∧
    ∀ {N : ℕ} {k : ℤ} {ε : DirichletCharacter ℂ N}
      (f : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k),
      ModularForm.HasNebentypus ε f → (∀ m : ℕ, qCoeff f m ∈ O) →
      ModularForm.HasNebentypus ε
        (f.mul ((ModularForm.E hn).restrict (Subgroup.map_le_range _ _))) ∧
      (∀ m : ℕ, qCoeff (f.mul ((ModularForm.E hn).restrict (Subgroup.map_le_range _ _))) m ∈ O) ∧
      (∀ m : ℕ, ∃ y ∈ IsLocalRing.maximalIdeal O, (y : ℂ) =
        qCoeff (f.mul ((ModularForm.E hn).restrict (Subgroup.map_le_range _ _))) m - qCoeff f m) ∧
      k + n ≡ k [ZMOD ((ℓ : ℤ) - 1)] := by
  have hc0 : qCoeff (ModularForm.E hn) 0 = 1 := EisensteinSeries.E_qExpansion_coeff_zero hn hev
  have hcm := fun m (hm : 0 < m) => exists_mem_maximalIdeal_coeff_E O ℓ hℓ hn hev hdvd hm
  refine ⟨⟨hc0, hcm⟩, fun {N k ε} f hf hO => ?_⟩
  set E' := (ModularForm.E hn).restrict (Subgroup.map_le_range _ _) with hE'
  have h1 : (1 : ℝ) ∈ ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]
    exact AddSubgroup.mem_zmultiples 1
  have hq : ∀ m, qCoeff (f.mul E') m =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        qCoeff f p.1 * qCoeff (ModularForm.E hn) p.2 := by
    intro m
    simp only [qCoeff]
    rw [ModularForm.qExpansion_mul one_pos h1, PowerSeries.coeff_mul, hE',
      ModularForm.coe_restrict]
  choose y hym hy using hcm
  -- the coefficients of `f E_n - f`
  set Y : ℕ → O := fun m => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
    if h : 0 < p.2 then (⟨qCoeff f p.1, hO p.1⟩ : O) * y p.2 h else 0 with hY
  have hYm : ∀ m, Y m ∈ IsLocalRing.maximalIdeal O := by
    intro m
    refine Ideal.sum_mem _ fun p _ => ?_
    split_ifs with h
    · exact Ideal.mul_mem_left _ _ (hym p.2 h)
    · exact Ideal.zero_mem _
  have hYc : ∀ m, (Y m : ℂ) = qCoeff (f.mul E') m - qCoeff f m := by
    intro m
    have hsplit : qCoeff (f.mul E') m = qCoeff f m +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          if 0 < p.2 then qCoeff f p.1 * qCoeff (ModularForm.E hn) p.2 else 0 := by
      rw [hq]
      have h0 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          (if 0 < p.2 then (0 : ℂ) else qCoeff f p.1 * qCoeff (ModularForm.E hn) p.2) =
            qCoeff f m := by
        have hc0' : PowerSeries.constantCoeff (qExpansion 1 (ModularForm.E hn)) = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
          exact hc0
        rw [Finset.sum_eq_single (m, 0)]
        · simp [qCoeff, hc0']
        · intro p hp hne
          have hp2 : 0 < p.2 := by
            rcases Nat.eq_zero_or_pos p.2 with h | h
            · exfalso
              apply hne
              have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
              ext <;> simp_all
            · exact h
          simp [hp2]
        · intro h
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
      rw [← h0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [hsplit, add_sub_cancel_left, hY]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [Subring.coe_mul, hy p.2 h]
      rfl
    · rfl
  refine ⟨hasNebentypus_mul_restrict hf _, fun m => ?_, fun m => ⟨Y m, hYm m, hYc m⟩, ?_⟩
  · have : qCoeff (f.mul E') m = qCoeff f m + (Y m : ℂ) := by rw [hYc]; ring
    rw [this]
    exact O.add_mem (hO m) (Y m).2
  · obtain ⟨c, hc⟩ := hdvd
    refine Int.ModEq.symm ((Int.modEq_iff_dvd).2 ⟨c, ?_⟩)
    have hℓ1 : 1 ≤ ℓ := hℓp.out.one_lt.le
    have : (n : ℤ) = ((ℓ - 1 : ℕ) : ℤ) * c := by exact_mod_cast hc
    rw [this]
    push_cast [Nat.cast_sub hℓ1]
    ring

end MetaMathlibExt
