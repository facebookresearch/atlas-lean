/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.FieldTheory.Finite.PermutationPolynomial

import Mathlib.FieldTheory.Finite.Basic

/-!
# Roots-of-unity criterion for permutation polynomials

The criterion factors the permutation condition for `X ^ r * h.comp (X ^ ((q - 1) / d))`
into coprimality on the fibers of the power map and a permutation of the `d`-th roots of unity.

The proof is adapted from
`FormalizedPapers/NumberTheory/Zieve2007/PermutationPolynomials/RootsOfUnityCriterion.lean`,
the formalization of Lemma 2.1 in Michael E. Zieve,
*Some families of permutation polynomials over finite fields* (arXiv:0707.1111v1).
-/

public section

namespace Polynomial

open Function Set

private theorem bijective_eval_X_pow_mul_comp_iff {F : Type*} [Field F] [Fintype F]
    (h : F[X]) (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (hdvd : s ∣ (Fintype.card F - 1)) :
    Function.Bijective (fun x : F => x ^ r * h.eval (x ^ ((Fintype.card F - 1) / s))) ↔
      Nat.Coprime r ((Fintype.card F - 1) / s) ∧
        Set.BijOn (fun x : F => x ^ r * (h.eval x) ^ ((Fintype.card F - 1) / s))
          {x : F | x ^ s = 1} {x : F | x ^ s = 1} := by
  classical
  set q := Fintype.card F
  set d := (q - 1) / s
  set f : F → F := (fun x => x ^ r * h.eval (x ^ d)) with hf_def
  set g : F → F := (fun x => x ^ r * (h.eval x) ^ d) with hg_def
  set μ : Set F := {x | x ^ s = 1} with hμ_def
  have hqge : 2 ≤ q := Fintype.one_lt_card (α := F)
  have hq1 : 0 < q - 1 := by omega
  have hq1' : (q - 1 : ℕ) ≠ 0 := by omega
  have hds : d * s = q - 1 := Nat.div_mul_cancel hdvd
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · rw [hd0, Nat.zero_mul] at hds
      omega
    · exact hd0
  have hr_ne : r ≠ 0 := by omega
  have hs_ne : s ≠ 0 := by omega
  have hd_ne : d ≠ 0 := by omega
  have f_pow_d (x : F) : f x ^ d = g (x ^ d) := by
    simp only [hf_def, hg_def, mul_pow, ← pow_mul, mul_comm d r]
  have f_zero : f 0 = 0 := by simp [hf_def, zero_pow hr_ne]
  have zero_nmem_μ : (0 : F) ∉ μ := by simp [hμ_def, zero_pow hs_ne]
  have ne_zero_of_mem (x : F) (hx : x ∈ μ) : x ≠ 0 := fun h0 => zero_nmem_μ (h0 ▸ hx)
  have pow_d_mem_μ (x : F) (hx : x ≠ 0) : x ^ d ∈ μ := by
    simp only [hμ_def, mem_ofPred_eq, ← pow_mul, hds]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨ξ, hξ_gen⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hξ_ord : orderOf ξ = q - 1 := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hξ_gen
    rw [Nat.card_eq_fintype_card, Fintype.card_units] at h1
    exact h1
  have exists_dth_root (ζ : F) (hζ : ζ ∈ μ) : ∃ a : F, a ≠ 0 ∧ a ^ d = ζ := by
    have hζ_ne : ζ ≠ 0 := ne_zero_of_mem ζ hζ
    have hζ_s : ζ ^ s = 1 := hζ
    set uζ := Units.mk0 ζ hζ_ne
    have huζ_val : (uζ : F) = ζ := rfl
    have huζ_s : uζ ^ s = 1 := Units.ext (by simp [Units.val_pow_eq_pow_val, huζ_val, hζ_s])
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hξ_gen uζ)
    have h_d_dvd_i : (d : ℤ) ∣ i := by
      have h2 : ξ ^ (i * (s : ℤ)) = 1 := by
        rw [zpow_mul, hi, zpow_natCast]
        exact huζ_s
      have h3 : (↑(orderOf ξ) : ℤ) ∣ i * ↑s := orderOf_dvd_iff_zpow_eq_one.mpr h2
      rw [hξ_ord] at h3
      have h4 : (↑d * ↑s : ℤ) ∣ i * ↑s := by
        convert h3 using 1
        exact_mod_cast hds
      exact (mul_dvd_mul_iff_right (show (s : ℤ) ≠ 0 from Int.natCast_ne_zero.mpr hs_ne)).mp h4
    obtain ⟨j, hj⟩ := h_d_dvd_i
    refine ⟨(ξ ^ j : Fˣ).val, Units.ne_zero _, ?_⟩
    rw [← Units.val_pow_eq_pow_val]
    show ((ξ ^ j) ^ d : Fˣ).val = ζ
    rw [← zpow_natCast (ξ ^ j : Fˣ) d, ← zpow_mul,
        show (j : ℤ) * ↑d = i from by linarith [hj], show (ξ ^ i : Fˣ) = uζ from hi]
    rfl
  have f_ne_zero_aux (x : F) (hx : x ≠ 0)
      (hbij_g : Set.BijOn g μ μ) : f x ≠ 0 := by
    have hxd_mem := pow_d_mem_μ x hx
    have heval_ne : h.eval (x ^ d) ≠ 0 := by
      intro heval
      have hg_mem : g (x ^ d) ∈ μ := hbij_g.mapsTo hxd_mem
      simp only [hg_def, heval, zero_pow hd_ne, mul_zero] at hg_mem
      exact zero_nmem_μ hg_mem
    simp only [hf_def]
    exact mul_ne_zero (pow_ne_zero r hx) heval_ne
  constructor
  · intro hbij
    have hinj : Injective f := hbij.1
    have hsurj : Surjective f := hbij.2
    have f_ne_zero_of (x : F) (hx : x ≠ 0) : f x ≠ 0 := by
      intro hfx
      exact hx (hinj (hfx.trans f_zero.symm))
    have heval_ne_zero_on_μ (ζ : F) (hζ : ζ ∈ μ) : h.eval ζ ≠ 0 := by
      intro heval
      obtain ⟨a, ha_ne, ha_eq⟩ := exists_dth_root ζ hζ
      have hfa : f a = 0 := by simp [hf_def, ha_eq, heval, mul_zero]
      exact ha_ne (hinj (hfa.trans f_zero.symm))
    have hmapsTo : Set.MapsTo g μ μ := by
      intro ζ hζ
      simp only [hμ_def, mem_ofPred_eq] at hζ ⊢
      simp only [hg_def, mul_pow, ← pow_mul]
      have hζ_ne : ζ ≠ 0 := ne_zero_of_mem ζ (by simp [hμ_def, hζ])
      rw [show r * s = s * r from mul_comm r s, pow_mul, hζ, one_pow, one_mul,
          show d * s = q - 1 from hds,
          FiniteField.pow_card_sub_one_eq_one _ (heval_ne_zero_on_μ ζ (by simp [hμ_def, hζ]))]
    have hsurjOn : Set.SurjOn g μ μ := by
      intro c hc
      obtain ⟨z, hz_ne, hz_eq⟩ := exists_dth_root c hc
      obtain ⟨x, hfx⟩ := hsurj z
      have hx_ne : x ≠ 0 := by
        intro hx0
        rw [hx0, f_zero] at hfx
        exact hz_ne hfx.symm
      have hxd_mem : x ^ d ∈ μ := pow_d_mem_μ x hx_ne
      refine ⟨x ^ d, hxd_mem, ?_⟩
      have : g (x ^ d) = f x ^ d := (f_pow_d x).symm
      rw [this, hfx, hz_eq]
    have hμ_finite : μ.Finite := Set.toFinite μ
    have hbijon := (hμ_finite.surjOn_iff_bijOn_of_mapsTo hmapsTo).mp hsurjOn
    refine ⟨?_, hbijon⟩
    · by_contra hncop
      have hgcd_ne : Nat.gcd r d ≠ 1 := hncop
      set k := Nat.gcd r d
      have hk_dvd_r : k ∣ r := Nat.gcd_dvd_left r d
      have hk_pos : 0 < k := by
        rcases k.eq_zero_or_pos with hk0 | hk0
        · rw [hk0] at hk_dvd_r
          omega
        · exact hk0
      have hk_gt : 1 < k := by omega
      have hk_dvd_d : k ∣ d := Nat.gcd_dvd_right r d
      have hk_dvd_q1 : k ∣ q - 1 := dvd_trans hk_dvd_d ⟨s, hds.symm⟩
      set ω : Fˣ := ξ ^ ((q - 1) / k)
      have hω_ord : orderOf ω = k := by
        rw [orderOf_pow, hξ_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hk_dvd_q1),
            Nat.div_div_self hk_dvd_q1 hq1']
      have hω_ne_one : ω ≠ 1 := by
        intro heq
        have h1 : orderOf ω = 1 := by rw [heq, orderOf_one]
        omega
      have hω_pow_r : (ω : F) ^ r = 1 := by
        have hw : ω ^ r = 1 := by rwa [← orderOf_dvd_iff_pow_eq_one, hω_ord]
        calc (ω : F) ^ r = ↑(ω ^ r) := (Units.val_pow_eq_pow_val ω r).symm
          _ = 1 := by rw [hw, Units.val_one]
      have hω_pow_d : (ω : F) ^ d = 1 := by
        have hw : ω ^ d = 1 := by rwa [← orderOf_dvd_iff_pow_eq_one, hω_ord]
        calc (ω : F) ^ d = ↑(ω ^ d) := (Units.val_pow_eq_pow_val ω d).symm
          _ = 1 := by rw [hw, Units.val_one]
      have hω_val_ne_one : (ω : F) ≠ 1 := fun hab => hω_ne_one (Units.ext hab)
      have key : f ((ω : F) * 1) = f 1 := by
        simp only [hf_def, mul_one, one_pow, hω_pow_r, one_mul, hω_pow_d]
      exact hω_val_ne_one (mul_one (↑ω) ▸ hinj key)
  · intro ⟨hcop, hbij_g⟩
    rw [show Bijective f ↔ Injective f from Finite.injective_iff_bijective.symm]
    intro x y hfxy
    by_cases hx : x = 0
    · subst hx
      rw [f_zero] at hfxy
      by_contra hy_ne
      exact f_ne_zero_aux y (fun h0 => hy_ne (h0 ▸ rfl)) hbij_g hfxy.symm
    · by_cases hy : y = 0
      · exfalso
        rw [hy, f_zero] at hfxy
        exact f_ne_zero_aux x hx hbij_g hfxy
      · have hxd_mem : x ^ d ∈ μ := pow_d_mem_μ x hx
        have hyd_mem : y ^ d ∈ μ := pow_d_mem_μ y hy
        have hgxd_eq : g (x ^ d) = g (y ^ d) := by
          rw [← f_pow_d, ← f_pow_d, hfxy]
        have hxd_eq_yd : x ^ d = y ^ d :=
          hbij_g.injOn hxd_mem hyd_mem hgxd_eq
        have heval_ne : h.eval (x ^ d) ≠ 0 := by
          intro heval
          have hg_mem : g (x ^ d) ∈ μ := hbij_g.mapsTo hxd_mem
          simp only [hg_def, heval, zero_pow hd_ne, mul_zero] at hg_mem
          exact zero_nmem_μ hg_mem
        have hxr_eq_yr : x ^ r = y ^ r := by
          have hfxy' : x ^ r * h.eval (x ^ d) = y ^ r * h.eval (x ^ d) := by
            have heq : h.eval (x ^ d) = h.eval (y ^ d) := congrArg h.eval hxd_eq_yd
            have h1 : x ^ r * h.eval (x ^ d) = y ^ r * h.eval (y ^ d) := hfxy
            rw [← heq] at h1
            exact h1
          exact mul_right_cancel₀ heval_ne hfxy'
        have hpow_r : (x * y⁻¹) ^ r = 1 := by
          rw [mul_pow, inv_pow, hxr_eq_yr, mul_inv_cancel₀ (pow_ne_zero r hy)]
        have hpow_d : (x * y⁻¹) ^ d = 1 := by
          rw [mul_pow, inv_pow, hxd_eq_yd, mul_inv_cancel₀ (pow_ne_zero d hy)]
        have hord_dvd_r : orderOf (x * y⁻¹) ∣ r := orderOf_dvd_of_pow_eq_one hpow_r
        have hord_dvd_d : orderOf (x * y⁻¹) ∣ d := orderOf_dvd_of_pow_eq_one hpow_d
        have hord_eq_one : orderOf (x * y⁻¹) = 1 :=
          Nat.eq_one_of_dvd_coprimes hcop hord_dvd_r hord_dvd_d
        have hxy_eq_one : x * y⁻¹ = 1 := orderOf_eq_one_iff.mp hord_eq_one
        exact (mul_inv_eq_one₀ hy).mp hxy_eq_one

/-- Zieve's roots-of-unity criterion (Lemma 2.1). For a field of cardinality `q` and
positive `r` and `d` with `d ∣ q - 1`, the polynomial `X ^ r * h.comp (X ^ ((q - 1) / d))`
permutes the field exactly when `r` and `(q - 1) / d` are coprime and the induced map
`x ↦ x ^ r * h.eval x ^ ((q - 1) / d)` permutes the `d`-th roots of unity. -/
theorem isPermutationPolynomial_X_pow_mul_comp_iff {F : Type*} [Field F] [Finite F]
    (h : F[X]) (r d : ℕ) (hr : 0 < r) (hd : 0 < d) (hdvd : d ∣ Nat.card F - 1) :
    (X ^ r * h.comp (X ^ ((Nat.card F - 1) / d))).IsPermutationPolynomial ↔
      Nat.Coprime r ((Nat.card F - 1) / d) ∧
        Set.BijOn (fun x : F => x ^ r * h.eval x ^ ((Nat.card F - 1) / d))
          {x : F | x ^ d = 1} {x : F | x ^ d = 1} := by
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hdvd ⊢
  simpa only [IsPermutationPolynomial, eval_mul, eval_pow, eval_X, eval_comp] using
    bijective_eval_X_pow_mul_comp_iff h r d hr hd hdvd

/-- A positive power of `X` permutes a finite field exactly when the exponent is coprime
to the order of the multiplicative group. -/
theorem isPermutationPolynomial_X_pow_iff_coprime {F : Type*} [Field F] [Finite F]
    (r : ℕ) (hr : 0 < r) :
    (X ^ r : F[X]).IsPermutationPolynomial ↔ Nat.Coprime r (Nat.card F - 1) := by
  have hbij : Set.BijOn (fun x : F => x ^ r) {x : F | x = 1} {x : F | x = 1} :=
    (Set.bijOn_id _).congr fun x (hx : x = 1) => by simp [hx]
  simpa [hbij] using
    isPermutationPolynomial_X_pow_mul_comp_iff (1 : F[X]) r 1 hr Nat.one_pos (one_dvd _)

end Polynomial
