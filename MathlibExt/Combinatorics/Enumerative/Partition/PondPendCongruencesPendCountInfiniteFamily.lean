/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.PondPendPartitions
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.NumberTheory.ModularForms.QParamProduct
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesQEulerProductPowPrimePowCongruence

/-!
# Infinite family of congruences modulo three for PEND partitions

Three-dissections of Euler products give `pendCount (27 * n + 19) ≡ 0 [MOD 3]` and the
internal congruence `pendCount (27 * n + 10) ≡ pendCount (3 * n + 1) [MOD 3]`. Induction
on `α`, with the exact offset formula, then gives `pendCount_infinite_family` for `1 ≤ α`.

Statements from James A. Sellers, *Elementary Proofs of Congruences for POND and PEND
Partitions*, Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999).
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology
open UpperHalfPlane Function
namespace MetaMathlibExt
local notation "𝕢" => Periodic.qParam 1
local notation "𝔣" => qEulerProduct

private theorem psi_dissection_eval (q : ℂ) (hq : ‖q‖ < 1) :
      eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 3) * eulerFunction (q ^ 9) * eulerFunction (q ^
        18) =
        eulerFunction q * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 3 + q * eulerFunction q *
          eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 3 := by
  have h := ramanujanPsi_three_dissection q hq
  have hn (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have he (k : ℕ) (hk : k ≠ 0) :
      QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k) = eulerFunction (q ^ k) := by
    rw [QPochhammer.qPochhammerInfRaw_eq_tprod, eulerFunction_eq_tprod (hn k hk)]
    simp only [pow_succ']
  have nzero (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) ≠ 0 := by
    rw [eulerFunction_eq_tprod (hn k hk)]
    simp_rw [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro n heq
      have heq' : (q ^ k) ^ (n + 1) = 1 := by linear_combination -heq
      have hlt := pow_lt_one₀ (norm_nonneg (q ^ k)) (hn k hk) (Nat.succ_ne_zero n)
      rwa [← norm_pow, heq', norm_one, lt_self_iff_false] at hlt
    · simpa [pow_succ, norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg _) (hn k hk)).mul_right ‖q ^ k‖
  have he1 := he 1 (by decide)
  simp only [pow_one] at he1
  simp only [he1, he 2 (by decide), he 3 (by decide), he 6 (by decide),
    he 9 (by decide), he 18 (by decide)] at h
  have hn1 : eulerFunction q ≠ 0 := by simpa using nzero 1 (by decide)
  field_simp [hn1, nzero 3 (by decide), nzero 9 (by decide),
    nzero 18 (by decide)] at h
  linear_combination h

private theorem psi_dissection_zero (τ : ℍ) :
    HasSum (fun m : ℕ ↦ coeff m (map (Int.castRingHom ℂ)
      ((𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18) - (𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3))) * 𝕢 τ ^ m)
        0 := by
  let F : ℤ⟦X⟧ := 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18
  let G : ℤ⟦X⟧ := 𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3
  have hE (k : ℕ) (hk : k ≠ 0) (τ : ℍ) :
      HasSum (fun m : ℕ ↦ coeff m (map (Int.castRingHom ℂ) (𝔣 k)) * 𝕢 τ ^ m)
        (eulerFunction (𝕢 τ ^ k)) := by
    rw [qEulerProduct_eq_expand k hk, map_expand]
    have hp : map (Int.castRingHom ℂ) (pentagonalSeries ℤ) = pentagonalSeries ℂ := by
      ext m
      simp only [coeff_map, Int.coe_castRingHom]
      by_cases hm : m ∈ Set.range pentagonal
      · obtain ⟨j, rfl⟩ := hm
        simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
      · simp [coeff_pentagonalSeries_eq_zero _ hm]
    rw [hp]
    have hinj : Function.Injective (k * ·) := mul_right_injective₀ hk
    apply (hinj.hasSum_iff ?_).mp
    · refine (hasSum_eulerFunction_pentagonalSeries (x := 𝕢 τ ^ k) (by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _)
          (Periodic.norm_qParam_lt_one one_pos τ.im_pos) hk)).congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    · intro m hm
      have hd : ¬ k ∣ m := by simpa [dvd_def, eq_comm] using hm
      simp [coeff_expand_of_not_dvd _ _ _ hd]
  have hm := ModularCurve.hasSum_qParam_mul 1 one_pos
  let q := 𝕢 τ
  have hF : HasSum (fun m : ℕ ↦ coeff m (map (Int.castRingHom ℂ) F) * q ^ m)
      (eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 3) * eulerFunction (q ^ 9) * eulerFunction (q
        ^ 18)) := by
    dsimp only [F, q]
    simpa only [map_mul, map_pow, pow_succ, pow_zero, one_mul] using
      (hm _ _ _ _
        (hm _ _ _ _
          (hm _ _ _ _
            (hm _ _ _ _
              (hE 2 (by decide))
              (hE 2 (by decide)))
            (hE 3 (by decide)))
          (hE 9 (by decide)))
        (hE 18 (by decide))) τ
  have hG : HasSum (fun m : ℕ ↦ coeff m (map (Int.castRingHom ℂ) G) * q ^ m)
      (eulerFunction q * eulerFunction (q ^ 6) * eulerFunction (q ^ 9) ^ 3 + q * eulerFunction q *
        eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 3) := by
    dsimp only [G, q]
    simpa only [map_mul, map_pow, pow_succ, pow_zero, one_mul, map_add, map_X] using
      (fun z ↦ by simpa only [map_add, add_mul] using
        ((hm _ _ _ _
            (hm _ _ _ _
              (hE 1 (by decide))
              (hE 6 (by decide)))
            (hm _ _ _ _
              (hm _ _ _ _
                (hE 9 (by decide))
                (hE 9 (by decide)))
              (hE 9 (by decide)))) z).add ((hm _ _ _ _
            (hm _ _ _ _
              (hm _ _ _ _
                (fun z ↦ by simpa +contextual [coeff_X, apply_ite, ite_mul] using
                  hasSum_ite_eq (1 : ℕ) (𝕢 z) :
                  ∀ z : ℍ, HasSum (fun m : ℕ ↦ coeff m (X : ℂ⟦X⟧) * 𝕢 z ^ m) (𝕢 z))
                (hE 1 (by decide)))
              (hE 3 (by decide)))
            (hm _ _ _ _
              (hm _ _ _ _
                (hE 18 (by decide))
                (hE 18 (by decide)))
              (hE 18 (by decide)))) z) :
        ∀ z : ℍ, HasSum (fun m : ℕ ↦ coeff m (((map (Int.castRingHom ℂ) (𝔣 1) * map (Int.castRingHom
          ℂ) (𝔣 6)) * ((map (Int.castRingHom ℂ) (𝔣 9) * map (Int.castRingHom ℂ) (𝔣 9)) * map
          (Int.castRingHom ℂ) (𝔣 9))) + ((((X : ℂ⟦X⟧) * map (Int.castRingHom ℂ) (𝔣 1)) * map
          (Int.castRingHom ℂ) (𝔣 3)) * ((map (Int.castRingHom ℂ) (𝔣 18) * map (Int.castRingHom ℂ) (𝔣
          18)) * map (Int.castRingHom ℂ) (𝔣 18)))) * 𝕢 z ^ m)
          (((eulerFunction (𝕢 z ^ 1) * eulerFunction (𝕢 z ^ 6)) * ((eulerFunction (𝕢 z ^ 9) *
            eulerFunction (𝕢 z ^ 9)) * eulerFunction (𝕢 z ^ 9))) + (((𝕢 z * eulerFunction (𝕢 z ^ 1))
            * eulerFunction (𝕢 z ^ 3)) * ((eulerFunction (𝕢 z ^ 18) * eulerFunction (𝕢 z ^ 18)) *
            eulerFunction (𝕢 z ^ 18))))) τ
  have he := psi_dissection_eval q (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  simpa only [map_sub, sub_mul, he, sub_self] using hF.sub hG

private theorem psi_dissection :
    𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18 =
      𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3 := by
  let F : ℤ⟦X⟧ := 𝔣 2 ^ 2 * 𝔣 3 * 𝔣 9 * 𝔣 18
  let G : ℤ⟦X⟧ := 𝔣 1 * 𝔣 6 * 𝔣 9 ^ 3 + X * 𝔣 1 * 𝔣 3 * 𝔣 18 ^ 3
  have heq : cuspFunction 1 (0 : ℍ → ℂ) = fun _ : ℂ ↦ (0 : ℂ) := by
    ext q
    simp [cuspFunction, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
    rw [heq]
    exact analyticAt_const
  apply PowerSeries.ext
  intro m
  have hc := UpperHalfPlane.qExpansion_coeff_unique (f := (0 : C(ℍ, ℂ)))
    (c := fun j ↦ coeff j (map (Int.castRingHom ℂ) (F - G))) one_pos han
    (by simpa only [smul_eq_mul, ContinuousMap.coe_zero, Pi.zero_apply] using psi_dissection_zero) m
  have hc' : ((F.coeff m : ℂ) - G.coeff m) = 0 := by
    simpa only [coeff_map, map_sub, Int.coe_castRingHom, Int.cast_sub,
      ContinuousMap.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] using hc
  exact_mod_cast sub_eq_zero.mp hc'

private instance : Fact (3 : ℕ).Prime := ⟨Nat.prime_three⟩

private abbrev S := (ZMod 3)⟦X⟧
private instance : CharP S 3 := charP_of_injective_ringHom PowerSeries.C_injective 3
private abbrev K := FractionRing S

private noncomputable def E (k : ℕ) : S :=
  map (Int.castRingHom (ZMod 3)) (𝔣 k)

private theorem E_const (k : ℕ) (hk : 0 < k) : constantCoeff (E k) = 1 := by
  rw [E, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_qEulerProduct hk]
  rfl

private theorem E_cube (k : ℕ) (hk : 0 < k) : E k ^ 3 = E (3 * k) := by
  ext n
  simp only [E, ← map_pow, coeff_map, Int.coe_castRingHom]
  apply (ZMod.intCast_eq_intCast_iff _ _ 3).mpr
  simpa using qEulerProduct_pow_prime_pow_congruence 3 1 1 k Nat.prime_three
    (by decide) (by decide) hk n

private theorem E_expand (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    expand a ha (E b) = E (a * b) := by
  simp only [E, ← map_expand, expand_qEulerProduct a b ha hb]

local notation "ι" => algebraMap S K

private theorem ι_inv (f : S) (hf : constantCoeff f ≠ 0) : ι f⁻¹ = (ι f)⁻¹ := by
  have h := congrArg ι (PowerSeries.mul_inv_cancel f hf)
  simp only [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

private theorem ι_E_ne (k : ℕ) (hk : 0 < k) : ι (E k) ≠ 0 := by
  intro h
  have he : E k = 0 := (IsFractionRing.injective S K) (by simpa using h)
  have hc := E_const k hk
  rw [he, map_zero] at hc
  exact zero_ne_one hc

private noncomputable def threeSection (r : ℕ) (f : S) : S :=
  mk fun n => coeff (3 * n + r) f

private theorem coeff_shift_expand (f : S) (n r s : ℕ) (hr : r < 3) (hs : s < 3) :
    coeff (3 * n + r) (X ^ s * expand 3 (by decide) f) =
      if r = s then coeff n f else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hrs : r = s
  · subst r
    rw [ite_eq_left (by omega), show 3 * n + s - s = 3 * n by omega, coeff_expand_mul]
    simp
  · rw [ite_eq_right hrs]
    by_cases hle : s ≤ 3 * n + r
    · rw [ite_eq_left hle, coeff_expand_of_not_dvd]
      rintro ⟨k, hk⟩
      omega
    · rw [ite_eq_right hle]

private theorem threeSection_split (r : ℕ) (hr : r < 3) (a b c : S) :
    threeSection r (expand 3 (by decide) a + X * expand 3 (by decide) b +
      X ^ 2 * expand 3 (by decide) c) =
      if r = 0 then a else if r = 1 then b else c := by
  ext n
  simp only [threeSection, coeff_mk, map_add]
  have h0 := coeff_shift_expand a n r 0 hr (by decide)
  have h1 := coeff_shift_expand b n r 1 hr (by decide)
  have h2 := coeff_shift_expand c n r 2 hr (by decide)
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  rw [h0, h1, h2]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> simp

private theorem expand_inv (a : ℕ) (ha : a ≠ 0) (f : S) (hf : constantCoeff f ≠ 0) :
    expand a ha f⁻¹ = (expand a ha f)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by simpa using hf)).mpr
  rw [← map_mul, PowerSeries.inv_mul_cancel f hf, map_one]

private theorem phi_three :
    E 1 ^ 2 * (E 2)⁻¹ =
      expand 3 (by decide) (E 3 ^ 2 * (E 6)⁻¹) -
      2 * X * expand 3 (by decide) (E 1 * E 6 ^ 2 * (E 2 * E 3)⁻¹) := by
  have h : E 1 ^ 2 * E 6 * E 9 * E 18 =
      E 2 * E 6 * E 9 ^ 3 - 2 * X * E 2 * E 3 * E 18 ^ 3 := by
    simpa only [E, map_mul, map_pow, map_sub, map_ofNat, map_X] using
      congrArg (map (Int.castRingHom (ZMod 3))) qEulerProduct_sq_div_three_dissection
  have h := congrArg ι h
  simp only [map_mul, map_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, E_expand,
    Nat.reduceMul, Nat.ofNat_pos, E_const, one_ne_zero, expand_inv, MvPowerSeries.mul_inv_rev,
    mul_one, Order.lt_two_iff, zero_le]
  apply IsFractionRing.injective S K
  simp only [map_mul, map_pow, map_sub, map_ofNat] at h ⊢
  rw [ι_inv (E 2) (by simp [E_const]), ι_inv (E 18) (by simp [E_const]),
    ι_inv (E 9) (by simp [E_const]), ι_inv (E 6) (by simp [E_const])]
  field_simp [ι_E_ne 2 (by decide), ι_E_ne 3 (by decide), ι_E_ne 6 (by decide),
    ι_E_ne 9 (by decide), ι_E_ne 18 (by decide)]
  linear_combination h

private theorem psi_three :
    E 2 ^ 2 * (E 1)⁻¹ =
      expand 3 (by decide) (E 2 * E 3 ^ 2 * (E 1 * E 6)⁻¹) +
      X * expand 3 (by decide) (E 6 ^ 2 * (E 3)⁻¹) := by
  have h : E 2 ^ 2 * E 3 * E 9 * E 18 =
      E 1 * E 6 * E 9 ^ 3 + X * E 1 * E 3 * E 18 ^ 3 := by
    simpa only [E, map_mul, map_pow, map_add, map_X] using
      congrArg (map (Int.castRingHom (ZMod 3))) psi_dissection
  have h := congrArg ι h
  simp only [MvPowerSeries.mul_inv_rev, map_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    E_expand, Nat.reduceMul, map_pow, Nat.ofNat_pos, E_const, one_ne_zero, expand_inv,
    Order.lt_one_iff, mul_one]
  apply IsFractionRing.injective S K
  simp only [map_mul, map_pow, map_add] at h ⊢
  rw [ι_inv (E 1) (by simp [E_const]), ι_inv (E 18) (by simp [E_const]),
    ι_inv (E 3) (by simp [E_const]), ι_inv (E 9) (by simp [E_const])]
  field_simp [ι_E_ne 1 (by decide), ι_E_ne 3 (by decide), ι_E_ne 6 (by decide),
    ι_E_ne 9 (by decide), ι_E_ne 18 (by decide)]
  linear_combination h

private noncomputable def P : S :=
  map (Int.castRingHom (ZMod 3)) (mk fun n => (pendCount n : ℤ))

private theorem P_theta :
    P = (E 1 ^ 2 * (E 2)⁻¹) * (E 4 ^ 2 * (E 2)⁻¹) * (E 3)⁻¹ := by
  have h : E 1 * E 4 * E 6 * P = E 2 * E 12 := by
    simpa only [E, P, map_mul] using
      congrArg (map (Int.castRingHom (ZMod 3))) pendCount_generatingFunction
  have h := congrArg ι h
  have h1 := congrArg ι (E_cube 1 (by decide))
  have h2 := congrArg ι (E_cube 2 (by decide))
  have h4 := congrArg ι (E_cube 4 (by decide))
  simp only [map_mul, map_pow] at h h1 h2 h4
  norm_num at h1 h2 h4
  apply IsFractionRing.injective S K
  simp only [map_mul, map_pow]
  rw [ι_inv (E 2) (by simp [E_const]), ι_inv (E 3) (by simp [E_const]), ← h1]
  rw [← h2, ← h4] at h
  field_simp [ι_E_ne 1 (by decide), ι_E_ne 2 (by decide)]
  have hc : ι P * ι (E 1) * ι (E 2) ^ 2 = ι (E 4) ^ 2 := by
    apply (mul_right_cancel₀ (ι_E_ne 2 (by decide)))
    apply (mul_right_cancel₀ (ι_E_ne 4 (by decide)))
    linear_combination h
  exact hc

private theorem psi_two_three :
    E 4 ^ 2 * (E 2)⁻¹ =
      expand 3 (by decide) (E 4 * E 6 ^ 2 * (E 2 * E 12)⁻¹) +
      X ^ 2 * expand 3 (by decide) (E 12 ^ 2 * (E 6)⁻¹) := by
  have h := congrArg (expand 2 (by decide) : S → S) psi_three
  simpa [map_mul, map_pow, expand_inv, E_const, E_expand, expand_mul,
    Nat.mul_comm, expand_X] using h

private theorem neg_two : (-2 : S) = 1 := by
  have h : (3 : S) = 0 := CharP.cast_eq_zero S 3
  linear_combination -h

private noncomputable def A : S := E 2 * E 4 * E 18 * (E 3 * E 12)⁻¹

private theorem P_one : threeSection 1 P = A := by
  let a : S := E 3 ^ 2 * (E 6)⁻¹
  let b : S := E 1 * E 6 ^ 2 * (E 2 * E 3)⁻¹
  let c : S := E 4 * E 6 ^ 2 * (E 2 * E 12)⁻¹
  let d : S := E 12 ^ 2 * (E 6)⁻¹
  have h : P = expand 3 (by decide) ((a * c - 2 * X * b * d) * (E 1)⁻¹) +
      X * expand 3 (by decide) ((-2 * b * c) * (E 1)⁻¹) +
      X ^ 2 * expand 3 (by decide) (a * d * (E 1)⁻¹) := by
    rw [P_theta, phi_three, psi_two_three]
    have htwo : expand 3 (by decide) (2 : S) = 2 := by
      change expand 3 (by decide) (C (2 : ZMod 3)) = C (2 : ZMod 3)
      rw [expand_C]
    simp only [map_mul, map_sub, map_pow, map_neg, expand_X, htwo]
    simp [expand_inv, E_const, E_expand, a, b, c, d]
    ring
  rw [h, threeSection_split 1 (by decide)]
  simp only [ite_eq_right (by decide : ¬(1 : ℕ) = 0)]
  rw [neg_two, one_mul]
  dsimp only [b, c, A]
  apply IsFractionRing.injective S K
  simp only [↓reduceIte, MvPowerSeries.mul_inv_rev, map_mul, map_pow, Nat.ofNat_pos, E_const,
    ne_eq, one_ne_zero, not_false_eq_true, ι_inv, Order.lt_two_iff, zero_le, Order.lt_one_iff]
  have h2 := congrArg ι (E_cube 2 (by decide))
  have h6 := congrArg ι (E_cube 6 (by decide))
  simp only [map_pow] at h2 h6
  norm_num at h2 h6
  rw [← h6, ← h2]
  field_simp [ι_E_ne 1 (by decide), ι_E_ne 2 (by decide), ι_E_ne 3 (by decide),
    ι_E_ne 12 (by decide)]

private noncomputable def U : S := E 2 * E 3 ^ 4 * (E 1 * E 6 ^ 2)⁻¹
private noncomputable def V : S := E 1 * E 6 ^ 4 * (E 2 * E 3 ^ 2)⁻¹
private noncomputable def W : S := E 3 * E 6

private theorem product_dissection_eval (q : ℂ) (hq : ‖q‖ < 1) :
      (eulerFunction q * eulerFunction (q ^ 2) + q * eulerFunction (q ^ 9) * eulerFunction (q ^ 18))
        * (eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 2) * (eulerFunction (q ^ 6) *
        eulerFunction (q ^ 9) ^ 2) + 2 * q ^ 2 * eulerFunction (q ^ 3) ^ 2 * eulerFunction (q ^ 18)
        ^ 6 =
        eulerFunction (q ^ 6) ^ 2 * eulerFunction (q ^ 9) ^ 6 := by
  have h := qPochhammer_three_dissection_product_one_two q hq
  have hn (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have he (k : ℕ) (hk : k ≠ 0) :
      QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k) = eulerFunction (q ^ k) := by
    rw [QPochhammer.qPochhammerInfRaw_eq_tprod, eulerFunction_eq_tprod (hn k hk)]
    simp only [pow_succ']
  have nzero (k : ℕ) (hk : k ≠ 0) : eulerFunction (q ^ k) ≠ 0 := by
    rw [eulerFunction_eq_tprod (hn k hk)]
    simp_rw [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro n heq
      have heq' : (q ^ k) ^ (n + 1) = 1 := by linear_combination -heq
      have hlt := pow_lt_one₀ (norm_nonneg (q ^ k)) (hn k hk) (Nat.succ_ne_zero n)
      rwa [← norm_pow, heq', norm_one, lt_self_iff_false] at hlt
    · simpa [pow_succ, norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg _) (hn k hk)).mul_right ‖q ^ k‖
  have he1 := he 1 one_ne_zero
  simp only [pow_one] at he1
  simp only [he1, he 2 (by decide), he 3 (by decide), he 6 (by decide),
    he 9 (by decide), he 18 (by decide)] at h
  field_simp [nzero 3 (by decide), nzero 6 (by decide), nzero 9 (by decide),
    nzero 18 (by decide)] at h
  linear_combination h

private theorem product_dissection_zero (τ : ℍ) :
    HasSum (fun m : ℕ ↦ coeff m (map (Int.castRingHom ℂ)
      (((𝔣 1 * 𝔣 2 + X * 𝔣 9 * 𝔣 18) * (𝔣 3 * 𝔣 18 ^ 2) * (𝔣 6 * 𝔣 9 ^ 2) + 2 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣
        18 ^ 6) - (𝔣 6 ^ 2 * 𝔣 9 ^ 6))) * 𝕢 τ ^ m) 0 := by
  let F : ℤ⟦X⟧ := (𝔣 1 * 𝔣 2 + X * 𝔣 9 * 𝔣 18) * (𝔣 3 * 𝔣 18 ^ 2) * (𝔣 6 * 𝔣 9 ^ 2) + 2 * X ^ 2 * 𝔣
    3 ^ 2 * 𝔣 18 ^ 6
  let G : ℤ⟦X⟧ := 𝔣 6 ^ 2 * 𝔣 9 ^ 6
  have hE (k : ℕ) (hk : k ≠ 0) (τ : ℍ) :
      HasSum (fun m : ℕ ↦ coeff m (map (Int.castRingHom ℂ) (𝔣 k)) * 𝕢 τ ^ m)
        (eulerFunction (𝕢 τ ^ k)) := by
    rw [qEulerProduct_eq_expand k hk, map_expand]
    have hp : map (Int.castRingHom ℂ) (pentagonalSeries ℤ) = pentagonalSeries ℂ := by
      ext m
      simp only [coeff_map, Int.coe_castRingHom]
      by_cases hm : m ∈ Set.range pentagonal
      · obtain ⟨j, rfl⟩ := hm
        simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
      · simp [coeff_pentagonalSeries_eq_zero _ hm]
    rw [hp]
    have hinj : Function.Injective (k * ·) := mul_right_injective₀ hk
    apply (hinj.hasSum_iff ?_).mp
    · refine (hasSum_eulerFunction_pentagonalSeries (x := 𝕢 τ ^ k) (by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _)
          (Periodic.norm_qParam_lt_one one_pos τ.im_pos) hk)).congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
    · intro m hm
      have hd : ¬ k ∣ m := by simpa [dvd_def, eq_comm] using hm
      simp [coeff_expand_of_not_dvd _ _ _ hd]
  have hm := ModularCurve.hasSum_qParam_mul 1 one_pos
  let q := 𝕢 τ
  have hF : HasSum (fun m : ℕ ↦ coeff m (map (Int.castRingHom ℂ) F) * q ^ m)
      ((eulerFunction q * eulerFunction (q ^ 2) + q * eulerFunction (q ^ 9) * eulerFunction (q ^
        18)) * (eulerFunction (q ^ 3) * eulerFunction (q ^ 18) ^ 2) * (eulerFunction (q ^ 6) *
        eulerFunction (q ^ 9) ^ 2) + 2 * q ^ 2 * eulerFunction (q ^ 3) ^ 2 * eulerFunction (q ^ 18)
        ^ 6) := by
    dsimp only [F, q]
    simpa only [map_mul, map_pow, pow_succ, pow_zero, one_mul, map_add, map_X, map_ofNat] using
      (fun z ↦ by simpa only [map_add, add_mul] using
        ((hm _ _ _ _
            (hm _ _ _ _
              (fun z ↦ by simpa only [map_add, add_mul] using
                ((hm _ _ _ _
                    (hE 1 (by decide))
                    (hE 2 (by decide))) z).add ((hm _ _ _ _
                    (hm _ _ _ _
                      (fun z ↦ by simpa +contextual [coeff_X, apply_ite, ite_mul] using
                        hasSum_ite_eq (1 : ℕ) (𝕢 z) :
                        ∀ z : ℍ, HasSum (fun m : ℕ ↦ coeff m (X : ℂ⟦X⟧) * 𝕢 z ^ m) (𝕢 z))
                      (hE 9 (by decide)))
                    (hE 18 (by decide))) z) :
                ∀ z : ℍ, HasSum (fun m : ℕ ↦ coeff m ((map (Int.castRingHom ℂ) (𝔣 1) * map
                  (Int.castRingHom ℂ) (𝔣 2)) + (((X : ℂ⟦X⟧) * map (Int.castRingHom ℂ) (𝔣 9)) * map
                  (Int.castRingHom ℂ) (𝔣 18))) * 𝕢 z ^ m)
                  ((eulerFunction (𝕢 z ^ 1) * eulerFunction (𝕢 z ^ 2)) + ((𝕢 z * eulerFunction (𝕢 z
                    ^ 9)) * eulerFunction (𝕢 z ^ 18))))
              (hm _ _ _ _
                (hE 3 (by decide))
                (hm _ _ _ _
                  (hE 18 (by decide))
                  (hE 18 (by decide)))))
            (hm _ _ _ _
              (hE 6 (by decide))
              (hm _ _ _ _
                (hE 9 (by decide))
                (hE 9 (by decide))))) z).add ((hm _ _ _ _
            (hm _ _ _ _
              (hm _ _ _ _
                (fun z ↦ by simpa +contextual [coeff_C, apply_ite, ite_mul] using
                  hasSum_ite_eq (0 : ℕ) (2 : ℂ) :
                  ∀ z : ℍ, HasSum (fun m : ℕ ↦ coeff m (C (2 : ℂ)) * 𝕢 z ^ m) (2 : ℂ))
                (hm _ _ _ _
                  (fun z ↦ by simpa +contextual [coeff_X, apply_ite, ite_mul] using
                    hasSum_ite_eq (1 : ℕ) (𝕢 z) :
                    ∀ z : ℍ, HasSum (fun m : ℕ ↦ coeff m (X : ℂ⟦X⟧) * 𝕢 z ^ m) (𝕢 z))
                  (fun z ↦ by simpa +contextual [coeff_X, apply_ite, ite_mul] using
                    hasSum_ite_eq (1 : ℕ) (𝕢 z) :
                    ∀ z : ℍ, HasSum (fun m : ℕ ↦ coeff m (X : ℂ⟦X⟧) * 𝕢 z ^ m) (𝕢 z))))
              (hm _ _ _ _
                (hE 3 (by decide))
                (hE 3 (by decide))))
            (hm _ _ _ _
              (hm _ _ _ _
                (hm _ _ _ _
                  (hm _ _ _ _
                    (hm _ _ _ _
                      (hE 18 (by decide))
                      (hE 18 (by decide)))
                    (hE 18 (by decide)))
                  (hE 18 (by decide)))
                (hE 18 (by decide)))
              (hE 18 (by decide)))) z) :
        ∀ z : ℍ, HasSum (fun m : ℕ ↦ coeff m (((((map (Int.castRingHom ℂ) (𝔣 1) * map
          (Int.castRingHom ℂ) (𝔣 2)) + (((X : ℂ⟦X⟧) * map (Int.castRingHom ℂ) (𝔣 9)) * map
          (Int.castRingHom ℂ) (𝔣 18))) * (map (Int.castRingHom ℂ) (𝔣 3) * (map (Int.castRingHom ℂ)
          (𝔣 18) * map (Int.castRingHom ℂ) (𝔣 18)))) * (map (Int.castRingHom ℂ) (𝔣 6) * (map
          (Int.castRingHom ℂ) (𝔣 9) * map (Int.castRingHom ℂ) (𝔣 9)))) + (((C (2 : ℂ) * ((X : ℂ⟦X⟧)
          * (X : ℂ⟦X⟧))) * (map (Int.castRingHom ℂ) (𝔣 3) * map (Int.castRingHom ℂ) (𝔣 3))) *
          (((((map (Int.castRingHom ℂ) (𝔣 18) * map (Int.castRingHom ℂ) (𝔣 18)) * map
          (Int.castRingHom ℂ) (𝔣 18)) * map (Int.castRingHom ℂ) (𝔣 18)) * map (Int.castRingHom ℂ) (𝔣
          18)) * map (Int.castRingHom ℂ) (𝔣 18)))) * 𝕢 z ^ m)
          (((((eulerFunction (𝕢 z ^ 1) * eulerFunction (𝕢 z ^ 2)) + ((𝕢 z * eulerFunction (𝕢 z ^ 9))
            * eulerFunction (𝕢 z ^ 18))) * (eulerFunction (𝕢 z ^ 3) * (eulerFunction (𝕢 z ^ 18) *
            eulerFunction (𝕢 z ^ 18)))) * (eulerFunction (𝕢 z ^ 6) * (eulerFunction (𝕢 z ^ 9) *
            eulerFunction (𝕢 z ^ 9)))) + ((((2 : ℂ) * (𝕢 z * 𝕢 z)) * (eulerFunction (𝕢 z ^ 3) *
            eulerFunction (𝕢 z ^ 3))) * (((((eulerFunction (𝕢 z ^ 18) * eulerFunction (𝕢 z ^ 18)) *
            eulerFunction (𝕢 z ^ 18)) * eulerFunction (𝕢 z ^ 18)) * eulerFunction (𝕢 z ^ 18)) *
            eulerFunction (𝕢 z ^ 18))))) τ
  have hG : HasSum (fun m : ℕ ↦ coeff m (map (Int.castRingHom ℂ) G) * q ^ m)
      (eulerFunction (q ^ 6) ^ 2 * eulerFunction (q ^ 9) ^ 6) := by
    dsimp only [G, q]
    simpa only [map_mul, map_pow, pow_succ, pow_zero, one_mul] using
      (hm _ _ _ _
        (hm _ _ _ _
          (hE 6 (by decide))
          (hE 6 (by decide)))
        (hm _ _ _ _
          (hm _ _ _ _
            (hm _ _ _ _
              (hm _ _ _ _
                (hm _ _ _ _
                  (hE 9 (by decide))
                  (hE 9 (by decide)))
                (hE 9 (by decide)))
              (hE 9 (by decide)))
            (hE 9 (by decide)))
          (hE 9 (by decide)))) τ
  have he := product_dissection_eval q (Periodic.norm_qParam_lt_one one_pos τ.im_pos)
  simpa only [map_sub, sub_mul, he, sub_self] using hF.sub hG

private theorem product_dissection :
    (𝔣 1 * 𝔣 2 + X * 𝔣 9 * 𝔣 18) * (𝔣 3 * 𝔣 18 ^ 2) * (𝔣 6 * 𝔣 9 ^ 2) +
      2 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 18 ^ 6 = 𝔣 6 ^ 2 * 𝔣 9 ^ 6 := by
  let F : ℤ⟦X⟧ := (𝔣 1 * 𝔣 2 + X * 𝔣 9 * 𝔣 18) * (𝔣 3 * 𝔣 18 ^ 2) * (𝔣 6 * 𝔣 9 ^ 2) + 2 * X ^ 2 * 𝔣
    3 ^ 2 * 𝔣 18 ^ 6
  let G : ℤ⟦X⟧ := 𝔣 6 ^ 2 * 𝔣 9 ^ 6
  have heq : cuspFunction 1 (0 : ℍ → ℂ) = fun _ : ℂ ↦ (0 : ℂ) := by
    ext q
    simp [cuspFunction, Periodic.cuspFunction_zero]
  have han : AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
    rw [heq]
    exact analyticAt_const
  apply PowerSeries.ext
  intro m
  have hc := UpperHalfPlane.qExpansion_coeff_unique (f := (0 : C(ℍ, ℂ)))
    (c := fun j ↦ coeff j (map (Int.castRingHom ℂ) (F - G))) one_pos han
    (by simpa only [smul_eq_mul, ContinuousMap.coe_zero, Pi.zero_apply] using
      product_dissection_zero) m
  have hc' : ((F.coeff m : ℂ) - G.coeff m) = 0 := by
    simpa only [coeff_map, map_sub, Int.coe_castRingHom, Int.cast_sub,
      ContinuousMap.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero] using hc
  exact_mod_cast sub_eq_zero.mp hc'

private theorem product_three :
    E 1 * E 2 = expand 3 (by decide) U - X * expand 3 (by decide) W +
      X ^ 2 * expand 3 (by decide) V := by
  have h : (E 1 * E 2 + X * E 9 * E 18) * (E 3 * E 18 ^ 2) *
      (E 6 * E 9 ^ 2) + 2 * X ^ 2 * E 3 ^ 2 * E 18 ^ 6 = E 6 ^ 2 * E 9 ^ 6 := by
    simpa only [E, map_add, map_mul, map_pow, map_ofNat, map_X] using
      congrArg (map (Int.castRingHom (ZMod 3))) product_dissection
  have h := congrArg ι h
  dsimp only [U, V, W]
  simp only [MvPowerSeries.mul_inv_rev, map_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, E_expand, Nat.reduceMul, map_pow, Nat.ofNat_pos, E_const,
    one_pow, one_ne_zero, expand_inv, Order.lt_one_iff, mul_one, Order.lt_two_iff, zero_le]
  apply IsFractionRing.injective S K
  simp only [map_mul, map_pow, map_add, map_ofNat] at h
  have hneg : (-2 : K) = 1 := by
    simpa only [map_neg, map_ofNat, map_one] using congrArg ι neg_two
  simp [ι_inv, E_const]
  field_simp [ι_E_ne 3 (by decide), ι_E_ne 6 (by decide), ι_E_ne 9 (by decide),
    ι_E_ne 18 (by decide)]
  linear_combination h + ι X ^ 2 * ι (E 3) ^ 2 * ι (E 18) ^ 6 * hneg

private theorem U_mul_V : U * V = W ^ 2 := by
  apply IsFractionRing.injective S K
  simp [U, V, W, ι_inv, E_const]
  field_simp [ι_E_ne 1 (by decide), ι_E_ne 2 (by decide), ι_E_ne 3 (by decide),
    ι_E_ne 6 (by decide)]

private theorem product_square_three :
    (E 1 * E 2) ^ 2 = expand 3 (by decide) (U ^ 2 + X * W * V) +
      X * expand 3 (by decide) (U * W + X * V ^ 2) := by
  rw [product_three]
  simp only [map_add, map_mul, map_pow, expand_X]
  have huv := congrArg (expand 3 (by decide) : S → S) U_mul_V
  simp only [map_mul, map_pow] at huv
  have h3 : (3 : S) = 0 := CharP.cast_eq_zero S 3
  linear_combination 2 * X ^ 2 * huv +
    (-X * expand 3 (by decide) U * expand 3 (by decide) W +
      X ^ 2 * expand 3 (by decide) W ^ 2 -
      X ^ 3 * expand 3 (by decide) W * expand 3 (by decide) V) * h3

private noncomputable def B : S := E 6 ^ 5 * (E 1 * E 2 * E 12 ^ 2)⁻¹
private noncomputable def L : S := E 2 * E 4 * E 6 * (E 1 * E 12)⁻¹

private theorem A_zero : threeSection 0 A = B := by
  let f : S := E 6 * (E 1 * E 4)⁻¹
  have h : A = expand 3 (by decide) (expand 2 (by decide) U * f) +
      X * expand 3 (by decide) (X * expand 2 (by decide) V * f) +
      X ^ 2 * expand 3 (by decide) (-expand 2 (by decide) W * f) := by
    have ht := congrArg (expand 2 (by decide) : S → S) product_three
    have ha : A = expand 2 (by decide) (E 1 * E 2) * expand 3 (by decide) f := by
      simp [A, f, map_mul, expand_inv, E_const, E_expand]
      ring
    rw [ha, ht]
    simp only [map_add, map_sub, map_neg, map_mul, map_pow, expand_X, ← expand_mul]
    norm_num
    ring
  rw [h, threeSection_split 0 (by decide)]
  apply IsFractionRing.injective S K
  simp [U, f, B, map_mul, map_pow, expand_inv, E_const, E_expand, ι_inv]
  field_simp [ι_E_ne 1 (by decide), ι_E_ne 2 (by decide), ι_E_ne 4 (by decide),
    ι_E_ne 12 (by decide)]

private theorem B_product_square : B = expand 3 (by decide) L * (E 1 * E 2) ^ 2 := by
  apply IsFractionRing.injective S K
  simp only [B, MvPowerSeries.mul_inv_rev, map_mul, map_pow, Nat.ofNat_pos, E_const, one_pow,
    ne_eq, one_ne_zero, not_false_eq_true, ι_inv, Order.lt_two_iff, zero_le, Order.lt_one_iff, L,
    OfNat.ofNat_ne_zero, E_expand, Nat.reduceMul, expand_inv, mul_one]
  have h1 := congrArg ι (E_cube 1 (by decide))
  have h2 := congrArg ι (E_cube 2 (by decide))
  have h6 := congrArg ι (E_cube 6 (by decide))
  have h12 := congrArg ι (E_cube 12 (by decide))
  simp only [map_pow] at h1 h2 h6 h12
  norm_num at h1 h2 h6 h12
  rw [← h1, ← h12, ← h6, ← h2]
  field_simp [ι_E_ne 1 (by decide), ι_E_ne 2 (by decide), ι_E_ne 12 (by decide)]

private theorem B_three :
    B = expand 3 (by decide) (L * (U ^ 2 + X * W * V)) +
      X * expand 3 (by decide) (L * (U * W + X * V ^ 2)) := by
  rw [B_product_square, product_square_three]
  simp only [map_mul]
  ring

private theorem B_two : threeSection 2 B = 0 := by
  rw [B_three]
  have h := threeSection_split 2 (by decide) (L * (U ^ 2 + X * W * V))
    (L * (U * W + X * V ^ 2)) 0
  simpa using h

private theorem B_one : threeSection 1 B = A := by
  rw [B_three]
  have h := threeSection_split 1 (by decide) (L * (U ^ 2 + X * W * V))
    (L * (U * W + X * V ^ 2)) 0
  have hs : threeSection 1 (expand 3 (by decide) (L * (U ^ 2 + X * W * V)) +
      X * expand 3 (by decide) (L * (U * W + X * V ^ 2))) =
      L * (U * W + X * V ^ 2) := by simpa using h
  rw [hs]
  have hp := congrArg ι phi_three
  simp only [map_mul, map_pow, Order.lt_two_iff, zero_le, E_const, ne_eq, one_ne_zero,
    not_false_eq_true, ι_inv, OfNat.ofNat_ne_zero, E_expand, Nat.reduceMul, Nat.ofNat_pos,
    expand_inv, MvPowerSeries.mul_inv_rev, mul_one, map_sub, map_ofNat] at hp
  apply IsFractionRing.injective S K
  simp only [L, MvPowerSeries.mul_inv_rev, U, W, V, map_mul, Nat.ofNat_pos, E_const, ne_eq,
    one_ne_zero, not_false_eq_true, ι_inv, Order.lt_one_iff, map_add, map_pow, one_pow,
    Order.lt_two_iff, zero_le, A]
  have h1 := congrArg ι (E_cube 1 (by decide))
  have h2 := congrArg ι (E_cube 2 (by decide))
  have h3 := congrArg ι (E_cube 3 (by decide))
  have h6 := congrArg ι (E_cube 6 (by decide))
  simp only [map_pow] at h1 h2 h3 h6
  norm_num at h1 h2 h3 h6
  rw [← h6, ← h3, ← h2, ← h1] at hp
  rw [← h6, ← h2, ← h1]
  field_simp [ι_E_ne 1 (by decide), ι_E_ne 2 (by decide)] at hp
  field_simp [ι_E_ne 1 (by decide), ι_E_ne 2 (by decide), ι_E_ne 12 (by decide)]
  have hn := congrArg ι neg_two
  simp only [map_neg, map_ofNat, map_one] at hn
  linear_combination -ι (E 4) * hp - ι X * ι (E 2) ^ 24 * ι (E 4) * hn

private theorem coeff_A (n : ℕ) : coeff n A = (pendCount (3 * n + 1) : ZMod 3) := by
  have h := congrArg (coeff n) P_one
  simpa only [threeSection, P, coeff_mk, coeff_map, Int.coe_castRingHom,
    Int.cast_natCast] using h.symm

private theorem coeff_B (n : ℕ) : coeff n B = (pendCount (9 * n + 1) : ZMod 3) := by
  rw [← A_zero]
  simp only [threeSection, coeff_mk, Nat.add_zero]
  simpa only [show 3 * (3 * n) + 1 = 9 * n + 1 by omega] using coeff_A (3 * n)

private theorem pendCount_recurrences (n : ℕ) :
    pendCount (27 * n + 19) ≡ 0 [MOD 3] ∧
      pendCount (27 * n + 10) ≡ pendCount (3 * n + 1) [MOD 3] := by
  have hzero := congrArg (coeff n) B_two
  have hstep := congrArg (coeff n) B_one
  simp only [threeSection, coeff_mk, coeff_B, map_zero] at hzero
  simp only [threeSection, coeff_mk, coeff_B, coeff_A] at hstep
  rw [show 9 * (3 * n + 2) + 1 = 27 * n + 19 by omega] at hzero
  rw [show 9 * (3 * n + 1) + 1 = 27 * n + 10 by omega] at hstep
  exact ⟨(ZMod.natCast_eq_natCast_iff _ _ 3).mp hzero,
    (ZMod.natCast_eq_natCast_iff _ _ 3).mp hstep⟩

private def pendIndex (α n : ℕ) : ℕ :=
  3 ^ (2 * α + 1) * n + (17 * 3 ^ (2 * α) - 1) / 8

private theorem offset_exact (α : ℕ) :
    8 * ((17 * 3 ^ (2 * α) - 1) / 8) + 1 = 17 * 3 ^ (2 * α) := by
  have hp : 3 ^ (2 * α) ≡ 1 [MOD 8] := by
    rw [pow_mul]
    simpa using (show 3 ^ 2 ≡ 1 [MOD 8] by decide).pow α
  have hmul := (show 17 ≡ 1 [MOD 8] by decide).mul hp
  have hpos : 1 ≤ 17 * 3 ^ (2 * α) := by
    have := pow_pos (by decide : 0 < (3 : ℕ)) (2 * α)
    omega
  have hrem : (17 * 3 ^ (2 * α) - 1) % 8 = 0 := by
    have hmod : (17 * 3 ^ (2 * α)) % 8 = 1 := by
      simpa [Nat.ModEq] using hmul
    omega
  have hdiv := Nat.mod_add_div (17 * 3 ^ (2 * α) - 1) 8
  omega

private theorem pendIndex_one (n : ℕ) : pendIndex 1 n = 27 * n + 19 := by
  norm_num [pendIndex]

private theorem pendIndex_succ (α n : ℕ) :
    pendIndex (α + 1) n = 9 * pendIndex α n + 1 := by
  have h0 := offset_exact α
  have h1 := offset_exact (α + 1)
  have hp : 3 ^ (2 * (α + 1)) = 9 * 3 ^ (2 * α) := by
    rw [show 2 * (α + 1) = 2 * α + 2 by omega, pow_add]
    ring
  have ho : (17 * 3 ^ (2 * (α + 1)) - 1) / 8 =
      9 * ((17 * 3 ^ (2 * α) - 1) / 8) + 1 := by
    rw [hp] at h1
    omega
  simp only [pendIndex]
  rw [ho, pow_succ, pow_succ, hp]
  ring

private theorem pendIndex_mod_three (α n : ℕ) (hα : 1 ≤ α) :
    pendIndex α n % 3 = 1 := by
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_le hα
  rw [Nat.add_comm 1 β, pendIndex_succ]
  omega

@[expose] public section

/-- **Infinite family of congruences modulo 3 for PEND partitions.** Let $\mathrm{pend}(m)$ be
the number of PEND partitions of $m$. For all natural numbers $\alpha \ge 1$ and $n$,
$\mathrm{pend}\left(3^{2\alpha+1} n + (17 \cdot 3^{2\alpha} - 1)/8\right) \equiv 0 \pmod{3}$.

The division by $8$ is exact, since $3^{2\alpha} \equiv 1 \pmod{8}$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Theorem 6 (`jis-2024-24.4.7-thm-6`). -/
public theorem pendCount_infinite_family (α n : ℕ) (hα : 1 ≤ α) :
    pendCount (3 ^ (2 * α + 1) * n + (17 * 3 ^ (2 * α) - 1) / 8) ≡ 0 [MOD 3] := by
  change pendCount (pendIndex α n) ≡ 0 [MOD 3]
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_le hα
  clear hα
  induction β with
  | zero =>
    simpa only [Nat.add_zero, pendIndex_one] using (pendCount_recurrences n).1
  | succ β ih =>
    have hm := pendIndex_mod_three (1 + β) n (by omega)
    have hd := Nat.mod_add_div (pendIndex (1 + β) n) 3
    have he : pendIndex (1 + β) n = 3 * (pendIndex (1 + β) n / 3) + 1 := by omega
    change pendCount (pendIndex ((1 + β) + 1) n) ≡ 0 [MOD 3]
    rw [pendIndex_succ]
    have hi : 9 * pendIndex (1 + β) n + 1 =
        27 * (pendIndex (1 + β) n / 3) + 10 := by omega
    rw [hi]
    have hrec := (pendCount_recurrences (pendIndex (1 + β) n / 3)).2
    rw [← he] at hrec
    exact hrec.trans ih

end

end MetaMathlibExt
