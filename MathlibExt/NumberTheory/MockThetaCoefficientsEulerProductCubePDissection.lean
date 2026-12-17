/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import Mathlib.Algebra.FiniteSupport.Basic
import MathlibExt.NumberTheory.MockThetaCoefficients

/-!
# The p-dissection of the cube of Euler's product

For an odd prime, this module separates the residue classes in Jacobi's cube series and
distinguishes the central triangular offset from all the ordinary offsets.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Lemma 3.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

namespace eulerProduct_cube_p_dissection

private def hit (d t : ℕ) : ℤ :=
  if t * (t + 1) = 2 * d then (-1) ^ t * (2 * (t : ℤ) + 1) else 0

private theorem hit_finite (d : ℕ) : Function.HasFiniteSupport (hit d) := by
  apply (Finset.range (d + 1)).finite_toSet.subset
  intro t ht
  have h : t * (t + 1) = 2 * d := by
    by_contra h
    exact ht (ite_eq_right h)
  simp only [Finset.mem_coe, Finset.mem_range]
  nlinarith

private theorem coeff_lacunary (f : ℕ → ℕ) (w : ℕ → ℤ)
    (hf : ∀ n, n ≤ f n) (d : ℕ) :
    coeff d (PowerSeries.mk fun e => ∑ n ∈ Finset.range (e + 1),
      if f n = e then w n else 0) = ∑ᶠ n, if f n = d then w n else 0 := by
  rw [coeff_mk]
  symm
  apply finsum_eq_finsetSum_of_support_subset
  intro n hn
  have h : f n = d := by
    by_contra h
    exact hn (ite_eq_right h)
  simp only [Finset.mem_coe, Finset.mem_range]
  have := hf n
  omega

private theorem coeff_shifted_lacunary (a : ℤ) (s : ℕ) (f : ℕ → ℕ) (w : ℕ → ℤ)
    (hf : ∀ n, n ≤ f n) (d : ℕ) :
    coeff d (C a * X ^ s * PowerSeries.mk (fun e => ∑ n ∈ Finset.range (e + 1),
      if f n = e then w n else 0)) =
      ∑ᶠ n, if s + f n = d then a * w n else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hs
  · rw [coeff_lacunary f w hf, mul_finsum]
    apply finsum_congr
    intro n
    have he : f n = d - s ↔ s + f n = d := by omega
    simp only [he, mul_ite, mul_zero]
  · rw [mul_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro n
    exact ite_eq_right (by omega)

private theorem coeff_cube (d : ℕ) :
    coeff d (qEulerProduct 1 ^ 3) = ∑ᶠ t, hit d t := by
  rw [qEulerProduct_one, pentagonalSeries_pow_three]
  by_cases hd : ∃ t, (t + 1).choose 2 = d
  · obtain ⟨t, ht⟩ := hd
    rw [← ht, coeff_jacobiCubeSeries_triangle, finsum_eq_single _ t]
    · simp only [hit, two_mul_choose_two_succ, ite_true]
    · intro s hst
      apply ite_eq_right
      intro hs
      apply hst
      have ht' := two_mul_choose_two_succ t
      nlinarith
  · rw [coeff_jacobiCubeSeries_eq_zero (by
      intro t ht
      exact hd ⟨t, ht⟩)]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    apply ite_eq_right
    intro ht
    apply hd
    refine ⟨t, ?_⟩
    have ht' := two_mul_choose_two_succ t
    omega

private theorem ordinary_degree (p k n : ℕ) :
    k * (k + 1) / 2 + p * n * (p * n + 2 * k + 1) / 2 =
      (p * n + k) * (p * n + k + 1) / 2 := by
  have hk := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k)
  have ht := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (p * n + k))
  have hr : 2 ∣ p * n * (p * n + 2 * k + 1) := by
    have h := Nat.two_dvd_mul_add_one (p * n)
    have : p * n * (p * n + 2 * k + 1) =
        p * n * (p * n + 1) + 2 * (p * n * k) := by ring
    rw [this]
    exact dvd_add h (dvd_mul_right 2 _)
  have hn := Nat.mul_div_cancel' hr
  nlinarith

private theorem ordinary_bound (p : ℕ) (hp : 0 < p) (k n : ℕ) :
    n ≤ p * n * (p * n + 2 * k + 1) / 2 := by
  have hpn : n ≤ p * n := by nlinarith
  have hprod : 2 * n ≤ p * n * (p * n + 2 * k + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · nlinarith
  omega

private theorem coeff_ordinary (p : ℕ) (hp : Odd p) (hp0 : 0 < p) (k d : ℕ) :
    coeff d ((-1) ^ k * X ^ (k * (k + 1) / 2) *
      PowerSeries.mk (fun e => ∑ n ∈ Finset.range (e + 1),
        if p * n * (p * n + 2 * k + 1) / 2 = e then
          (-1) ^ n * ((2 * p * n + 2 * k + 1 : ℕ) : ℤ) else 0)) =
      ∑ᶠ n, hit d (p * n + k) := by
  have hc : (-1 : ℤ⟦X⟧) ^ k = C ((-1 : ℤ) ^ k) := by simp
  rw [hc, coeff_shifted_lacunary _ _ _ _ (ordinary_bound p hp0 k)]
  apply finsum_congr
  intro n
  have ht := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (p * n + k))
  have he : k * (k + 1) / 2 + p * n * (p * n + 2 * k + 1) / 2 = d ↔
      (p * n + k) * (p * n + k + 1) = 2 * d := by
    rw [ordinary_degree]
    omega
  simp only [hit, he]
  split_ifs
  · have hsign : (-1 : ℤ) ^ (p * n + k) = (-1) ^ k * (-1) ^ n := by
      rw [pow_add, pow_mul, hp.neg_one_pow]
      ring
    rw [hsign]
    push_cast
    ring
  · rfl

private theorem scaled_triangle_bound (r : ℕ) (hr : 0 < r) (n : ℕ) :
    n ≤ r * (n * (n + 1) / 2) := by
  have ht := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)
  have hn : n ≤ n * (n + 1) / 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · nlinarith
  nlinarith

private theorem cube_expanded (r : ℕ) (hr : 0 < r) :
    qEulerProduct r ^ 3 =
      PowerSeries.mk (fun e => ∑ n ∈ Finset.range (e + 1),
        if r * (n * (n + 1) / 2) = e then
          (-1) ^ n * ((2 * n + 1 : ℕ) : ℤ) else 0) := by
  rw [qEulerProduct_eq_expand r (by omega), ← map_pow]
  ext d
  rw [coeff_expand, coeff_lacunary _ _ (scaled_triangle_bound r hr)]
  split_ifs with hd
  · rw [← qEulerProduct_one, coeff_cube]
    apply finsum_congr
    intro n
    have ht := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)
    have hdr := Nat.mul_div_cancel' hd
    have he : n * (n + 1) = 2 * (d / r) ↔ r * (n * (n + 1) / 2) = d := by
      constructor <;> intro h <;> nlinarith
    simp only [hit, he]
    split_ifs
    · push_cast
      rfl
    · rfl
  · symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro n
    apply ite_eq_right
    intro he
    exact hd ⟨n * (n + 1) / 2, he.symm⟩

private theorem central_degree (p h n : ℕ) (hp : p = 2 * h + 1) :
    (p ^ 2 - 1) / 8 + p ^ 2 * (n * (n + 1) / 2) =
      (p * n + h) * (p * n + h + 1) / 2 := by
  have hh := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one h)
  have hn := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one n)
  have ht := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (p * n + h))
  have hp1 : 1 ≤ p ^ 2 := by nlinarith
  have hc : 8 * ((p ^ 2 - 1) / 8) = p ^ 2 - 1 := by
    apply Nat.mul_div_cancel'
    refine ⟨h * (h + 1) / 2, ?_⟩
    have hsub : p ^ 2 - 1 + 1 = p ^ 2 := by omega
    nlinarith
  have hsub : p ^ 2 - 1 + 1 = p ^ 2 := by omega
  subst p
  nlinarith [congrArg (fun x : ℕ => (2 * h + 1) ^ 2 * x) hn]

private theorem coeff_central (p : ℕ) (hp : Odd p) (hp0 : 0 < p) (d : ℕ) :
    coeff d ((p : ℤ⟦X⟧) * (-1) ^ ((p - 1) / 2) * X ^ ((p ^ 2 - 1) / 8) *
      qEulerProduct (p ^ 2) ^ 3) =
      ∑ᶠ n, hit d (p * n + (p - 1) / 2) := by
  have hodd : p = 2 * ((p - 1) / 2) + 1 := by
    obtain ⟨h, hh⟩ := hp
    omega
  have hpSq : 0 < p ^ 2 := pow_pos hp0 _
  have hc : (p : ℤ⟦X⟧) * (-1) ^ ((p - 1) / 2) =
      C ((p : ℤ) * (-1) ^ ((p - 1) / 2)) := by simp
  rw [hc, cube_expanded _ hpSq,
    coeff_shifted_lacunary _ _ _ _ (scaled_triangle_bound _ hpSq)]
  apply finsum_congr
  intro n
  have ht := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (p * n + (p - 1) / 2))
  have he : (p ^ 2 - 1) / 8 + p ^ 2 * (n * (n + 1) / 2) = d ↔
      (p * n + (p - 1) / 2) * (p * n + (p - 1) / 2 + 1) = 2 * d := by
    rw [central_degree p ((p - 1) / 2) n hodd]
    omega
  simp only [hit, he]
  split_ifs
  · have hsign : (-1 : ℤ) ^ (p * n + (p - 1) / 2) =
        (-1) ^ ((p - 1) / 2) * (-1) ^ n := by
      rw [pow_add, pow_mul, hp.neg_one_pow]
      ring
    rw [hsign]
    have hoddZ : (p : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast hodd
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hoddZ]
    ring
  · rfl

private theorem offset_separation (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) (hk : k ∈ (Finset.range p).erase ((p - 1) / 2)) :
    ¬ (k ^ 2 + k) / 2 ≡ (p ^ 2 - 1) / 8 [MOD p] := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hodd : p = 2 * ((p - 1) / 2) + 1 := by
    obtain ⟨h, hh⟩ := hp.odd_of_ne_two hp2
    omega
  obtain ⟨hkne, hklt⟩ := Finset.mem_erase.mp hk
  have hklt := Finset.mem_range.mp hklt
  by_cases hlo : k ≤ (p - 3) / 2
  · exact (ramanujanPsi_p_dissection p hp hp2).2 k hlo
  · have hrange : p - 1 - k ≤ (p - 3) / 2 := by omega
    have hreflect : (k ^ 2 + k) / 2 =
        ((p - 1 - k) ^ 2 + (p - 1 - k)) / 2 + p * (k - (p - 1) / 2) := by
      have h₁ := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k)
      have h₂ := Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (p - 1 - k))
      rw [show k * (k + 1) = k ^ 2 + k by ring] at h₁
      rw [show (p - 1 - k) * (p - 1 - k + 1) =
        (p - 1 - k) ^ 2 + (p - 1 - k) by ring] at h₂
      have hkdiff : k - (p - 1) / 2 + (p - 1) / 2 = k := by omega
      have hsum : p - 1 - k + k + 1 = p := by omega
      nlinarith
    intro h
    apply (ramanujanPsi_p_dissection p hp hp2).2 (p - 1 - k) hrange
    change _ % p = _ % p at h ⊢
    rw [hreflect, Nat.add_mod] at h
    simpa using h

end eulerProduct_cube_p_dissection

local notation "𝔣" => qEulerProduct

open eulerProduct_cube_p_dissection in
/-- **The $p$-dissection of $f_1^3$.** Let $p$ be an odd prime and, for $k \ge 1$, let
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Then, as integer power series,
$$
f_1^3 = \sum_{k=0,\ k \ne (p-1)/2}^{p-1} (-1)^k q^{k(k+1)/2}
\sum_{n \ge 0} (-1)^n (2pn + 2k + 1) q^{pn(pn+2k+1)/2} +
p (-1)^{(p-1)/2} q^{(p^2-1)/8} f_{p^2}^3.
$$
Moreover, $(k^2 + k)/2 \not\equiv (p^2 - 1)/8 \pmod p$ for every integer $k$ with
$0 \le k \le p - 1$ and $k \ne (p-1)/2$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Lemma 3 (`integers-2025-A72-lem-3`). -/
public theorem eulerProduct_cube_p_dissection (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    𝔣 1 ^ 3 =
        ∑ k ∈ (Finset.range p).erase ((p - 1) / 2),
          (-1) ^ k * X ^ (k * (k + 1) / 2) *
            PowerSeries.mk (fun e => ∑ n ∈ Finset.range (e + 1),
              if p * n * (p * n + 2 * k + 1) / 2 = e then
                (-1) ^ n * ((2 * p * n + 2 * k + 1 : ℕ) : ℤ) else 0) +
          (p : ℤ⟦X⟧) * (-1) ^ ((p - 1) / 2) * X ^ ((p ^ 2 - 1) / 8) * 𝔣 (p ^ 2) ^ 3 ∧
      ∀ k ∈ (Finset.range p).erase ((p - 1) / 2),
        ¬ (k ^ 2 + k) / 2 ≡ (p ^ 2 - 1) / 8 [MOD p]
    := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hpodd := hp.odd_of_ne_two hp2
  constructor
  · ext d
    rw [map_add, map_sum, coeff_cube, coeff_central p hpodd hp.pos]
    simp_rw [coeff_ordinary p hpodd hp.pos]
    let e := (Equiv.prodComm (Fin p) ℕ).trans (Nat.divModEquiv p).symm
    have hrows : (∑ᶠ t, hit d t) = ∑ k ∈ Finset.range p, ∑ᶠ n, hit d (p * n + k) := by
      rw [← finsum_comp_equiv e,
        finsum_curry _ ((hit_finite d).fun_comp_of_injective e.injective),
        finsum_eq_sum_of_fintype]
      simpa only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap, Nat.divModEquiv_symm_apply,
        Nat.mul_comm] using Fin.sum_univ_eq_sum_range (fun k => ∑ᶠ n, hit d (p * n + k)) p
    rw [hrows]
    symm
    exact Finset.sum_erase_add _ _ (Finset.mem_range.mpr (by have := hp.pos; omega))
  · intro k hk
    exact offset_separation p hp hp2 k hk


end

end MetaMathlibExt
