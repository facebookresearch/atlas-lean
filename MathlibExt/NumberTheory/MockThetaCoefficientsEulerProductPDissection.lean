/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import MathlibExt.NumberTheory.MockThetaCoefficients
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The $p$-dissection of $f_1$

This module proves the $p$-dissection of the Euler product $f_1$: for a prime $p \ge 5$,
`eulerProduct_p_dissection` writes $f_1$ as a sum of signed Ramanujan theta terms indexed by
$t \ne c$ plus a central Euler-product term, and shows each non-central offset differs from
the central offset modulo $p$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Lemma 2.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" => qEulerProduct

namespace eulerProduct_p_dissection

open Function

private def hit (n : ℕ) (j : ℤ) : ℤ :=
  if j * (3 * j + 1) = 2 * n then (-1) ^ j.natAbs else 0

private theorem hit_finite (n : ℕ) : HasFiniteSupport (hit n) := by
  apply (Finset.Icc (-(2 * n : ℤ) - 1) (2 * n : ℤ)).finite_toSet.subset
  intro j hj
  have h : j * (3 * j + 1) = 2 * n := by
    by_contra h
    exact hj (ite_eq_right h)
  simp only [Finset.mem_coe, Finset.mem_Icc]
  constructor <;> nlinarith [sq_nonneg j, sq_nonneg (j + 1), h]

private theorem coeff_pentagonal (n : ℕ) :
    coeff n (pentagonalSeries ℤ) = ∑ᶠ j, hit n j := by
  have key : ∀ x : ℤ, (x * (3 * x + 1) = 2 * (n : ℤ)) ↔ pentagonal (-x) = n := by
    intro x
    have h2 := two_mul_natCast_pentagonal_neg x
    constructor
    · intro hx
      have h3 : (2 : ℤ) * (pentagonal (-x) : ℤ) = 2 * n := by linarith [h2, hx]
      have h4 : ((pentagonal (-x) : ℕ) : ℤ) = (n : ℤ) := by linarith
      exact Nat.cast_injective h4
    · intro hx
      have h4 : ((pentagonal (-x) : ℕ) : ℤ) = (n : ℤ) := by rw [hx]
      linarith [h2, h4]
  by_cases h : ∃ k, pentagonal k = n
  · obtain ⟨k₀, hk₀⟩ := h
    have hLHS : coeff n (pentagonalSeries ℤ) = (Int.negOnePow k₀ : ℤ) := by
      rw [← hk₀]
      exact coeff_pentagonalSeries_pentagonal _ _
    rw [hLHS]
    have hsingle : ∀ x : ℤ, x ≠ -k₀ → hit n x = 0 := by
      intro x hx
      simp only [hit]
      apply ite_eq_right
      intro hcond
      apply hx
      have hmem : pentagonal (-x) = n := (key x).mp hcond
      have heq : -x = k₀ := pentagonal_injective (by rw [hmem, hk₀])
      linarith [heq]
    rw [finsum_eq_single _ _ hsingle]
    have hx0 : (-k₀) * (3 * (-k₀) + 1) = 2 * (n : ℤ) := by
      have hmem : pentagonal (-(-k₀)) = n := by simpa using hk₀
      exact (key _).mpr hmem
    simp only [hit, ite_eq_left hx0, Int.natAbs_neg]
    exact Int.coe_negOnePow ℤ k₀
  · have h' : n ∉ Set.range pentagonal := h
    rw [coeff_pentagonalSeries_eq_zero ℤ h']
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    simp only [hit]
    apply ite_eq_right
    intro hcond
    exact h ⟨-x, (key x).mp hcond⟩

private def degree (a b : ℕ) (m : ℤ) : ℤ :=
  a * (m * (m + 1) / 2) + b * (m * (m - 1) / 2)

private theorem twice_halves (m : ℤ) :
    2 * (m * (m + 1) / 2) = m * (m + 1) ∧
    2 * (m * (m - 1) / 2) = m * (m - 1) := by
  have h := Int.two_dvd_mul_add_one m
  have h' := Int.two_dvd_mul_add_one (m - 1)
  rw [sub_add_cancel, mul_comm (m - 1)] at h'
  exact ⟨Int.mul_ediv_cancel' h, Int.mul_ediv_cancel' h'⟩

private theorem twice_degree (a b : ℕ) (m : ℤ) :
    2 * degree a b m = a * (m * (m + 1)) + b * (m * (m - 1)) := by
  obtain ⟨h, h'⟩ := twice_halves m
  unfold degree
  linear_combination (a : ℤ) * h + (b : ℤ) * h'

private theorem sq_le_degree {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (m : ℤ) :
    m ^ 2 ≤ degree a b m := by
  have h₁ : 0 ≤ m * (m + 1) := by
    rcases le_or_gt 0 m with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h₂ : 0 ≤ m * (m - 1) := by
    rcases le_or_gt m 0 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
  nlinarith [twice_degree a b m, mul_nonneg (sub_nonneg.mpr ha') h₁,
    mul_nonneg (sub_nonneg.mpr hb') h₂]

private theorem coeff_theta (ε : ℤ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    coeff n (ramanujanThetaMonomial ε a b) =
      ∑ᶠ m : ℤ, if degree a b m = n then ε ^ (m.natAbs ^ 2) else 0 := by
  simp only [ramanujanThetaMonomial, coeff_mk]
  symm
  apply finsum_eq_finsetSum_of_support_subset
  intro m hm
  have he : degree a b m = n := by
    by_contra h
    exact hm (ite_eq_right h)
  simp only [Finset.mem_coe, Finset.mem_Icc]
  have h := sq_le_degree ha hb m
  constructor <;> nlinarith [sq_nonneg (m + 1), sq_nonneg (m - 1), he, h]

private theorem neg_one_pow_sq (x : ℕ) : (-1 : ℤ) ^ (x ^ 2) = (-1 : ℤ) ^ x := by
  have hem : Even (x ^ 2) ↔ Even x := by rw [Nat.even_pow]; simp
  by_cases h : Even (x ^ 2)
  · rw [h.neg_one_pow, (hem.mp h).neg_one_pow]
  · have ho1 : Odd (x ^ 2) := Nat.not_even_iff_odd.mp h
    have ho2 : Odd x := Nat.not_even_iff_odd.mp (fun hh ↦ h (hem.mpr hh))
    rw [ho1.neg_one_pow, ho2.neg_one_pow]

private theorem sign_split {p : ℕ} (hp_odd : Odd p) (m t : ℤ) :
    (-1 : ℤ) ^ (m * (p : ℤ) + t).natAbs =
      (-1 : ℤ) ^ t.natAbs * (-1 : ℤ) ^ (m.natAbs ^ 2) := by
  have hpz : Odd (p : ℤ) := (Int.odd_natCast p).mpr hp_odd
  have hem : Even (m.natAbs ^ 2) ↔ Even (m.natAbs) := by rw [Nat.even_pow]; simp
  have hom : Odd (m.natAbs ^ 2) ↔ Odd m := by
    rw [← Nat.not_even_iff_odd, ← Int.not_even_iff_odd, hem, Int.natAbs_even]
  obtain hm | hm := Int.even_or_odd m
  · obtain ht | ht := Int.even_or_odd t
    · have h1 : Even ((m * (p : ℤ) + t).natAbs) :=
          Int.natAbs_even.mpr ((hm.mul_right _).add ht)
      have h2 : Even (t.natAbs) := Int.natAbs_even.mpr ht
      have h3 : Even (m.natAbs ^ 2) := hem.mpr (Int.natAbs_even.mpr hm)
      rw [h1.neg_one_pow, h2.neg_one_pow, h3.neg_one_pow, mul_one]
    · have h1 : Odd ((m * (p : ℤ) + t).natAbs) :=
          Int.natAbs_odd.mpr ((hm.mul_right _).add_odd ht)
      have h2 : Odd (t.natAbs) := Int.natAbs_odd.mpr ht
      have h3 : Even (m.natAbs ^ 2) := hem.mpr (Int.natAbs_even.mpr hm)
      rw [h1.neg_one_pow, h2.neg_one_pow, h3.neg_one_pow, mul_one]
  · obtain ht | ht := Int.even_or_odd t
    · have h1 : Odd ((m * (p : ℤ) + t).natAbs) :=
          Int.natAbs_odd.mpr ((hm.mul hpz).add_even ht)
      have h2 : Even (t.natAbs) := Int.natAbs_even.mpr ht
      have h3 : Odd (m.natAbs ^ 2) := hom.mpr hm
      rw [h1.neg_one_pow, h2.neg_one_pow, h3.neg_one_pow, one_mul]
    · have h1 : Even ((m * (p : ℤ) + t).natAbs) :=
          Int.natAbs_even.mpr ((hm.mul hpz).add_odd ht)
      have h2 : Odd (t.natAbs) := Int.natAbs_odd.mpr ht
      have h3 : Odd (m.natAbs ^ 2) := hom.mpr hm
      rw [h1.neg_one_pow, h2.neg_one_pow, h3.neg_one_pow]
      norm_num

private theorem coeff_shift {a b s : ℕ} (ha : 0 < a) (hb : 0 < b) (εt : ℤ) (n : ℕ)
    (j : ℤ → ℤ)
    (hexp : ∀ m, 2 * ((s : ℤ) + degree a b m) = j m * (3 * j m + 1))
    (hsign : ∀ m, (-1 : ℤ) ^ (j m).natAbs = εt * (-1 : ℤ) ^ (m.natAbs ^ 2)) :
    coeff n (C εt * (X ^ s * ramanujanThetaMonomial (-1) a b)) =
      ∑ᶠ m, hit n (j m) := by
  rw [coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hs
  · rw [coeff_theta (-1) ha hb, mul_finsum]
    apply finsum_congr
    intro m
    have hsub : ((n - s : ℕ) : ℤ) = (n : ℤ) - s := Int.natCast_sub hs
    have hcond : (degree a b m = ((n - s : ℕ) : ℤ)) ↔
        (j m * (3 * j m + 1) = 2 * (n : ℤ)) := by
      rw [hsub]
      constructor <;> intro h' <;> linarith [hexp m, h']
    simp only [hcond]
    by_cases hc : j m * (3 * j m + 1) = 2 * (n : ℤ) <;> simp [hc, hsign m, hit]
  · rw [mul_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro m
    simp only [hit]
    apply ite_eq_right
    intro hcond
    have hdeg := sq_le_degree ha hb m
    have hn : n < s := not_le.mp hs
    nlinarith [hexp m, hcond, hdeg, sq_nonneg (m : ℤ), hn]

private def symmEquiv (p : ℕ) (H : ℤ) (hp : 0 < (p : ℤ)) (hH : (p : ℤ) = 2 * H + 1) :
    ↥(Finset.Icc (-H) H) × ℤ ≃ ℤ where
  toFun x := x.2 * (p : ℤ) + (x.1 : ℤ)
  invFun j :=
    (⟨(j + H) % (p : ℤ) - H, by
      have hp0 : (p : ℤ) ≠ 0 := ne_of_gt hp
      have hr0 : 0 ≤ (j + H) % (p : ℤ) := Int.emod_nonneg _ hp0
      have hr1 : (j + H) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp
      rw [Finset.mem_Icc]
      constructor <;> linarith [hH]⟩, (j + H) / (p : ℤ))
  left_inv x := by
    obtain ⟨⟨t, ht⟩, m⟩ := x
    rw [Finset.mem_Icc] at ht
    obtain ⟨ht1, ht2⟩ := ht
    have hp0 : (p : ℤ) ≠ 0 := ne_of_gt hp
    have hs0 : (0 : ℤ) ≤ t + H := by linarith
    have hs1 : t + H < (p : ℤ) := by linarith [hH]
    have hq : (m * (p : ℤ) + t + H) / (p : ℤ) = m := by
      have h1 : m * (p : ℤ) + t + H = (t + H) + m * (p : ℤ) := by ring
      rw [h1, Int.add_mul_ediv_right _ _ hp0]
      have h2 : (t + H) / (p : ℤ) = 0 := by
        have h3 := Int.emod_add_mul_ediv (t + H) (p : ℤ)
        rw [Int.emod_eq_of_lt hs0 hs1] at h3
        have h4 : (p : ℤ) * ((t + H) / (p : ℤ)) = 0 := by linarith [h3]
        exact (mul_eq_zero.mp h4).resolve_left hp0
      rw [h2, zero_add]
    have hr : (m * (p : ℤ) + t + H) % (p : ℤ) = t + H := by
      have h1 : m * (p : ℤ) + t + H = (t + H) + m * (p : ℤ) := by ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hs0 hs1]
    refine Prod.ext (Subtype.ext ?_) hq
    change (m * (p : ℤ) + t + H) % (p : ℤ) - H = t
    rw [hr]
    ring
  right_inv j := by
    change ((j + H) / (p : ℤ)) * (p : ℤ) + ((j + H) % (p : ℤ) - H) = j
    have h := Int.emod_add_mul_ediv (j + H) (p : ℤ)
    linarith [h]

private theorem decomp (p : ℕ) (H : ℤ) (hp : 0 < (p : ℤ)) (hH : (p : ℤ) = 2 * H + 1)
    (f : ℤ → ℤ) (hf : HasFiniteSupport f) :
    ∑ᶠ j, f j = ∑ t ∈ Finset.Icc (-H) H, ∑ᶠ m, f (m * (p : ℤ) + t) := by
  let e := symmEquiv p H hp hH
  have hfin : HasFiniteSupport (fun x : ↥(Finset.Icc (-H) H) × ℤ ↦ f (e x)) :=
    hf.fun_comp_of_injective e.injective
  calc ∑ᶠ j, f j = ∑ᶠ x : ↥(Finset.Icc (-H) H) × ℤ, f (e x) := (finsum_comp_equiv e).symm
    _ = ∑ᶠ t : ↥(Finset.Icc (-H) H), ∑ᶠ m : ℤ, f (m * (p : ℤ) + (t : ℤ)) :=
        finsum_curry _ hfin
    _ = ∑ t ∈ Finset.Icc (-H) H, ∑ᶠ m, f (m * (p : ℤ) + t) := by
        rw [finsum_eq_sum_of_fintype,
          ← Finset.sum_attach _ (fun t : ℤ ↦ ∑ᶠ m, f (m * (p : ℤ) + t)),
          Finset.attach_eq_univ]

private theorem coeff_class {p : ℕ} (hp_odd : Odd p) {H : ℤ} (hH : (p : ℤ) = 2 * H + 1)
    {t : ℤ} (ht : t ∈ Finset.Icc (-H) H) (n : ℕ) :
    coeff n (((-1 : ℤ⟦X⟧) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
      ramanujanThetaMonomial (-1) ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat
        ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat)) =
      ∑ᶠ m, hit n (m * (p : ℤ) + t) := by
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  set sN : ℕ := ((3 * t ^ 2 + t) / 2).toNat with hsN
  set AN : ℕ := ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat with hAN
  set BN : ℕ := ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat with hBN
  have h0p : 0 < p := by obtain ⟨k, hk⟩ := hp_odd; omega
  have hp0 : (0 : ℤ) ≤ (p : ℤ) := by positivity
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
  have hlo : -(3 * (p : ℤ) - 4) ≤ 6 * t + 1 ∧ 6 * t + 1 ≤ 3 * (p : ℤ) - 2 := by
    constructor <;> linarith [ht1, ht2, hH]
  have hdiv_s : (2 : ℤ) ∣ 3 * t ^ 2 + t := by
    have h1 := Int.two_dvd_mul_add_one t
    have heq : 3 * t ^ 2 + t = 2 * t ^ 2 + t * (t + 1) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right 2 _) h1
  have hnn_s : (0 : ℤ) ≤ 3 * t ^ 2 + t := by
    have heq : 3 * t ^ 2 + t = t * (3 * t + 1) := by ring
    rw [heq]
    by_cases ht0 : (0 : ℤ) ≤ t
    · exact mul_nonneg ht0 (by linarith)
    · have ht0' : t < 0 := not_le.mp ht0
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt ht0') (by linarith)
  have hpo : Odd ((p : ℤ) ^ 2) := ((Int.odd_natCast p).mpr hp_odd).pow
  have ho1 : Odd (3 * (p : ℤ) ^ 2) := Odd.mul (⟨1, rfl⟩ : Odd (3 : ℤ)) hpo
  have ho2 : Odd ((6 * t + 1) * (p : ℤ)) :=
    Odd.mul ((⟨3 * t, by ring⟩ : Odd (6 * t + 1))) ((Int.odd_natCast p).mpr hp_odd)
  have hdiv_X : (2 : ℤ) ∣ 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p :=
    even_iff_two_dvd.mp (ho1.add_odd ho2)
  have hdiv_Y : (2 : ℤ) ∣ 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p :=
    even_iff_two_dvd.mp (ho1.sub_odd ho2)
  have hnn_X : (0 : ℤ) ≤ 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p := by
    have hle := mul_le_mul_of_nonneg_right hlo.1 hp0
    linarith [hle]
  have hnn_Y : (0 : ℤ) ≤ 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p := by
    have hle := mul_le_mul_of_nonneg_right hlo.2 hp0
    linarith [hle]
  have hs_to : (sN : ℤ) = (3 * t ^ 2 + t) / 2 :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hnn_s (by norm_num))
  have hA_to : (AN : ℤ) = (3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2 :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hnn_X (by norm_num))
  have hB_to : (BN : ℤ) = (3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2 :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hnn_Y (by norm_num))
  have hs2 : 2 * (sN : ℤ) = 3 * t ^ 2 + t := by
    rw [hs_to]; exact Int.mul_ediv_cancel' hdiv_s
  have hA2 : 2 * (AN : ℤ) = 3 * (p : ℤ) ^ 2 + (6 * t + 1) * p := by
    rw [hA_to]; exact Int.mul_ediv_cancel' hdiv_X
  have hB2 : 2 * (BN : ℤ) = 3 * (p : ℤ) ^ 2 - (6 * t + 1) * p := by
    rw [hB_to]; exact Int.mul_ediv_cancel' hdiv_Y
  have hABp : (AN : ℤ) + (BN : ℤ) = 3 * (p : ℤ) ^ 2 := by linarith [hA2, hB2]
  have hABm : (AN : ℤ) - (BN : ℤ) = (6 * t + 1) * p := by linarith [hA2, hB2]
  have ha : 0 < AN := by
    have hle := mul_le_mul_of_nonneg_right hlo.1 hp0
    have h1 : (1 : ℤ) ≤ (AN : ℤ) := by linarith [hA2, hle, hp1]
    have hpos : (0 : ℤ) < (AN : ℤ) := by linarith [h1]
    exact Nat.cast_pos.mp hpos
  have hb : 0 < BN := by
    have hle := mul_le_mul_of_nonneg_right hlo.2 hp0
    have h1 : (1 : ℤ) ≤ (BN : ℤ) := by linarith [hB2, hle, hp1]
    have hpos : (0 : ℤ) < (BN : ℤ) := by linarith [h1]
    exact Nat.cast_pos.mp hpos
  have hC : ((-1 : ℤ⟦X⟧) ^ t.natAbs) = C ((-1 : ℤ) ^ t.natAbs) := by simp
  rw [hC, mul_assoc]
  refine coeff_shift ha hb ((-1 : ℤ) ^ t.natAbs) n (fun m ↦ m * (p : ℤ) + t) ?_ ?_
  · intro m
    have e1 := twice_degree AN BN m
    linear_combination e1 + hs2 + (m ^ 2) * hABp + m * hABm
  · intro m
    exact sign_split hp_odd m t

private theorem theta_sym (ε : ℤ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ramanujanThetaMonomial ε a b = ramanujanThetaMonomial ε b a := by
  apply PowerSeries.ext
  intro n
  rw [coeff_theta ε ha hb, coeff_theta ε hb ha]
  conv_lhs => rw [← finsum_comp_equiv (Equiv.neg ℤ)]
  apply finsum_congr
  intro m
  have e1 : (-m) * (-m + 1) = m * (m - 1) := by ring
  have e2 : (-m) * (-m - 1) = m * (m + 1) := by ring
  have hdeg : degree a b (-m) = degree b a m := by
    simp only [degree, e1, e2]
    exact add_comm _ _
  change (if degree a b (-m) = (n : ℤ) then ε ^ ((-m).natAbs ^ 2) else 0) =
    (if degree b a m = (n : ℤ) then ε ^ (m.natAbs ^ 2) else 0)
  rw [hdeg, Int.natAbs_neg]

private theorem theta_two_one_base :
    ramanujanThetaMonomial (-1) 2 1 = pentagonalSeries ℤ := by
  apply PowerSeries.ext
  intro n
  rw [coeff_theta (-1) (by norm_num) (by norm_num), coeff_pentagonal]
  apply finsum_congr
  intro m
  have h2 : 2 * degree 2 1 m = m * (3 * m + 1) := by
    have e1 := twice_degree 2 1 m
    linear_combination e1
  have hcond : (degree 2 1 m = (n : ℤ)) ↔ (m * (3 * m + 1) = 2 * (n : ℤ)) := by
    constructor <;> intro h' <;> linarith [h2, h']
  simp only [hcond]
  by_cases hc : m * (3 * m + 1) = 2 * (n : ℤ) <;> simp [hc, neg_one_pow_sq, hit]

private theorem theta_scale {k : ℕ} (hk : k ≠ 0) :
    ramanujanThetaMonomial (-1) (2 * k) k =
      expand k hk (ramanujanThetaMonomial (-1) 2 1) := by
  apply PowerSeries.ext
  intro n
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have h2k : 0 < 2 * k := by omega
  rw [coeff_theta (-1) h2k hk0, coeff_expand]
  have hdeg : ∀ m : ℤ, degree (2 * k) k m = (k : ℤ) * degree 2 1 m := by
    intro m
    simp only [degree, Nat.cast_mul, Nat.cast_ofNat]
    ring
  by_cases hdiv : k ∣ n
  · rw [ite_eq_left hdiv, coeff_theta (-1) (by norm_num) (by norm_num)]
    obtain ⟨q, hq⟩ := hdiv
    have hnk : n / k = q := by rw [hq]; exact Nat.mul_div_cancel_left q hk0
    rw [hnk]
    apply finsum_congr
    intro m
    have hcond : (degree (2 * k) k m = (n : ℤ)) ↔
        (degree 2 1 m = ((q : ℕ) : ℤ)) := by
      rw [hdeg m, hq]
      push_cast
      constructor
      · intro h'
        exact mul_left_cancel₀ (show (k : ℤ) ≠ 0 by exact_mod_cast hk) h'
      · intro h'
        rw [h']
    simp only [hcond]
  · rw [ite_eq_right hdiv]
    apply finsum_eq_zero_of_forall_eq_zero
    intro m
    apply ite_eq_right
    intro hcond'
    have hdvd : k ∣ n := by
      rw [← Int.ofNat_dvd, ← hcond', hdeg m]
      exact dvd_mul_right _ _
    exact hdiv hdvd

private theorem theta_two_one_eq_euler {k : ℕ} (hk : k ≠ 0) :
    ramanujanThetaMonomial (-1) (2 * k) k = qEulerProduct k := by
  rw [theta_scale hk, theta_two_one_base, qEulerProduct_eq_expand k hk]

private theorem central_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    (6 * c + 1) ^ 2 = (p : ℤ) ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h3 : ¬ 3 ∣ p := by
    intro h
    obtain h1 | h1 := hp.eq_one_or_self_of_dvd 3 h
    · omega
    · omega
  rw [hc]
  by_cases h6 : p % 6 = 1
  · rw [ite_eq_left h6]
    have h6dvd : 6 ∣ p - 1 := by omega
    have h6z : (6 : ℤ) ∣ (p : ℤ) - 1 := by
      obtain ⟨q, hq⟩ := h6dvd
      have h1p : 1 ≤ p := by omega
      have hcast : (p : ℤ) - 1 = 6 * (q : ℤ) := by
        have hqz : (((p - 1 : ℕ)) : ℤ) = 6 * (q : ℤ) := by exact_mod_cast hq
        simpa [Nat.cast_sub h1p] using hqz
      exact ⟨q, hcast⟩
    have h61 : 6 * (((p : ℤ) - 1) / 6) = (p : ℤ) - 1 := Int.mul_ediv_cancel' h6z
    have h6c : 6 * (((p : ℤ) - 1) / 6) + 1 = (p : ℤ) := by linarith [h61]
    rw [h6c]
  · rw [ite_eq_right h6]
    have h65 : p % 6 = 5 := by
      have h2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      have h3' : p % 3 ≠ 0 := fun h0 ↦ h3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    have h6dvd : 6 ∣ p + 1 := by omega
    have h6z : (6 : ℤ) ∣ -(p : ℤ) - 1 := by
      have h1 : (6 : ℤ) ∣ (p : ℤ) + 1 := by exact_mod_cast h6dvd
      have h2 := dvd_neg.mpr h1
      have heq : -(p : ℤ) - 1 = -((p : ℤ) + 1) := by ring
      rwa [heq]
    have h61 : 6 * ((-(p : ℤ) - 1) / 6) = -(p : ℤ) - 1 := Int.mul_ediv_cancel' h6z
    have h6c : 6 * ((-(p : ℤ) - 1) / 6) + 1 = -(p : ℤ) := by linarith [h61]
    rw [h6c]
    ring

private theorem central_offset {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    ((3 * c ^ 2 + c) / 2).toNat = (p ^ 2 - 1) / 24 := by
  have hsq := central_sq hp hp5 c hc
  have hdiv_s : (2 : ℤ) ∣ 3 * c ^ 2 + c := by
    have h1 := Int.two_dvd_mul_add_one c
    have heq : 3 * c ^ 2 + c = 2 * c ^ 2 + c * (c + 1) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right 2 _) h1
  have hnn_s : (0 : ℤ) ≤ 3 * c ^ 2 + c := by
    have heq : 3 * c ^ 2 + c = c * (3 * c + 1) := by ring
    rw [heq]
    by_cases ht0 : (0 : ℤ) ≤ c
    · exact mul_nonneg ht0 (by linarith)
    · have ht0' : c < 0 := not_le.mp ht0
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt ht0') (by linarith)
  have h24 : (24 : ℤ) * ((3 * c ^ 2 + c) / 2) = (p : ℤ) ^ 2 - 1 := by
    have h2 : 2 * ((3 * c ^ 2 + c) / 2) = 3 * c ^ 2 + c := Int.mul_ediv_cancel' hdiv_s
    linear_combination 12 * h2 + hsq
  have hs0 : (0 : ℤ) ≤ (3 * c ^ 2 + c) / 2 := Int.ediv_nonneg hnn_s (by norm_num)
  have hP : (((p ^ 2 - 1 : ℕ)) : ℤ) = (p : ℤ) ^ 2 - 1 := by
    have h1 : 1 ≤ p ^ 2 := by nlinarith [hp5]
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  have hs_to : (((((3 * c ^ 2 + c) / 2).toNat : ℕ)) : ℤ) = (3 * c ^ 2 + c) / 2 :=
    Int.toNat_of_nonneg hs0
  have hcast : ((24 * ((3 * c ^ 2 + c) / 2).toNat : ℕ) : ℤ) = ((p ^ 2 - 1 : ℕ) : ℤ) := by
    push_cast
    linarith [h24, hs_to, hP]
  have hnat : 24 * ((3 * c ^ 2 + c) / 2).toNat = p ^ 2 - 1 := Nat.cast_injective hcast
  omega

private theorem central_theta {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    ramanujanThetaMonomial (-1) ((3 * (p : ℤ) ^ 2 + (6 * c + 1) * p) / 2).toNat
      ((3 * (p : ℤ) ^ 2 - (6 * c + 1) * p) / 2).toNat = qEulerProduct (p ^ 2) := by
  have hsq := central_sq hp hp5 c hc
  have h0p : 0 < p := by omega
  have hpos1 : 0 < p ^ 2 := by positivity
  have hpos2 : 0 < 2 * p ^ 2 := by positivity
  have hk0 : p ^ 2 ≠ 0 := by positivity
  have hcases : 6 * c + 1 = (p : ℤ) ∨ 6 * c + 1 = -(p : ℤ) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  obtain hσ | hσ := hcases
  · have hA : ((3 * (p : ℤ) ^ 2 + (6 * c + 1) * p) / 2).toNat = 2 * p ^ 2 := by
      have e1 : (3 * (p : ℤ) ^ 2 + (6 * c + 1) * p) / 2 = 2 * (p : ℤ) ^ 2 := by
        rw [hσ]
        exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring)
      have ecast : (2 : ℤ) * (p : ℤ) ^ 2 = ((2 * p ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, ecast, Int.toNat_natCast]
    have hB : ((3 * (p : ℤ) ^ 2 - (6 * c + 1) * p) / 2).toNat = p ^ 2 := by
      have e1 : (3 * (p : ℤ) ^ 2 - (6 * c + 1) * p) / 2 = (p : ℤ) ^ 2 := by
        rw [hσ]
        exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring)
      have ecast : (p : ℤ) ^ 2 = (((p ^ 2 : ℕ)) : ℤ) := by push_cast; ring
      rw [e1, ecast, Int.toNat_natCast]
    rw [hA, hB]
    exact theta_two_one_eq_euler hk0
  · have hA : ((3 * (p : ℤ) ^ 2 + (6 * c + 1) * p) / 2).toNat = p ^ 2 := by
      have e1 : (3 * (p : ℤ) ^ 2 + (6 * c + 1) * p) / 2 = (p : ℤ) ^ 2 := by
        rw [hσ]
        exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring)
      have ecast : (p : ℤ) ^ 2 = (((p ^ 2 : ℕ)) : ℤ) := by push_cast; ring
      rw [e1, ecast, Int.toNat_natCast]
    have hB : ((3 * (p : ℤ) ^ 2 - (6 * c + 1) * p) / 2).toNat = 2 * p ^ 2 := by
      have e1 : (3 * (p : ℤ) ^ 2 - (6 * c + 1) * p) / 2 = 2 * (p : ℤ) ^ 2 := by
        rw [hσ]
        exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by ring)
      have ecast : (2 : ℤ) * (p : ℤ) ^ 2 = ((2 * p ^ 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, ecast, Int.toNat_natCast]
    rw [hA, hB, theta_sym (-1) _ _ hpos1 hpos2]
    exact theta_two_one_eq_euler hk0

private theorem offset_ne {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {H : ℤ} (hH : (p : ℤ) = 2 * H + 1)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6)
    {t : ℤ} (ht : t ∈ Finset.Icc (-H) H) (htc : t ≠ c) :
    ¬ (3 * t ^ 2 + t) / 2 ≡ ((p : ℤ) ^ 2 - 1) / 24 [ZMOD p] := by
  intro hcon
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, ht2⟩ := ht
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h0p : 0 < p := by omega
  have h8 : 8 ∣ p ^ 2 - 1 := Nat.eight_dvd_sq_sub_one_of_odd hp_odd
  have h3dvd : 3 ∣ p ^ 2 - 1 := by
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have h3 : ¬ 3 ∣ p := by
        intro h
        obtain h1 | h1 := hp.eq_one_or_self_of_dvd 3 h
        · omega
        · omega
      omega
    have hpow : (p % 3) ^ 2 % 3 = 1 := by
      rcases hmod with h1 | h1 <;> rw [h1] <;> decide
    have hpm : p ^ 2 % 3 = (p % 3) ^ 2 % 3 := Nat.pow_mod p 2 3
    omega
  have h24 : 24 ∣ p ^ 2 - 1 := by
    have hcop : Nat.Coprime 8 3 := by decide
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h8 h3dvd
    have h83 : (8 * 3 : ℕ) = 24 := by decide
    rw [← h83]
    exact h
  have h24z : (24 : ℤ) ∣ (p : ℤ) ^ 2 - 1 := by
    obtain ⟨w, hw⟩ := h24
    refine ⟨(w : ℤ), ?_⟩
    have h1 : 1 ≤ p ^ 2 := by nlinarith [hp5]
    have hcast : (((p ^ 2 - 1 : ℕ)) : ℤ) = 24 * (w : ℤ) := by exact_mod_cast hw
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  have hdvd := Int.modEq_iff_dvd.mp hcon
  have hmul : (p : ℤ) ∣ 24 * (((p : ℤ) ^ 2 - 1) / 24 - (3 * t ^ 2 + t) / 2) :=
    dvd_mul_of_dvd_right hdvd 24
  have hdiv_s : (2 : ℤ) ∣ 3 * t ^ 2 + t := by
    have h1 := Int.two_dvd_mul_add_one t
    have heq : 3 * t ^ 2 + t = 2 * t ^ 2 + t * (t + 1) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right 2 _) h1
  have h2s : 2 * ((3 * t ^ 2 + t) / 2) = 3 * t ^ 2 + t := Int.mul_ediv_cancel' hdiv_s
  have h24p : 24 * (((p : ℤ) ^ 2 - 1) / 24) = (p : ℤ) ^ 2 - 1 :=
    Int.mul_ediv_cancel' h24z
  have hval : 24 * (((p : ℤ) ^ 2 - 1) / 24 - (3 * t ^ 2 + t) / 2) =
      ((p : ℤ) ^ 2 - 1) - 12 * (3 * t ^ 2 + t) := by
    linear_combination h24p - 12 * h2s
  rw [hval] at hmul
  have hsq : ((p : ℤ) ^ 2 - 1) - 12 * (3 * t ^ 2 + t) = (p : ℤ) ^ 2 - (6 * t + 1) ^ 2 := by
    ring
  rw [hsq] at hmul
  have hsqdvd : (p : ℤ) ∣ (6 * t + 1) ^ 2 := by
    have hpp : (p : ℤ) ∣ (p : ℤ) ^ 2 := dvd_pow_self _ (by norm_num)
    have h := dvd_sub hpp hmul
    have heq : (p : ℤ) ^ 2 - ((p : ℤ) ^ 2 - (6 * t + 1) ^ 2) = (6 * t + 1) ^ 2 := by ring
    rwa [heq] at h
  have hdvd1 : (p : ℤ) ∣ 6 * t + 1 := by
    have h1 : p ∣ (6 * t + 1).natAbs ^ 2 := by
      have h2 := Int.natAbs_dvd_natAbs.mpr hsqdvd
      rwa [Int.natAbs_natCast, pow_two, Int.natAbs_mul, ← pow_two] at h2
    have h2 := hp.dvd_of_dvd_pow h1
    exact Int.natCast_dvd.mpr h2
  obtain ⟨k, hk⟩ := hdvd1
  have hbound : |6 * t + 1| < 3 * (p : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [ht1, ht2, hH]
  have hkbound : |k| < 3 := by
    by_contra hcon'
    have h3le : (3 : ℤ) ≤ |k| := le_of_not_gt hcon'
    have hp0' : (0 : ℤ) ≤ (p : ℤ) := by positivity
    have hle : (p : ℤ) * 3 ≤ (p : ℤ) * |k| := mul_le_mul_of_nonneg_left h3le hp0'
    have hp0'' : (0 : ℤ) < (p : ℤ) := by exact_mod_cast h0p
    have habs : |6 * t + 1| = (p : ℤ) * |k| := by rw [hk, abs_mul, abs_of_pos hp0'']
    have hlt : (p : ℤ) * |k| < 3 * (p : ℤ) := by linarith [hbound, habs]
    linarith [hle, hlt]
  have hodd61 : Odd (6 * t + 1) := ⟨3 * t, by ring⟩
  have hoddk : Odd k := by
    rw [hk] at hodd61
    by_contra hcon'
    have hcases := Int.even_or_odd k
    have heven : Even k := by tauto
    have hev : Even ((p : ℤ) * k) := heven.mul_left _
    exact (Int.not_even_iff_odd.mpr hodd61) hev
  have hk1 : k = 1 ∨ k = -1 := by
    obtain ⟨j, hj⟩ := hoddk
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hkbound
    omega
  rcases hk1 with hk1 | hk1
  · have h6t : 6 * t + 1 = (p : ℤ) := by rw [hk, hk1, mul_one]
    have ht0 : 0 ≤ t := by omega
    have hp_eq : p = 6 * t.toNat + 1 := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      rw [Int.toNat_of_nonneg ht0]
      linarith [h6t]
    have h6mod : p % 6 = 1 := by omega
    have hct : c = t := by
      rw [hc, ite_eq_left h6mod]
      exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by linarith [h6t])
    exact htc hct.symm
  · have h6t : 6 * t + 1 = -(p : ℤ) := by rw [hk, hk1]; ring
    have ht0 : t + 1 ≤ 0 := by omega
    have hp_eq : p = 6 * (-t - 1).toNat + 5 := by
      apply Nat.cast_injective (R := ℤ)
      push_cast
      have h1 : ((-t - 1).toNat : ℤ) = -t - 1 := Int.toNat_of_nonneg (by omega)
      rw [h1]
      linarith [h6t]
    have h6mod : p % 6 = 5 := by omega
    have h6ne : ¬ p % 6 = 1 := by omega
    have hct : c = t := by
      rw [hc, ite_eq_right h6ne]
      exact Int.ediv_eq_of_eq_mul_left (by norm_num) (by linarith [h6t])
    exact htc hct.symm

private theorem main {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : ℤ) (hc : c = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6) :
    qEulerProduct 1 =
        ∑ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase c,
          (-1) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
            ramanujanThetaMonomial (-1) ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat
              ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat +
          (-1) ^ c.natAbs * X ^ ((p ^ 2 - 1) / 24) * qEulerProduct (p ^ 2) ∧
      ∀ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase c,
        ¬ (3 * t ^ 2 + t) / 2 ≡ ((p : ℤ) ^ 2 - 1) / 24 [ZMOD p] := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h0p : 0 < p := by omega
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast h0p
  set H : ℤ := ((p : ℤ) - 1) / 2 with hHdef
  have hH : (p : ℤ) = 2 * H + 1 := by
    have h2dvd : (2 : ℤ) ∣ (p : ℤ) - 1 := by
      obtain ⟨k, hk⟩ := hp_odd
      have hkp : (p : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      exact ⟨(k : ℤ), by linarith [hkp]⟩
    have h2H : 2 * (((p : ℤ) - 1) / 2) = (p : ℤ) - 1 := Int.mul_ediv_cancel' h2dvd
    rw [hHdef]
    linarith [h2H]
  have hcmem : c ∈ Finset.Icc (-H) H := by
    rw [hc, Finset.mem_Icc]
    by_cases h6 : p % 6 = 1
    · simp only [ite_eq_left h6]
      omega
    · simp only [ite_eq_right h6]
      omega
  constructor
  · apply PowerSeries.ext
    intro n
    rw [qEulerProduct_one, coeff_pentagonal, map_add, map_sum]
    have hdecomp := decomp p H hp0 hH (hit n) (hit_finite n)
    rw [hdecomp]
    have hcentral : coeff n ((-1 : ℤ⟦X⟧) ^ c.natAbs * X ^ ((p ^ 2 - 1) / 24) *
        qEulerProduct (p ^ 2)) = ∑ᶠ m, hit n (m * (p : ℤ) + c) := by
      rw [← central_offset hp hp5 c hc, ← central_theta hp hp5 c hc]
      exact coeff_class hp_odd hH hcmem n
    have herase := Finset.add_sum_erase (Finset.Icc (-H) H)
      (fun t ↦ ∑ᶠ m, hit n (m * (p : ℤ) + t)) hcmem
    rw [← herase]
    have hsum : (∑ t ∈ (Finset.Icc (-H) H).erase c, ∑ᶠ m, hit n (m * (p : ℤ) + t)) =
        (∑ t ∈ (Finset.Icc (-H) H).erase c,
          coeff n ((-1 : ℤ⟦X⟧) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
            ramanujanThetaMonomial (-1)
              ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat
              ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat)) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (coeff_class hp_odd hH (Finset.mem_of_mem_erase ht) n).symm
    rw [hsum, ← hcentral]
    exact add_comm _ _
  · intro t ht
    rw [Finset.mem_erase] at ht
    exact offset_ne hp hp5 hH c hc ht.2 ht.1

end eulerProduct_p_dissection

open eulerProduct_p_dissection in
/-- **The $p$-dissection of $f_1$.** Let $p \ge 5$ be a prime, let
$f_k = \prod_{m \ge 1} (1 - q^{km})$ for $k \ge 1$, and let
$f(a, b) = \sum_{m \in \mathbb{Z}} a^{m(m+1)/2} b^{m(m-1)/2}$ be Ramanujan's general theta
function. Put $c = (p-1)/6$ if $p \equiv 1 \pmod 6$ and $c = (-p-1)/6$ otherwise. Then, as
integer power series,
$$
f_1 = \sum_{t=-(p-1)/2,\ t \ne c}^{(p-1)/2} (-1)^t q^{(3t^2+t)/2}
f\bigl(-q^{(3p^2+(6t+1)p)/2}, -q^{(3p^2-(6t+1)p)/2}\bigr) +
(-1)^c q^{(p^2-1)/24} f_{p^2}.
$$
Moreover, $(3t^2 + t)/2 \not\equiv (p^2 - 1)/24 \pmod p$ for every integer $t$ with
$-(p-1)/2 \le t \le (p-1)/2$ and $t \ne c$.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Lemma 2 (`integers-2025-A72-lem-2`). -/
public theorem eulerProduct_p_dissection (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    let c : ℤ := if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6
    𝔣 1 =
        ∑ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase c,
          (-1) ^ t.natAbs * X ^ ((3 * t ^ 2 + t) / 2).toNat *
            ramanujanThetaMonomial (-1) ((3 * (p : ℤ) ^ 2 + (6 * t + 1) * p) / 2).toNat
              ((3 * (p : ℤ) ^ 2 - (6 * t + 1) * p) / 2).toNat +
          (-1) ^ c.natAbs * X ^ ((p ^ 2 - 1) / 24) * 𝔣 (p ^ 2) ∧
      ∀ t ∈ (Finset.Icc (-(((p : ℤ) - 1) / 2)) (((p : ℤ) - 1) / 2)).erase c,
        ¬ (3 * t ^ 2 + t) / 2 ≡ ((p : ℤ) ^ 2 - 1) / 24 [ZMOD p]
    := by
  intro c
  exact main hp hp5 c rfl

end

end MetaMathlibExt
