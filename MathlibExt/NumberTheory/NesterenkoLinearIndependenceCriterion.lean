/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.BigOperators.Field
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Nesterenko's linear-independence criterion

For `s ≥ 1`, a family `θ : Fin s → ℝ`, and `0 < α < 1 < β`, suppose integer linear
forms have coordinatewise coefficient-root limsup at most `β` in `EReal`, including
infinite limits, and evaluated-form roots converging to `α` in `ℝ`. The coefficients
`p n j` belong to the form numbered `n + 1`, with root exponent `1 / (n + 1)`.
The criterion bounds the rational dimension of the span of `Set.range θ` below by
`1 - Real.log α / Real.log β`, using natural logarithms.

## Main results

* `MetaMathlibExt.nesterenko_linear_independence_criterion` gives the bound
  `1 - Real.log α / Real.log β` for the rational span dimension.

The private proof lemmas are `MetaMathlibExt.eventually_coefficient_bound` and
`MetaMathlibExt.eventually_form_bounds` for the exponential bounds,
`MetaMathlibExt.rational_coordinates` for clearing denominators,
`MetaMathlibExt.exists_exponential_parameters` for choosing strict bounds,
`MetaMathlibExt.first_crossing_lower_bound` for selecting a form,
`MetaMathlibExt.integer_approximation_bound` for its integer approximation, and
`MetaMathlibExt.normalized_forms_contradiction` for the simultaneous approximation argument.

## References

Sources: Yu. V. Nesterenko, "On the linear independence of numbers",
Vestnik Moskovskogo Universiteta, Seriya I, Matematika, Mekhanika (1985), no. 1,
pp. 46–49; Moscow University Mathematics Bulletin 40 (1985), no. 1, pp. 69–74.
K. Ball and T. Rivoal, "Irrationalité d'une infinité de valeurs de la fonction zêta
aux entiers impairs", Inventiones Mathematicae 146 (2001), pp. 193–207, Proposition 1,
https://doi.org/10.1007/s002220100168.
S. Fischler, "Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)",
Séminaire Bourbaki 910 (2002–2003), Astérisque 294 (2004), pp. 27–62, Théorème 6,
https://arxiv.org/abs/math/0303066v1.
-/

@[expose] public section

namespace MetaMathlibExt

private theorem first_crossing_lower_bound
    (u : ℕ → ℝ) (a b c₀ c₁ c q : ℝ) (N n : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hb : 0 < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hc : 0 ≤ c) (hq : 1 ≤ q) (hNn : N ≤ n)
    (hlower : ∀ m, N ≤ m → c₀ * a ^ m ≤ u m)
    (hupper : ∀ m, N ≤ m → u m ≤ c₁ * b ^ m)
    (hcN : c ≤ c₀ * a ^ N) (hcb : c ≤ c₀ * b / (2 * c₁))
    (hn : q * u n ≤ 1 / 2) :
    ∃ m, N ≤ m ∧ m ≤ n ∧ q * u m ≤ 1 / 2 ∧ c * (a / b) ^ n ≤ q * u m := by
  classical
  have hex : ∃ m, N ≤ m ∧ q * u m ≤ 1 / 2 := ⟨n, hNn, hn⟩
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hmn : m ≤ n := Nat.find_min' hex ⟨hNn, hn⟩
  have hγpos : 0 ≤ a / b := (div_pos ha hb).le
  have hγone : a / b ≤ 1 := (div_le_one hb).mpr hab
  have hγpow : (a / b) ^ n ≤ (a / b) ^ m :=
    pow_le_pow_of_le_one hγpos hγone hmn
  refine ⟨m, hm.1, hmn, hm.2, ?_⟩
  have hbase : c * (a / b) ^ m ≤ q * u m := by
    by_cases hmN : m = N
    · have hpow : (a / b) ^ m ≤ 1 := pow_le_one₀ hγpos hγone
      calc
        c * (a / b) ^ m ≤ c * 1 := mul_le_mul_of_nonneg_left hpow hc
        _ = c := mul_one _
        _ ≤ c₀ * a ^ N := hcN
        _ ≤ u N := hlower N le_rfl
        _ ≤ q * u N := le_mul_of_one_le_left
          ((mul_nonneg hc₀.le (pow_nonneg ha.le _)).trans (hlower N le_rfl)) hq
        _ = q * u m := by rw [hmN]
    · have hprevN : N ≤ m - 1 := by omega
      have hprev : 1 / 2 < q * u (m - 1) := by
        have h := Nat.find_min hex (show m - 1 < m by omega)
        exact lt_of_not_ge fun hh => h ⟨hprevN, hh⟩
      have hqpos : 0 ≤ q := (zero_le_one.trans hq)
      have hprev' : 1 / 2 < q * (c₁ * b ^ (m - 1)) :=
        hprev.trans_le (mul_le_mul_of_nonneg_left (hupper _ hprevN) hqpos)
      have hmpos : 0 < m := by omega
      have hpow : b ^ m = b ^ (m - 1) * b := by
        rw [← pow_succ]; congr 1; omega
      have hqb : b / (2 * c₁) ≤ q * b ^ m := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * c₁)).mpr
        rw [hpow]
        nlinarith [mul_lt_mul_of_pos_right hprev' hb]
      have hcb' : c ≤ (q * c₀) * b ^ m := by
        calc
          c ≤ c₀ * b / (2 * c₁) := hcb
          _ = c₀ * (b / (2 * c₁)) := by ring
          _ ≤ c₀ * (q * b ^ m) := mul_le_mul_of_nonneg_left hqb hc₀.le
          _ = (q * c₀) * b ^ m := by ring
      calc
        c * (a / b) ^ m = (c / b ^ m) * a ^ m := by rw [div_pow]; ring
        _ ≤ (((q * c₀) * b ^ m) / b ^ m) * a ^ m :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hcb' (pow_nonneg hb.le _)) (pow_nonneg ha.le _)
        _ = q * (c₀ * a ^ m) := by rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')]; ring
        _ ≤ q * u m := mul_le_mul_of_nonneg_left (hlower _ hm.1) hqpos
  exact (mul_le_mul_of_nonneg_left hγpow hc).trans hbase


private theorem integer_approximation_bound
    (d : ℕ) (ξ : Fin d → ℝ) (a₀ : ℤ) (a v : Fin d → ℤ) (q : ℕ) (Q C : ℝ)
    (hC : 0 ≤ C)
    (ha : ∀ i, |(a i : ℝ)| ≤ C)
    (hv : ∀ i, |(q : ℝ) * ξ i - (v i : ℝ)| ≤ 1 / Q) :
    |(q : ℝ) * ((a₀ : ℝ) + ∑ i, (a i : ℝ) * ξ i) -
      (((q : ℤ) * a₀ + ∑ i, a i * v i : ℤ) : ℝ)| ≤ (d : ℝ) * C / Q := by
  have heq : (q : ℝ) * ((a₀ : ℝ) + ∑ i, (a i : ℝ) * ξ i) -
      (((q : ℤ) * a₀ + ∑ i, a i * v i : ℤ) : ℝ) =
      ∑ i, (a i : ℝ) * ((q : ℝ) * ξ i - (v i : ℝ)) := by
    push_cast
    rw [mul_add, Finset.mul_sum]
    calc
      _ = ∑ i, ((q : ℝ) * ((a i : ℝ) * ξ i) - (a i : ℝ) * (v i : ℝ)) := by
        rw [Finset.sum_sub_distrib]; ring
      _ = _ := Finset.sum_congr rfl fun i _ => by ring
  rw [heq]
  calc
    _ ≤ ∑ i, |(a i : ℝ) * ((q : ℝ) * ξ i - (v i : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, C * (1 / Q) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (hv i) (abs_nonneg _) hC
    _ = (d : ℝ) * C / Q := by simp [div_eq_mul_inv, mul_assoc]

private theorem normalized_forms_contradiction
    (d : ℕ) (ξ : Fin d → ℝ) (p₀ : ℕ → ℤ) (p : ℕ → Fin d → ℤ)
    (a b B t c₀ c₁ C : ℝ) (N : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hb : 0 < b) (hB : 1 ≤ B) (ht : 1 < t)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hC : 0 ≤ C)
    (hBt : B < t * (a / b)) (hbt : b * t ^ d < 1)
    (hp : ∀ n, N ≤ n → ∀ i, |(p n i : ℝ)| ≤ C * B ^ n)
    (hℓ : ∀ n, N ≤ n →
      c₀ * a ^ n ≤ |(p₀ n : ℝ) + ∑ i, (p n i : ℝ) * ξ i| ∧
      |(p₀ n : ℝ) + ∑ i, (p n i : ℝ) * ξ i| ≤ c₁ * b ^ n) : False := by
  classical
  let L (n : ℕ) := (p₀ n : ℝ) + ∑ i, (p n i : ℝ) * ξ i
  let γ := a / b
  let c := min (c₀ * a ^ N) (c₀ * b / (2 * c₁))
  let K := (d : ℝ) * C
  let r := B / (t * γ)
  have hγ : 0 < γ := div_pos ha hb
  have hγ₁ : γ ≤ 1 := (div_le_one hb).mpr hab
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC
  have ht₀ : 0 < t := zero_lt_one.trans ht
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r < 1 := (div_lt_one (mul_pos ht₀ hγ)).mpr hBt
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
      K * r ^ n < min c (1 / 2) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul K
    have h' : Filter.Tendsto (fun n : ℕ => K * r ^ n) Filter.atTop (nhds (0 : ℝ)) := by
      simpa using h
    exact h'.eventually_lt_const (lt_min hc (by norm_num))
  have hlast : ∀ᶠ n : ℕ in Filter.atTop,
      ((2 : ℝ) ^ d * c₁) * (b * t ^ d) ^ n < 1 / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbt).const_mul
      ((2 : ℝ) ^ d * c₁)
    have h' : Filter.Tendsto
        (fun n : ℕ => ((2 : ℝ) ^ d * c₁) * (b * t ^ d) ^ n)
        Filter.atTop (nhds (0 : ℝ)) := by simpa using h
    exact h'.eventually_lt_const (by norm_num)
  obtain ⟨n, hnN, hsmalln, hlastn⟩ :=
    (Filter.eventually_ge_atTop N |>.and (hsmall.and hlast)).exists
  let Q := ⌈t ^ n⌉₊
  have ht_pow : 1 ≤ t ^ n := one_le_pow₀ ht.le
  have hQlower : t ^ n ≤ (Q : ℝ) := Nat.le_ceil _
  have hQupper : (Q : ℝ) ≤ 2 * t ^ n :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ n)).le.trans (by linarith)
  have hQpos : 0 < (Q : ℝ) := lt_of_lt_of_le (pow_pos ht₀ _) hQlower
  have hQnat : 0 < Q := Nat.cast_pos.mp hQpos
  obtain ⟨v, q, hqpos, hqQ, hv⟩ := Real.exists_pi_nat_abs_mul_sub_lt ξ hQnat
  have hq₀ : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hq₁ : 1 ≤ (q : ℝ) := by exact_mod_cast hqpos
  have hqQ' : (q : ℝ) ≤ (Q : ℝ) ^ d := by exact_mod_cast hqQ
  have hln : (q : ℝ) * |L n| ≤ 1 / 2 := by
    calc
      _ ≤ (Q : ℝ) ^ d * (c₁ * b ^ n) :=
        mul_le_mul hqQ' (hℓ n hnN).2 (abs_nonneg _) (by positivity)
      _ ≤ (2 * t ^ n) ^ d * (c₁ * b ^ n) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQpos.le hQupper d) (by positivity)
      _ = ((2 : ℝ) ^ d * c₁) * (b * t ^ d) ^ n := by
        simp only [mul_pow, ← pow_mul]
        rw [Nat.mul_comm n d]
        ring
      _ ≤ 1 / 2 := hlastn.le
  obtain ⟨m, hmN, hmn, hlm, hlower⟩ := first_crossing_lower_bound
    (fun m => |L m|) a b c₀ c₁ c q N n ha hab hb hc₀ hc₁ hc.le hq₁ hnN
    (fun m hm => (hℓ m hm).1) (fun m hm => (hℓ m hm).2)
    (min_le_left _ _) (min_le_right _ _) hln
  let z : ℤ := (q : ℤ) * p₀ m + ∑ i, p m i * v i
  have herr : |(q : ℝ) * L m - (z : ℝ)| ≤ K * (B / t) ^ n := by
    calc
      _ ≤ (d : ℝ) * (C * B ^ m) / (Q : ℝ) :=
        integer_approximation_bound d ξ (p₀ m) (p m) v q Q (C * B ^ m)
          (by positivity) (hp m hmN) (fun i => (hv i).le)
      _ ≤ ((d : ℝ) * (C * B ^ m)) / t ^ n :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos ht₀ _) hQlower
      _ ≤ ((d : ℝ) * (C * B ^ n)) / t ^ n :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hmn) hC)
            (Nat.cast_nonneg _)) (by positivity)
      _ = K * (B / t) ^ n := by dsimp [K]; rw [div_pow]; ring
  have hratio : B / t = r * γ := by dsimp [r]; field_simp
  have herr' : |(q : ℝ) * L m - (z : ℝ)| ≤ (K * r ^ n) * γ ^ n := by
    simpa only [hratio, mul_pow, mul_assoc] using herr
  have herr₁ : |(q : ℝ) * L m - (z : ℝ)| < 1 / 2 := by
    calc
      _ ≤ (K * r ^ n) * γ ^ n := herr'
      _ ≤ K * r ^ n := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ.le hγ₁)
      _ < min c (1 / 2) := hsmalln
      _ ≤ 1 / 2 := min_le_right _ _
  have herrc : |(q : ℝ) * L m - (z : ℝ)| < c * γ ^ n :=
    herr'.trans_lt (mul_lt_mul_of_pos_right
      (hsmalln.trans_le (min_le_left _ _)) (pow_pos hγ _))
  have hzsmall : |(z : ℝ)| < 1 := by
    have heq : (z : ℝ) = (q : ℝ) * L m - ((q : ℝ) * L m - (z : ℝ)) := by ring
    calc
      _ = |(q : ℝ) * L m - ((q : ℝ) * L m - (z : ℝ))| := congrArg abs heq
      _ ≤ |(q : ℝ) * L m| + |(q : ℝ) * L m - (z : ℝ)| := abs_sub _ _
      _ = (q : ℝ) * |L m| + |(q : ℝ) * L m - (z : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hq₀]
      _ < 1 := by linarith
  have hzsmall' : |z| < (1 : ℤ) := by exact_mod_cast hzsmall
  have hz : z = 0 := by have h := abs_lt.mp hzsmall'; omega
  have hcontr : (q : ℝ) * |L m| < c * γ ^ n := by
    simpa only [hz, Int.cast_zero, sub_zero, abs_mul, abs_of_nonneg hq₀] using herrc
  exact (not_lt_of_ge hlower) hcontr


private theorem eventually_coefficient_bound
    (s : ℕ) (p : ℕ → Fin s → ℤ) (β B : ℝ) (hβB : β < B)
    (hp : ∀ j : Fin s,
      Filter.limsup (fun n : ℕ =>
        ((|(p n j : ℝ)| ^ (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) Filter.atTop ≤
          (β : EReal)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin s, |(p n j : ℝ)| < B ^ (n + 1) := by
  have hroot : ∀ j : Fin s, ∀ᶠ n : ℕ in Filter.atTop,
      |(p n j : ℝ)| ^ (1 / ((n : ℝ) + 1)) < B := by
    intro j
    have h := Filter.eventually_lt_of_limsup_lt
      ((hp j).trans_lt (EReal.coe_lt_coe_iff.mpr hβB))
    exact h.mono fun n hn => EReal.coe_lt_coe_iff.mp hn
  filter_upwards [Filter.eventually_all.mpr hroot] with n hn j
  have hn_pos : 0 < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have h := Real.rpow_lt_rpow
    (Real.rpow_nonneg (abs_nonneg (p n j : ℝ)) _) (hn j) hn_pos
  rw [one_div, Real.rpow_inv_rpow (abs_nonneg _) (ne_of_gt hn_pos)] at h
  have hn_cast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by simp
  simpa only [hn_cast, Real.rpow_natCast] using h

private theorem eventually_form_bounds
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (α a b : ℝ) (ha : 0 ≤ a)
    (haα : a < α) (hαb : α < b)
    (hlim : Filter.Tendsto (fun n : ℕ => u n ^ (1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds α)) :
    ∀ᶠ n : ℕ in Filter.atTop, a ^ (n + 1) < u n ∧ u n < b ^ (n + 1) := by
  filter_upwards [hlim.eventually_const_lt haα, hlim.eventually_lt_const hαb] with n hn₁ hn₂
  have hn_pos : 0 < (n : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have h₁ := Real.rpow_lt_rpow ha hn₁ hn_pos
  have h₂ := Real.rpow_lt_rpow (Real.rpow_nonneg (hu n) _) hn₂ hn_pos
  rw [one_div, Real.rpow_inv_rpow (hu n) (ne_of_gt hn_pos)] at h₁ h₂
  have hn_cast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by simp
  constructor
  · simpa only [hn_cast, Real.rpow_natCast] using h₁
  · simpa only [hn_cast, Real.rpow_natCast] using h₂


private theorem rational_coordinates
    (s d : ℕ) (θ : Fin s → ℝ)
    (hd : Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) = d + 1) :
    ∃ ξ : Fin (d + 1) → ℝ, ξ 0 ≠ 0 ∧ ∃ D : ℤ, D ≠ 0 ∧
      ∃ v : Fin s → Fin (d + 1) → ℤ,
        ∀ j, (D : ℝ) * θ j = ∑ k, (v j k : ℝ) * ξ k := by
  classical
  let : Module.Finite ℚ (Submodule.span ℚ (Set.range θ)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range θ)
  have h := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range θ)
  rw [hd] at h
  obtain ⟨ξ, _, hspan, hξ⟩ := h
  have hθ : ∀ j, θ j ∈ Submodule.span ℚ (Set.range ξ) := by
    intro j
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose w hw using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hθ j)
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun i : Fin s × Fin (d + 1) => w i.1 i.2)
  have hInt : ∀ j k, ∃ z : ℤ, (z : ℚ) = (D : ℤ) • w j k := fun j k => hD (j, k)
  choose v hv using hInt
  refine ⟨ξ, hξ.ne_zero 0, D, mem_nonZeroDivisors_iff_ne_zero.mp D.2, v, ?_⟩
  intro j
  rw [← hw j, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hvRat : (v j k : ℚ) = ((D : ℤ) : ℚ) * w j k := by
    simpa only [Algebra.smul_def, eq_intCast] using hv j k
  have hvReal := congrArg (fun q : ℚ => (q : ℝ)) hvRat
  push_cast at hvReal
  rw [Rat.smul_def, hvReal, mul_assoc]


private theorem exists_exponential_parameters
    (α β : ℝ) (d : ℕ) (hα : 0 < α) (hβ : 1 < β) (hgap : α * β ^ d < 1) :
    ∃ a b B t : ℝ, 0 < a ∧ a < α ∧ α < b ∧ a ≤ b ∧ 0 < b ∧
      β < B ∧ 1 ≤ B ∧ 1 < t ∧ B < t * (a / b) ∧ b * t ^ d < 1 := by
  have htlim : Filter.Tendsto (fun t : ℝ => α * t ^ d) (nhds β) (nhds (α * β ^ d)) :=
    (continuousAt_const.mul (continuousAt_id.pow d)).tendsto
  have htgood : ∀ᶠ t : ℝ in nhdsWithin β (Set.Ioi β), α * t ^ d < 1 :=
    (htlim.eventually_lt_const hgap).filter_mono nhdsWithin_le_nhds
  have htpos : ∀ᶠ t : ℝ in nhdsWithin β (Set.Ioi β), β < t := self_mem_nhdsWithin
  obtain ⟨t, htβ, hbt⟩ := (htpos.and htgood).exists
  have hid : Filter.Tendsto (fun x : ℝ => x) (nhds 0) (nhds 0) := Filter.tendsto_id
  have ha : Filter.Tendsto (fun x : ℝ => α - x) (nhds 0) (nhds α) := by
    simpa using (tendsto_const_nhds.sub hid)
  have hb : Filter.Tendsto (fun x : ℝ => α + x) (nhds 0) (nhds α) := by
    simpa using (tendsto_const_nhds.add hid)
  have hB : Filter.Tendsto (fun x : ℝ => β + x) (nhds 0) (nhds β) := by
    simpa using (tendsto_const_nhds.add hid)
  have hquot : Filter.Tendsto (fun x : ℝ => t * ((α - x) / (α + x)))
      (nhds 0) (nhds t) := by
    simpa [hα.ne'] using (ha.div hb hα.ne').const_mul t
  have h₁ := ha.eventually_const_lt hα
  have h₂ := hB.eventually_lt hquot htβ
  have h₃ := (hb.mul_const (t ^ d)).eventually_lt_const hbt
  have hpos : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx, hxα, hxBt, hxbt⟩ :=
    (hpos.and ((h₁.and (h₂.and h₃)).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨α - x, α + x, β + x, t, hxα, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hxBt, hxbt⟩
  all_goals linarith

/--
**Nesterenko's linear-independence criterion.** Let $s \ge 1$, let
$\theta_1, \ldots, \theta_s \in \mathbb{R}$, and let $0 < \alpha < 1 < \beta$.
Suppose that integer linear forms $\ell_n(X) = \sum_{j=1}^s p_{j,n} X_j$, for $n \ge 1$,
satisfy $\limsup_{n \to \infty} |p_{j,n}|^{1/n} \le \beta$ for every $j$ and
$\lim_{n \to \infty} |\ell_n(\theta)|^{1/n} = \alpha$. Then
$$1 - \frac{\log \alpha}{\log \beta} \le
\dim_{\mathbb{Q}} \operatorname{span}_{\mathbb{Q}}\{\theta_1, \ldots, \theta_s\}.$$

The family is indexed by `Fin s`; `p n j` is the coefficient of `θ j` in
$\ell_{n+1}$, so the root exponent is $1/(n+1)$ for $n \in \mathbb{N}$.
The coefficient limsup is taken in the extended real numbers, including infinite
limits. The evaluated-form limit is an exact real limit, and `Real.log` is the
natural logarithm.

Sources: Yu. V. Nesterenko, "On the linear independence of numbers",
Vestnik Moskovskogo Universiteta, Seriya I, Matematika, Mekhanika (1985), no. 1,
pp. 46–49; Moscow University Mathematics Bulletin 40 (1985), no. 1, pp. 69–74.
K. Ball and T. Rivoal, "Irrationalité d'une infinité de valeurs de la fonction zêta
aux entiers impairs", Inventiones Mathematicae 146 (2001), pp. 193–207, Proposition 1,
https://doi.org/10.1007/s002220100168.
S. Fischler, "Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)",
Séminaire Bourbaki 910 (2002–2003), Astérisque 294 (2004), pp. 27–62, Théorème 6,
https://arxiv.org/abs/math/0303066v1.
-/
public theorem nesterenko_linear_independence_criterion
    (s : ℕ) (hs : 1 ≤ s) (θ : Fin s → ℝ) (α β : ℝ)
    (hα_pos : 0 < α) (hα_lt_one : α < 1) (hβ : 1 < β)
    (p : ℕ → Fin s → ℤ)
    (hp : ∀ j : Fin s,
      Filter.limsup (fun n : ℕ =>
        ((|(p n j : ℝ)| ^ (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) Filter.atTop ≤
          (β : EReal))
    (hℓ : Filter.Tendsto (fun n : ℕ =>
      |∑ j : Fin s, (p n j : ℝ) * θ j| ^ (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds α)) :
    1 - Real.log α / Real.log β ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range θ)) : ℝ) := by
  classical
  let V := Submodule.span ℚ (Set.range θ)
  let : Module.Finite ℚ V := Module.Finite.span_of_finite ℚ (Set.finite_range θ)
  obtain ⟨n, hn⟩ := (hℓ.eventually_const_lt hα_pos).exists
  have hθ : ∃ j, θ j ≠ 0 := by
    by_contra! hzero
    have hne : 1 / ((n : ℝ) + 1) ≠ 0 := by positivity
    have hsum : ∑ j : Fin s, (p n j : ℝ) * θ j = 0 := by simp [hzero]
    rw [hsum, abs_zero, Real.zero_rpow hne] at hn
    exact (lt_irrefl 0) hn
  have hV : V ≠ ⊥ := by
    intro hbot
    obtain ⟨j, hj⟩ := hθ
    have hjV : θ j ∈ V := Submodule.subset_span (Set.mem_range_self j)
    rw [hbot] at hjV
    exact hj (by simpa using hjV)
  let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  have hr : 0 < Module.finrank ℚ V :=
    (Module.finrank_pos_iff_of_free ℚ V).mpr inferInstance
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  by_contra! hlt
  change (Module.finrank ℚ V : ℝ) < 1 - Real.log α / Real.log β at hlt
  rw [hd] at hlt
  have hdiv : Real.log α / Real.log β < -(d : ℝ) := by push_cast at hlt; linarith
  have hgap : α * β ^ d < 1 := by
    by_cases hd₀ : d = 0
    · simpa [hd₀] using hα_lt_one
    · have hlog : Real.log (α * β ^ d) < 0 := by
        rw [Real.log_mul hα_pos.ne' (pow_ne_zero _ (zero_lt_one.trans hβ).ne'), Real.log_pow]
        have h := (div_lt_iff₀ (Real.log_pos hβ)).mp hdiv
        linarith
      by_contra! hlarge
      exact (not_le_of_gt hlog) (Real.log_nonneg hlarge)
  obtain ⟨a, b, B, t, ha, haα, hαb, hab, hb, hβB, hB, ht, hBt, hbt⟩ :=
    exists_exponential_parameters α β d hα_pos hβ hgap
  obtain ⟨ξ, hξ, D, hD, v, hv⟩ := rational_coordinates s d θ hd
  let w (n : ℕ) (k : Fin (d + 1)) : ℤ := ∑ j, p n j * v j k
  let η (k : Fin d) := ξ k.succ / ξ 0
  let f : ℝ := (D : ℝ) / ξ 0
  have hf : 0 < |f| := abs_pos.mpr (div_ne_zero (Int.cast_ne_zero.mpr hD) hξ)
  have hwid (n : ℕ) : ∑ k, (w n k : ℝ) * ξ k =
      (D : ℝ) * ∑ j, (p n j : ℝ) * θ j := by
    dsimp [w]
    simp_rw [Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, ← hv j]
    ring
  have hwℓ (n : ℕ) : (w n 0 : ℝ) + ∑ k : Fin d, (w n k.succ : ℝ) * η k =
      f * ∑ j, (p n j : ℝ) * θ j := by
    calc
      _ = (∑ k, (w n k : ℝ) * ξ k) / ξ 0 := by
        rw [Fin.sum_univ_succ, add_div, Finset.sum_div, mul_div_cancel_right₀ _ hξ]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [mul_div_assoc]
      _ = ((D : ℝ) * ∑ j, (p n j : ℝ) * θ j) / ξ 0 := by rw [hwid]
      _ = _ := by dsimp [f]; ring
  let C : ℝ := B * ((s : ℝ) + ∑ k : Fin (d + 1), ∑ j : Fin s, |(v j k : ℝ)|)
  have hC : 0 ≤ C := by
    have hspos : (0 : ℝ) < s := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hs
    exact (mul_pos (zero_lt_one.trans_le hB)
      (add_pos_of_pos_of_nonneg hspos
        (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg (v j k : ℝ)))).le
  have hcoeff : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k : Fin (d + 1), |(w n k : ℝ)| ≤ C * B ^ n := by
    filter_upwards [eventually_coefficient_bound s p β B hβB hp] with n hn k
    calc
      _ = |∑ j, (p n j : ℝ) * (v j k : ℝ)| := by simp [w]
      _ ≤ ∑ j, |(p n j : ℝ) * (v j k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, B ^ (n + 1) * |(v j k : ℝ)| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hn j).le (abs_nonneg _)
      _ = B ^ (n + 1) * ∑ j, |(v j k : ℝ)| := (Finset.mul_sum _ _ _).symm
      _ ≤ B ^ (n + 1) * ((s : ℝ) + ∑ k : Fin (d + 1), ∑ j : Fin s, |(v j k : ℝ)|) :=
        mul_le_mul_of_nonneg_left
          ((Finset.single_le_sum
            (f := fun k : Fin (d + 1) => ∑ j : Fin s, |(v j k : ℝ)|)
            (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg (v j k : ℝ))
            (Finset.mem_univ k)).trans
            (le_add_of_nonneg_left (Nat.cast_nonneg s))) (by positivity)
      _ = C * B ^ n := by dsimp [C]; rw [pow_succ]; ring
  let c₀ := |f| * a
  let c₁ := |f| * b
  have hforms : ∀ᶠ n : ℕ in Filter.atTop,
      c₀ * a ^ n ≤ |(w n 0 : ℝ) + ∑ k : Fin d, (w n k.succ : ℝ) * η k| ∧
      |(w n 0 : ℝ) + ∑ k : Fin d, (w n k.succ : ℝ) * η k| ≤ c₁ * b ^ n := by
    filter_upwards [eventually_form_bounds
      (fun n => |∑ j : Fin s, (p n j : ℝ) * θ j|) (fun n => abs_nonneg _)
      α a b ha.le haα hαb hℓ] with n hn
    rw [hwℓ, abs_mul]
    constructor
    · calc
        c₀ * a ^ n = |f| * a ^ (n + 1) := by dsimp [c₀]; rw [pow_succ]; ring
        _ ≤ |f| * |∑ j : Fin s, (p n j : ℝ) * θ j| :=
          mul_le_mul_of_nonneg_left hn.1.le hf.le
    · calc
        _ ≤ |f| * b ^ (n + 1) := mul_le_mul_of_nonneg_left hn.2.le hf.le
        _ = c₁ * b ^ n := by dsimp [c₁]; rw [pow_succ]; ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hcoeff.and hforms)
  exact normalized_forms_contradiction d η (fun n => w n 0) (fun n k => w n k.succ)
    a b B t c₀ c₁ C N ha hab hb hB ht (mul_pos hf ha) (mul_pos hf hb) hC hBt hbt
    (fun n hn k => (hN n hn).1 k.succ) (fun n hn => (hN n hn).2)

end MetaMathlibExt
