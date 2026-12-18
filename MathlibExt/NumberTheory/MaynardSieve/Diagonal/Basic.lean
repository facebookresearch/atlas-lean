/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import Mathlib.Tactic

/-!
# Maynard's sieve weights: support, inversion and size

For a supported family `y` (see `IsSieveSupported`) we prove, following Section 5 of
J. Maynard, *Small gaps between primes* (arXiv:1311.4600):

* `sieveLambda_support`, `sieveYm_support`: the weights `λ_d` and `y_r^{(m)}` inherit the
  support of `y` (and `y_r^{(m)} ≠ 0` forces `r_m = 1`);
* `sum_sieveLambda_div_prod`: the change of variables (5.7) recovered from (5.8),
  `∑_{r ∣ d} λ_d / ∏ dᵢ = y_r ∏ μ(rᵢ) / φ(rᵢ)`;
* `abs_sieveLambda_le_mul_sumInvTotient_pow`: the size bound
  `|λ_d| ≤ y_max (∏ dᵢ / φ(dᵢ)) T^k` with `T = ∑_{u ≤ M} μ(u)² / φ(u)` (the algebraic part of
  the bound for `λ_max` ending in (5.9)).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k M W : ℕ} {y : (Fin k → ℕ) → ℝ}

/-- Membership in the box: every coordinate lies in `[1, M]`.

Source: derived here. -/
theorem mem_sieveBox {r : Fin k → ℕ} : r ∈ sieveBox k M ↔ ∀ i, 1 ≤ r i ∧ r i ≤ M := by
  simp [sieveBox, Fintype.mem_piFinset]

/-- Support of Maynard's `λ_d`: if `y` is supported relative to `M` and `W` and
`sieveLambda M y d ≠ 0`, then `d ∈ sieveBox k M`, and `∏ dᵢ` is squarefree, coprime to `W` and
at most `M`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Section 5: the support of `λ_d` required at the start of the section, which
(5.8) gives for supported `y`; the proof is derived here. -/
theorem sieveLambda_support (hy : IsSieveSupported M W y) {d : Fin k → ℕ}
    (h : sieveLambda M y d ≠ 0) :
    d ∈ sieveBox k M ∧ Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) W ∧ ∏ i, d i ≤ M := by
  unfold sieveLambda at h
  obtain ⟨hprod, hsum⟩ := mul_ne_zero_iff.1 h
  obtain ⟨r, hr, hyr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  rw [mem_filter] at hr
  have hyr' : y r ≠ 0 := fun h0 => hyr (by simp [h0])
  obtain ⟨hrbox, hrsq, hrcop, hrle⟩ := hy r hyr'
  have hd0 : ∀ i, d i ≠ 0 := fun i h0 => by
    have := Finset.prod_ne_zero_iff.1 hprod i (mem_univ i)
    simp [h0] at this
  have hdvd := Finset.prod_dvd_prod_of_dvd (s := univ) _ _ fun i _ => hr.2 i
  refine ⟨mem_sieveBox.2 fun i => ⟨Nat.pos_of_ne_zero (hd0 i), ?_⟩, hrsq.squarefree_of_dvd hdvd,
    Nat.Coprime.coprime_dvd_left hdvd hrcop, ?_⟩
  · exact (Nat.le_of_dvd (mem_sieveBox.1 hrbox i).1 (hr.2 i)).trans (mem_sieveBox.1 hrbox i).2
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hrsq.ne_zero) hdvd).trans hrle

/-- If `y` is supported relative to `M` and `W` and the inner sum
`∑_{d ∈ sieveBox k M, rᵢ ∣ dᵢ ∀ i, d_m = 1} λ_d / ∏ᵢ φ(dᵢ)` of Maynard's `y_r^{(m)}` is nonzero,
then `r ∈ sieveBox k M`, `∏ rᵢ` is squarefree, coprime to `W` and at most `M`, and `r_m = 1`.

Source: derived here; compare the remark after (5.23) of J. Maynard, *Small gaps between primes*,
Ann. of Math. 181 (2015) 383–413 (arXiv:1311.4600v3). -/
theorem sieveYm_sum_support (hy : IsSieveSupported M W y) {m : Fin k} {r : Fin k → ℕ}
    (h : ∑ d ∈ sieveBox k M with (∀ i, r i ∣ d i) ∧ d m = 1,
      sieveLambda M y d / ∏ i, ((d i).totient : ℝ) ≠ 0) :
    r ∈ sieveBox k M ∧ Squarefree (∏ i, r i) ∧ Nat.Coprime (∏ i, r i) W ∧ ∏ i, r i ≤ M ∧
      r m = 1 := by
  obtain ⟨d, hd, hld⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [mem_filter] at hd
  have hld' : sieveLambda M y d ≠ 0 := fun h0 => hld (by simp [h0])
  obtain ⟨hdbox, hdsq, hdcop, hdle⟩ := sieveLambda_support hy hld'
  have hdvd := Finset.prod_dvd_prod_of_dvd (s := univ) _ _ fun i _ => hd.2.1 i
  have hdi := mem_sieveBox.1 hdbox
  refine ⟨mem_sieveBox.2 fun i => ⟨Nat.pos_of_dvd_of_pos (hd.2.1 i) (hdi i).1, ?_⟩,
    hdsq.squarefree_of_dvd hdvd, Nat.Coprime.coprime_dvd_left hdvd hdcop, ?_, ?_⟩
  · exact (Nat.le_of_dvd (hdi i).1 (hd.2.1 i)).trans (hdi i).2
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hdsq.ne_zero) hdvd).trans hdle
  · have := hd.2.1 m
    rw [hd.2.2] at this
    exact Nat.dvd_one.1 this

/-- Support of Maynard's `y_r^{(m)}`: if `y` is supported relative to `M` and `W` and
`sieveYm M m y r ≠ 0`, then `r ∈ sieveBox k M`, `∏ rᵢ` is squarefree, coprime to `W` and at most
`M`, and `r_m = 1`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), the remark after (5.23) that `y_r^{(m)} = 0` unless `r_m = 1`; the rest is
derived here. -/
theorem sieveYm_support (hy : IsSieveSupported M W y) {m : Fin k} {r : Fin k → ℕ}
    (h : sieveYm M m y r ≠ 0) :
    r ∈ sieveBox k M ∧ Squarefree (∏ i, r i) ∧ Nat.Coprime (∏ i, r i) W ∧ ∏ i, r i ≤ M ∧
      r m = 1 :=
  sieveYm_sum_support hy (mul_ne_zero_iff.1 h).2

/-- `∑_{x ≤ M, r ∣ x ∣ a} μ(x) = μ(r) [r = a]` for squarefree `a ∈ [1, M]`. -/
private theorem sum_moebius_between {r a : ℕ} (ha : a ∈ Icc 1 M) (hsq : Squarefree a) :
    ∑ x ∈ (Icc 1 M).filter (fun x => r ∣ x ∧ x ∣ a), ((ArithmeticFunction.moebius x : ℤ) : ℝ) =
      if r = a then ((ArithmeticFunction.moebius r : ℤ) : ℝ) else 0 := by
  rw [mem_Icc] at ha
  have ha0 : a ≠ 0 := by omega
  have hset : (Icc 1 M).filter (fun x => r ∣ x ∧ x ∣ a) = a.divisors.filter (r ∣ ·) := by
    ext x
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨⟨h2, ha0⟩, h1⟩
    · rintro ⟨⟨h2, -⟩, h1⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h2 (by omega), (Nat.le_of_dvd (by omega) h2).trans ha.2⟩,
        h1, h2⟩
  rw [hset]
  by_cases hra : r ∣ a
  · rw [sum_divisors_filter_dvd hra ha0]
    have hcop : Nat.Coprime r (a / r) := by
      apply Nat.coprime_of_squarefree_mul
      rwa [Nat.mul_div_cancel' hra]
    have : ∀ e ∈ (a / r).divisors, ((ArithmeticFunction.moebius (r * e) : ℤ) : ℝ) =
        ((ArithmeticFunction.moebius r : ℤ) : ℝ) * ((ArithmeticFunction.moebius e : ℤ) : ℝ) := by
      intro e he
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors he) hcop)]
      push_cast; ring
    have hμ := congrArg (fun f : ArithmeticFunction ℝ => f (a / r))
      (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
    simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.one_apply] at hμ
    rw [sum_congr rfl this, ← mul_sum, hμ]
    have hiff : a / r = 1 ↔ r = a := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hra
        rw [h1, mul_one] at this
        exact this
      · rintro rfl; exact Nat.div_self (by omega)
    by_cases h1 : r = a
    · subst h1; rw [Nat.div_self (by omega)]; simp
    · simp [h1, show a / r ≠ 1 from fun h => h1 (hiff.1 h)]
  · have hempty : a.divisors.filter (r ∣ ·) = ∅ := by
      ext x
      simp only [mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hxa, -⟩ hrx
      exact hra (hrx.trans hxa)
    have hne : r ≠ a := by rintro rfl; exact hra dvd_rfl
    rw [hempty]
    simp [hne]

/-- Maynard's change of variables, recovered from the weights: if `y` is supported relative to
`M` and `W`, then for every `r`,
`∑_{d ∈ sieveBox k M, rᵢ ∣ dᵢ ∀ i} λ_d / ∏ dᵢ = y_r ∏ᵢ μ(rᵢ) / φ(rᵢ)`,
where `λ_d = sieveLambda M y d`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), (5.7) and (5.8): Maynard defines `y` from `λ` by (5.7) and inverts it in (5.8);
here `λ` is defined from `y` by (5.8) and (5.7) is derived. -/
theorem sum_sieveLambda_div_prod (hy : IsSieveSupported M W y) (r : Fin k → ℕ) :
    ∑ d ∈ sieveBox k M with ∀ i, r i ∣ d i, sieveLambda M y d / ∏ i, (d i : ℝ) =
      y r * ∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / ((r i).totient : ℝ) := by
  set F : (Fin k → ℕ) → ℝ := fun a => y a / ∏ i, ((a i).totient : ℝ) with hF
  have step1 : ∀ d ∈ sieveBox k M, sieveLambda M y d / ∏ i, (d i : ℝ) =
      ∑ a ∈ sieveBox k M, if ∀ i, d i ∣ a i then
        (∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) * F a else 0 := by
    intro d hd
    have hd0 : ∏ i, (d i : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
      have := (mem_sieveBox.1 hd i).1
      exact_mod_cast (show d i ≠ 0 by omega)
    unfold sieveLambda
    rw [prod_mul_distrib, ← sum_filter, mul_sum, sum_div]
    refine sum_congr rfl fun a _ => ?_
    field_simp
    simp only [hF, mul_div_assoc]
  calc ∑ d ∈ sieveBox k M with ∀ i, r i ∣ d i, sieveLambda M y d / ∏ i, (d i : ℝ)
      = ∑ d ∈ sieveBox k M, ∑ a ∈ sieveBox k M,
          if ∀ i, r i ∣ d i ∧ d i ∣ a i then
            (∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ)) * F a else 0 := by
        rw [sum_filter]
        refine sum_congr rfl fun d hd => ?_
        rw [step1 d hd]
        by_cases hrd : ∀ i, r i ∣ d i
        · simp [hrd]
        · simp only [hrd, ↓reduceIte]
          refine (sum_eq_zero fun a _ => ?_).symm
          have : ¬ ∀ i, r i ∣ d i ∧ d i ∣ a i := fun h => hrd fun i => (h i).1
          simp only [this, ↓reduceIte]
    _ = ∑ a ∈ sieveBox k M, F a * ∑ d ∈ sieveBox k M with ∀ i, r i ∣ d i ∧ d i ∣ a i,
          ∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_filter, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> ring
    _ = ∑ a ∈ sieveBox k M, F a *
          if r = a then ∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) else 0 := by
        refine sum_congr rfl fun a ha => ?_
        by_cases hya : y a = 0
        · simp [hF, hya]
        obtain ⟨-, hasq, -, -⟩ := hy a hya
        congr 1
        rw [sum_filter_sieveBox_prod (fun i x => r i ∣ x ∧ x ∣ a i)
          (fun _ x => ((ArithmeticFunction.moebius x : ℤ) : ℝ))]
        have hai : ∀ i, a i ∈ Icc 1 M := fun i => mem_Icc.2 (mem_sieveBox.1 ha i)
        simp_rw [sum_moebius_between (hai _) (squarefree_of_squarefree_prod hasq _)]
        rw [prod_ite_zero]
        simp [funext_iff]
    _ = y r * ∏ i, ((ArithmeticFunction.moebius (r i) : ℤ) : ℝ) / ((r i).totient : ℝ) := by
        simp_rw [mul_ite, mul_zero]
        rw [sum_ite_eq]
        split_ifs with hr
        · rw [hF, prod_div_distrib]; ring
        · have : y r = 0 := by
            by_contra h0
            exact hr (hy r h0).1
          simp [this]

/-- One-coordinate bound behind `abs_sieveLambda_le`:
`∑_{x ≤ M, d ∣ x, x squarefree, (x, W) = 1} 1/φ(x) ≤ (1/φ(d)) ∑_{u ≤ M, (u, W) = 1} μ(u)²/φ(u)`. -/
private theorem sum_inv_totient_multiples_le {d : ℕ} (hd : d ≠ 0) :
    ∑ x ∈ (Icc 1 M).filter (d ∣ ·),
        (if Squarefree x ∧ Nat.Coprime x W then 1 / (x.totient : ℝ) else 0) ≤
      sumInvTotientCoprime M W / (d.totient : ℝ) := by
  set h : ℕ → ℝ := fun x => if Squarefree x ∧ Nat.Coprime x W then 1 / (x.totient : ℝ) else 0
  have hnn : ∀ x, 0 ≤ h x := fun x => by
    simp only [h]; split_ifs <;> positivity
  have hsub : (Icc 1 M).filter (d ∣ ·) ⊆ (Icc 1 M).image (d * ·) := by
    intro x hx
    simp only [mem_filter, mem_Icc] at hx
    obtain ⟨⟨h1, h2⟩, e, rfl⟩ := hx
    refine mem_image.2 ⟨e, mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos e with he | he
      · simp [he] at h1
      · exact he
    · exact le_trans (Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero hd)) h2
  calc ∑ x ∈ (Icc 1 M).filter (d ∣ ·), h x
      ≤ ∑ x ∈ (Icc 1 M).image (d * ·), h x :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hnn x
    _ = ∑ e ∈ Icc 1 M, h (d * e) :=
        sum_image fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) hab
    _ ≤ ∑ e ∈ Icc 1 M, (if Nat.Coprime e W then
          ((ArithmeticFunction.moebius e : ℤ) : ℝ) ^ 2 / (e.totient : ℝ) else 0) /
            (d.totient : ℝ) := by
        refine sum_le_sum fun e he => ?_
        simp only [h]
        split_ifs with h1 h2
        · obtain ⟨hsq, -⟩ := h1
          have hcop : Nat.Coprime d e := Nat.coprime_of_squarefree_mul hsq
          rw [Nat.totient_mul hcop,
            (by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq.of_mul_right :
              ((ArithmeticFunction.moebius _ : ℤ) : ℝ) ^ 2 = 1)]
          push_cast
          rw [div_div, mul_comm]
        · exact absurd (Nat.Coprime.coprime_dvd_left (dvd_mul_left e d) h1.2) h2
        · positivity
        · simp
    _ = sumInvTotientCoprime M W / (d.totient : ℝ) := by
        rw [← sum_div, ← sum_filter]; rfl

/-- Size of Maynard's `λ_d` (algebraic part of (5.9)): if `|y_r| ≤ y_max` for all `r`, then
`|λ_d| ≤ y_max (∏ᵢ dᵢ / φ(dᵢ)) T^k`, where `T = ∑_{u ≤ M, (u, W) = 1} μ(u)² / φ(u)`. -/
private theorem abs_sieveLambda_le (hy : IsSieveSupported M W y) {ymax : ℝ}
    (hymax : ∀ r, |y r| ≤ ymax)
    (d : Fin k → ℕ) :
    |sieveLambda M y d| ≤
      ymax * (∏ i, (d i : ℝ) / ((d i).totient : ℝ)) * sumInvTotientCoprime M W ^ k := by
  have hymax0 : 0 ≤ ymax := (abs_nonneg _).trans (hymax 0)
  have hT0 : 0 ≤ sumInvTotientCoprime M W :=
    sum_nonneg fun u _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  by_cases hl : sieveLambda M y d = 0
  · rw [hl, abs_zero]; positivity
  obtain ⟨hdbox, -, -, -⟩ := sieveLambda_support hy hl
  have hd0 : ∀ i, d i ≠ 0 := fun i => by have := (mem_sieveBox.1 hdbox i).1; omega
  set h : ℕ → ℝ := fun x => if Squarefree x ∧ Nat.Coprime x W then 1 / (x.totient : ℝ) else 0
  have hsum : |∑ r ∈ sieveBox k M with ∀ i, d i ∣ r i, y r / ∏ i, ((r i).totient : ℝ)| ≤
      ymax * ∏ i, (sumInvTotientCoprime M W / ((d i).totient : ℝ)) := by
    calc _ ≤ ∑ r ∈ sieveBox k M with ∀ i, d i ∣ r i, |y r / ∏ i, ((r i).totient : ℝ)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ sieveBox k M with ∀ i, d i ∣ r i, ymax * ∏ i, h (r i) := by
          refine sum_le_sum fun r _ => ?_
          by_cases hyr : y r = 0
          · rw [hyr, zero_div, abs_zero]
            refine mul_nonneg hymax0 (prod_nonneg fun i _ => ?_)
            simp only [h]; split_ifs <;> positivity
          obtain ⟨hrbox, hrsq, hrcop, -⟩ := hy r hyr
          have hr0 : ∀ i, r i ≠ 0 := fun i => by have := (mem_sieveBox.1 hrbox i).1; omega
          have : ∏ i, h (r i) = 1 / ∏ i, ((r i).totient : ℝ) := by
            rw [one_div, ← prod_inv_distrib]
            refine prod_congr rfl fun i _ => ?_
            have hs := squarefree_of_squarefree_prod hrsq i
            have hc := Nat.coprime_fintype_prod_left_iff.mp hrcop i
            simp only [h, one_div]
            split_ifs with hh
            · rfl
            · exact absurd ⟨hs, hc⟩ hh
          have hφ : (0 : ℝ) < ∏ i, ((r i).totient : ℝ) :=
            prod_pos fun i _ => Nat.cast_pos.2 (Nat.totient_pos.2 (Nat.pos_of_ne_zero (hr0 i)))
          rw [this, abs_div, abs_of_pos hφ, ← mul_div_assoc, mul_one]
          exact div_le_div_of_nonneg_right (hymax r) hφ.le
      _ = ymax * ∏ i, ∑ x ∈ (Icc 1 M).filter (d i ∣ ·), h x := by
          rw [← mul_sum, sum_filter_sieveBox_prod (fun i x => d i ∣ x) (fun _ x => h x)]
      _ ≤ ymax * ∏ i, (sumInvTotientCoprime M W / ((d i).totient : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_) hymax0
          · refine sum_nonneg fun x _ => ?_
            simp only [h]; split_ifs <;> positivity
          · exact sum_inv_totient_multiples_le (hd0 i)
  unfold sieveLambda
  rw [abs_mul]
  have hprod : |∏ i, ((ArithmeticFunction.moebius (d i) : ℤ) : ℝ) * (d i : ℝ)| ≤
      ∏ i, (d i : ℝ) := by
    rw [abs_prod]
    refine prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)
  calc _ ≤ (∏ i, (d i : ℝ)) * (ymax * ∏ i, (sumInvTotientCoprime M W / ((d i).totient : ℝ))) :=
        mul_le_mul hprod hsum (abs_nonneg _) (prod_nonneg fun i _ => Nat.cast_nonneg _)
    _ = ymax * (∏ i, (d i : ℝ) / ((d i).totient : ℝ)) * sumInvTotientCoprime M W ^ k := by
        simp_rw [div_eq_mul_inv]
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
        ring

/-- Size of Maynard's `λ_d`: if `y` is supported relative to `M` and `W` and `|y_r| ≤ y_max`
for all `r`, then `|λ_d| ≤ y_max (∏ᵢ dᵢ / φ(dᵢ)) (∑_{1 ≤ u ≤ M} μ(u)² / φ(u))^k`, where
`λ_d = sieveLambda M y d`.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015) 383–413
(arXiv:1311.4600v3), Section 5, the bound for `λ_max` ending in (5.9); this coordinatewise form is
derived here. -/
theorem abs_sieveLambda_le_mul_sumInvTotient_pow (hy : IsSieveSupported M W y) {ymax : ℝ}
    (hymax : ∀ r, |y r| ≤ ymax)
    (d : Fin k → ℕ) :
    |sieveLambda M y d| ≤
      ymax * (∏ i, (d i : ℝ) / ((d i).totient : ℝ)) * sumInvTotient M ^ k := by
  have hymax0 : 0 ≤ ymax := (abs_nonneg _).trans (hymax 0)
  refine (abs_sieveLambda_le hy hymax d).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ k) ?_)
  · exact sum_nonneg fun u _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun u _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  · exact mul_nonneg hymax0 (prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _))

end MathlibExt.NumberTheory.MaynardSieve
