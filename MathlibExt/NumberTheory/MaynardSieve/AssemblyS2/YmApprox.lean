/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.AssemblyS1
public import MathlibExt.NumberTheory.MaynardSieve.Profile.Marginal
import MathlibExt.NumberTheory.MaynardSieve.AssemblyS2.GSums
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.YmFormula
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Mertens
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Tails
import MathlibExt.NumberTheory.MaynardSieve.RiemannSum.LogWeightedSums
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import Mathlib.Tactic

/-!
# Maynard's sieve: the asymptotic of `y^{(m)}` for the smooth choice of `y`

For Maynard's smooth choice `y_r = F(log r₁ / L, …, log r_k / L)` (`maynardY`) with
`M = ⌊e^L⌋`, the coefficients `y^{(m)}_r` (`sieveYm`) of the diagonalised quadratic form `S₂`
satisfy, for `r` in the box with `∏ rᵢ` squarefree and coprime to `W` and `r_m = 1`,
`y^{(m)}_r = (φ(W)/W) L (∏_{i ≠ m} g(rᵢ)/φ(rᵢ)) F_m(log r / L) + O(…)`, where `F_m` is the `m`-th
marginal of `F` (`maynardMarginal`). The error is explicit:

* `abs_sieveYm_maynardY_le`: a uniform bound `|y^{(m)}_r| ≪ ∑_{u ≤ M, (u, W) = 1} μ(u)²/φ(u)`;
* `abs_sieveYm_maynardY_sub_le`: the approximation, with an error made of the error of Maynard's
  Lemma 5.3 and the error of the one-dimensional sum `∑_a μ(a)²/φ(a) F(…, log a / L, …)` over
  `a` coprime to `W ∏ rᵢ`;
* `self_div_totient_mul_le`: the bound of that second error in terms of `W` and `L` alone.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Lemma 5.3 and Lemma 6.2.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

private theorem sieveG_nonneg_aux (n : ℕ) : 0 ≤ sieveG n :=
  prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith

private theorem prod_update_of_eq_one {r : Fin k → ℕ} {m : Fin k} (hrm : r m = 1) (a : ℕ) :
    ∏ i, Function.update r m a i = a * ∏ i, r i := by
  rw [← mul_prod_erase univ (Function.update r m a) (mem_univ m),
    ← mul_prod_erase univ r (mem_univ m), hrm, one_mul, Function.update_self]
  congr 1
  exact prod_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _

/-- The weight `c_r = ∏_{i ∈ s} g(rᵢ) rᵢ / φ(rᵢ)²` lies in `[0, 1]`. -/
private theorem prod_sieveG_mul_div_totient_sq_mem {r : Fin k → ℕ}
    (hsq : ∀ i, Squarefree (r i)) (s : Finset (Fin k)) :
    0 ≤ ∏ i ∈ s, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 ∧
      ∏ i ∈ s, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 ≤ 1 := by
  have h0 : ∀ i ∈ s, 0 ≤ sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 := fun i _ =>
    div_nonneg (mul_nonneg (sieveG_nonneg_aux _) (Nat.cast_nonneg _)) (sq_nonneg _)
  refine ⟨prod_nonneg h0, prod_le_one₀ h0 fun i _ => ?_⟩
  have hφ : (0 : ℝ) < (r i).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq i).ne_zero)
  rw [div_le_one (by positivity)]
  exact sieveG_mul_le_totient_sq (hsq i)

/-- The product `∏_{i ∈ s} g(rᵢ) / φ(rᵢ)` lies in `[0, 1]`. -/
theorem prod_sieveG_div_totient_mem {r : Fin k → ℕ} (hsq : ∀ i, Squarefree (r i))
    (s : Finset (Fin k)) :
    0 ≤ ∏ i ∈ s, sieveG (r i) / ((r i).totient : ℝ) ∧
      ∏ i ∈ s, sieveG (r i) / ((r i).totient : ℝ) ≤ 1 := by
  have h0 : ∀ i ∈ s, 0 ≤ sieveG (r i) / ((r i).totient : ℝ) := fun i _ =>
    div_nonneg (sieveG_nonneg_aux _) (Nat.cast_nonneg _)
  refine ⟨prod_nonneg h0, prod_le_one₀ h0 fun i _ => ?_⟩
  have hφ : (0 : ℝ) < (r i).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq i).ne_zero)
  rw [div_le_one hφ]
  exact sieveG_le_totient (hsq i)

private theorem sumInvTotientCoprime_nonneg (M W : ℕ) : 0 ≤ sumInvTotientCoprime M W :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private theorem sumInvTotientSqTail_nonneg (M D : ℕ) : 0 ≤ sumInvTotientSqTail M D :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem sumInvTotientSq_nonneg (M : ℕ) : 0 ≤ sumInvTotientSq M :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- `|∑_{a ≤ M} y_{r[m ↦ a]} / φ(a)| ≤ y_max ∑_{a ≤ M, (a, W) = 1} μ(a)²/φ(a)` for Maynard's `y`
and `r_m = 1`. -/
private theorem abs_sum_maynardY_update_le {CF : ℝ} (hCF : ∀ x, |F x| ≤ CF) (L : ℝ) {M W : ℕ}
    {r : Fin k → ℕ} {m : Fin k} (hrm : r m = 1) :
    |∑ a ∈ Icc 1 M, maynardY k F L M W (Function.update r m a) / (a.totient : ℝ)| ≤
      CF * sumInvTotientCoprime M W := by
  rw [sumInvTotientCoprime, mul_sum, sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  rw [abs_div, Nat.abs_cast]
  by_cases hy : maynardY k F L M W (Function.update r m a) = 0
  · rw [hy, abs_zero, zero_div]
    split_ifs
    · exact mul_nonneg hCF0 (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    · simp
  obtain ⟨-, hsq, hcop, -⟩ := isSieveSupported_maynardY k F L M W _ hy
  rw [prod_update_of_eq_one hrm] at hsq hcop
  have ha : Squarefree a := (Nat.squarefree_mul_iff.mp hsq).2.1
  rw [ite_eq_left (Nat.Coprime.coprime_dvd_left (dvd_mul_right a _) hcop),
    moebius_sq_real_of_squarefree ha, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (abs_maynardY_le hCF L M W _) (Nat.cast_nonneg _)

/-- **Uniform bound for `y^{(m)}`.** For Maynard's smooth choice `y_r = F(log r / L)` with
`|F| ≤ C_F` and `M = ⌊e^L⌋`, every `y^{(m)}_r` is at most
`C_F (1 + k e^{2(k+1)}) ∑_{u ≤ M, (u, W) = 1} μ(u)²/φ(u)` in absolute value (Maynard, *Small gaps
between primes*, arXiv:1311.4600v3, Lemma 5.3). -/
theorem abs_sieveYm_maynardY_le {CF : ℝ} (hCF : ∀ x, |F x| ≤ CF) (L : ℝ) {W D : ℕ}
    (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) (m : Fin k) (r : Fin k → ℕ) :
    |sieveYm ⌊Real.exp L⌋₊ m (maynardY k F L ⌊Real.exp L⌋₊ W) r| ≤
      CF * (1 + k * Real.exp 2 ^ (k + 1)) * sumInvTotientCoprime ⌊Real.exp L⌋₊ W := by
  set M := ⌊Real.exp L⌋₊
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hT0 := sumInvTotientCoprime_nonneg M W
  by_cases h0 : sieveYm M m (maynardY k F L M W) r = 0
  · rw [h0, abs_zero]
    positivity
  obtain ⟨hr, hsq, -, -, hrm⟩ := sieveYm_support (isSieveSupported_maynardY k F L M W) h0
  have h1 := abs_sieveYm_sub_le (isSieveSupported_maynardY k F L M W) hWD
    (abs_maynardY_le hCF L M W) hr hsq hrm
  set cr := ∏ i ∈ univ.erase m, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2
  obtain ⟨hcr0, hcr1⟩ := prod_sieveG_mul_div_totient_sq_mem
    (fun i => (squarefree_prod_iff.mp hsq).1 i) (univ.erase m)
  have hS := abs_sum_maynardY_update_le hCF L (M := M) (W := W) hrm
  have hσD : sumInvTotientSqTail M D ≤ Real.exp 2 := sum_moebius_sq_div_totient_sq_le _
  have hσ : sumInvTotientSq M ≤ Real.exp 2 := sum_moebius_sq_div_totient_sq_le _
  have hσD0 := sumInvTotientSqTail_nonneg M D
  have hσ0 := sumInvTotientSq_nonneg M
  have hpow : sumInvTotientSq M ^ k ≤ Real.exp 2 ^ k := pow_le_pow_left₀ hσ0 hσ k
  have herr : (k : ℝ) * CF * cr * sumInvTotientCoprime M W * sumInvTotientSqTail M D *
      sumInvTotientSq M ^ k ≤ k * CF * sumInvTotientCoprime M W * Real.exp 2 ^ (k + 1) := by
    have hX : 0 ≤ (k : ℝ) * CF * sumInvTotientCoprime M W := by positivity
    calc (k : ℝ) * CF * cr * sumInvTotientCoprime M W * sumInvTotientSqTail M D *
          sumInvTotientSq M ^ k
          = cr * ((k * CF * sumInvTotientCoprime M W) * (sumInvTotientSqTail M D *
            sumInvTotientSq M ^ k)) := by ring
      _ ≤ 1 * ((k * CF * sumInvTotientCoprime M W) * (Real.exp 2 * Real.exp 2 ^ k)) := by
          gcongr
      _ = k * CF * sumInvTotientCoprime M W * Real.exp 2 ^ (k + 1) := by ring
  have hmain : |cr * ∑ a ∈ Icc 1 M, maynardY k F L M W (Function.update r m a) /
      (a.totient : ℝ)| ≤ CF * sumInvTotientCoprime M W := by
    rw [abs_mul, abs_of_nonneg hcr0]
    calc cr * _ ≤ 1 * (CF * sumInvTotientCoprime M W) :=
          mul_le_mul hcr1 hS (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have htri := abs_sub_abs_le_abs_sub (sieveYm M m (maynardY k F L M W) r)
    (cr * ∑ a ∈ Icc 1 M, maynardY k F L M W (Function.update r m a) / (a.totient : ℝ))
  nlinarith

/-- **The approximation of `y^{(m)}`** (Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Lemma 5.3 and Lemma 6.2). Let `F` be a smooth Maynard profile with `|F| ≤ C_F`
whose slices along the `m`-th coordinate have variation at most `K` on `[0, 1]`, and let `C₀` bound
the error of `∑_{u ≤ x, (u, Q) = 1} μ(u)²/φ(u) = (φ(Q)/Q) log x + O(C₀ (Q/φ(Q)) (1 + ∑_{p ∣ Q}
log p / p))`. For `M = ⌊e^L⌋`, Maynard's `y_r = F(log r / L)` and `r` in the box with `∏ rᵢ`
squarefree and coprime to `W` and `r_m = 1`,
`|y^{(m)}_r - (φ(W)/W) L (∏_{i ≠ m} g(rᵢ)/φ(rᵢ)) F_m(log r / L)|` is at most
`k C_F T σ_D σ^k + K C₀ (Q/φ(Q)) (1 + ∑_{p ∣ Q} log p / p)` with `Q = W ∏ rᵢ`, where `T, σ_D, σ`
are the sums of `abs_sieveYm_sub_le`. -/
theorem abs_sieveYm_maynardY_sub_le (hF : MaynardSieve.IsSmoothMaynardProfile k F) {m : Fin k}
    {C₀ K CF : ℝ}
    (hC₀ : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤
      C₀ * ((Q : ℝ) / Q.totient) * (1 + ∑ p ∈ Q.primeFactors, Real.log p / p))
    (hK : ∀ x, ∫ t in (0 : ℝ)..1, |deriv (fun t => F (Function.update x m t)) t| ≤ K)
    (hCF : ∀ x, |F x| ≤ CF) {L : ℝ} (hL : 0 < L) {W D : ℕ} (hW : 1 ≤ W)
    (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) {r : Fin k → ℕ}
    (hr : r ∈ sieveBox k ⌊Real.exp L⌋₊) (hsq : Squarefree (∏ i, r i))
    (hcop : Nat.Coprime (∏ i, r i) W) (hrm : r m = 1) :
    |sieveYm ⌊Real.exp L⌋₊ m (maynardY k F L ⌊Real.exp L⌋₊ W) r -
        (W.totient : ℝ) / W * L * (∏ i ∈ univ.erase m, sieveG (r i) / ((r i).totient : ℝ)) *
          maynardMarginal m F (fun i => Real.log (r i) / L)| ≤
      k * CF * sumInvTotientCoprime ⌊Real.exp L⌋₊ W * sumInvTotientSqTail ⌊Real.exp L⌋₊ D *
          sumInvTotientSq ⌊Real.exp L⌋₊ ^ k +
        K * (C₀ * ((((∏ i, r i) * W : ℕ) : ℝ) / ((∏ i, r i) * W).totient) *
          (1 + ∑ p ∈ ((∏ i, r i) * W).primeFactors, Real.log p / p)) := by
  set M := ⌊Real.exp L⌋₊ with hMdef
  set P := ∏ i, r i with hPdef
  set Q := P * W with hQdef
  set x : Fin k → ℝ := fun i => Real.log (r i) / L with hxdef
  set G : ℝ → ℝ := fun t => F (Function.update x m t) with hGdef
  set a : ℕ → ℝ := fun u => if Squarefree u ∧ u.Coprime Q then 1 / (u.totient : ℝ) else 0
    with hadef
  set cr := ∏ i ∈ univ.erase m, sieveG (r i) * r i / ((r i).totient : ℝ) ^ 2 with hcr
  set E' := C₀ * ((Q : ℝ) / Q.totient) * (1 + ∑ p ∈ Q.primeFactors, Real.log p / p) with hE'
  have hr' := mem_sieveBox.1 hr
  have hrsq : ∀ i, Squarefree (r i) := fun i => (squarefree_prod_iff.1 hsq).1 i
  have hr0 : ∀ i, r i ≠ 0 := fun i => (hrsq i).ne_zero
  have hP0 : P ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hr0 i
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hP0 (by omega))
  have hFs : ∀ x, F x ≠ 0 → ∑ i, x i < 1 := fun x hx =>
    (IsSmoothMaynardProfile.pos_and_sum_lt_one hF hx).2
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  -- Lemma 5.3
  have h1 := abs_sieveYm_sub_le (isSieveSupported_maynardY k F L M W) hWD
    (abs_maynardY_le hCF L M W) hr hsq hrm
  -- the sum over `a` as a one-dimensional weighted sum
  have h2 : ∑ u ∈ Icc 1 M, maynardY k F L M W (Function.update r m u) / (u.totient : ℝ) =
      ∑ u ∈ Icc 1 M, a u * G (Real.log u / L) := by
    refine sum_congr rfl fun u hu => ?_
    have hu1 := mem_Icc.1 hu
    have hupd : (fun i => Real.log ((Function.update r m u i : ℕ) : ℝ) / L) =
        Function.update x m (Real.log u / L) := by
      funext i
      by_cases hi : i = m
      · subst hi
        simp
      · simp [Function.update_of_ne hi, hxdef]
    have hbox : Function.update r m u ∈ sieveBox k M := mem_sieveBox.2 fun i => by
      by_cases hi : i = m
      · subst hi
        simpa using hu1
      · rw [Function.update_of_ne hi]
        exact hr' i
    have hprod := prod_update_of_eq_one hrm u
    have hiff : (Squarefree (u * P) ∧ Nat.Coprime (u * P) W) ↔
        (Squarefree u ∧ u.Coprime Q) := by
      rw [Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left, hQdef, Nat.coprime_mul_iff_right]
      constructor
      · rintro ⟨⟨hc, hu, -⟩, hw, -⟩
        exact ⟨hu, hc, hw⟩
      · rintro ⟨hu, hc, hw⟩
        exact ⟨⟨hc, hu, hsq⟩, hw, hcop⟩
    have hy : maynardY k F L M W (Function.update r m u) =
        if Function.update r m u ∈ sieveBox k M ∧ Squarefree (u * P) ∧
          Nat.Coprime (u * P) W ∧ u * P ≤ M then F (Function.update x m (Real.log u / L))
        else 0 := by
      rw [maynardY, hprod, hupd]
    rw [hy]
    by_cases hc : Squarefree u ∧ u.Coprime Q
    · simp only [hadef, hGdef]
      rw [ite_eq_left hc]
      by_cases hF0 : F (Function.update x m (Real.log u / L)) = 0
      · simp [hF0]
      · have hle : u * P ≤ M := by
          have := prod_le_of_F_ne_zero hFs hL (r := Function.update r m u)
            (fun i => (mem_sieveBox.1 hbox i).1) (by rwa [hupd])
          rwa [hprod] at this
        rw [ite_eq_left ⟨hbox, (hiff.2 hc).1, (hiff.2 hc).2, hle⟩]
        ring
    · simp only [hadef]
      rw [ite_eq_right hc, ite_eq_right fun h => hc (hiff.1 ⟨h.2.1, h.2.2.1⟩)]
      simp
  -- the one-dimensional asymptotic
  have hA : ∀ z : ℝ, 1 ≤ z → z ≤ Real.exp (1 * L) →
      |(∑ u ∈ Icc 1 ⌊z⌋₊, a u) - (Q.totient : ℝ) / Q * Real.log z| ≤ E' := by
    intro z hz _
    have h := hC₀ Q hQ1 z hz
    have hsum : ∑ u ∈ Icc 1 ⌊z⌋₊, a u = ∑ u ∈ Icc 1 ⌊z⌋₊ with u.Coprime Q,
        ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient := by
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      simp only [hadef]
      by_cases hcq : u.Coprime Q
      · by_cases hs : Squarefree u
        · rw [ite_eq_left ⟨hs, hcq⟩, ite_eq_left hcq, moebius_sq_real_of_squarefree hs]
        · rw [ite_eq_right fun h => hs h.1, ite_eq_left hcq,
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
          simp
      · rw [ite_eq_right fun h => hcq h.2, ite_eq_right hcq]
    rw [hsum]
    exact h
  have hE'0 : 0 ≤ E' := (abs_nonneg _).trans (hA 1 le_rfl (by simpa using (hL.le)))
  have h3 := abs_sum_mul_log_div_sub_integral_le hL zero_le_one hA
    (IsSmoothMaynardProfile.contDiff_slice hF x m)
    (fun t ht => IsSmoothMaynardProfile.slice_eq_zero_of_one_le hF x m ht)
  rw [one_mul, ← hMdef] at h3
  have hint : ∫ t in (0 : ℝ)..1, G t = maynardMarginal m F (fun i => Real.log (r i) / L) := by
    simp only [hGdef, maynardMarginal, update_eq_insertCoord]
    rfl
  rw [hint] at h3
  have h3' : |∑ u ∈ Icc 1 M, a u * G (Real.log u / L) - (Q.totient : ℝ) / Q * L *
      maynardMarginal m F (fun i => Real.log (r i) / L)| ≤ E' * K :=
    h3.trans (mul_le_mul_of_nonneg_left (hK x) hE'0)
  -- the algebra `c_r (φ(Q)/Q) = (φ(W)/W) ∏_{i ≠ m} g(rᵢ)/φ(rᵢ)`
  have hm1 : ∀ f : ℕ → ℝ, f 1 = 1 → ∏ i ∈ univ.erase m, f (r i) = ∏ i, f (r i) := fun f hf =>
    prod_erase _ (by rw [hrm, hf])
  have hφP : ((P.totient : ℕ) : ℝ) = ∏ i ∈ univ.erase m, ((r i).totient : ℝ) := by
    rw [hPdef, totient_prod_of_pairwise _ _
      (fun i _ j _ hij => coprime_apply_of_squarefree_prod hsq hij), Nat.cast_prod,
      hm1 (fun n => (n.totient : ℝ)) (by simp)]
  have hPr : ((P : ℕ) : ℝ) = ∏ i ∈ univ.erase m, ((r i : ℕ) : ℝ) := by
    rw [hPdef, Nat.cast_prod, hm1 (fun n => (n : ℝ)) (by simp)]
  have hcc : cr * ((Q.totient : ℝ) / Q) =
      (W.totient : ℝ) / W * ∏ i ∈ univ.erase m, sieveG (r i) / ((r i).totient : ℝ) := by
    rw [hQdef, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul, hφP, hPr, mul_div_mul_comm,
      ← prod_div_distrib, hcr,
      show ∀ A B C : ℝ, A * (B * C) = C * (A * B) from fun A B C => by ring, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    have : (r i : ℝ) ≠ 0 := by exact_mod_cast hr0 i
    have : ((r i).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hr0 i))).ne'
    field_simp
  obtain ⟨hcr0, hcr1⟩ := prod_sieveG_mul_div_totient_sq_mem hrsq (univ.erase m)
  -- combine
  set S := ∑ u ∈ Icc 1 M, maynardY k F L M W (Function.update r m u) / (u.totient : ℝ)
  set Fm := maynardMarginal m F (fun i => Real.log (r i) / L)
  set T := sumInvTotientCoprime M W
  set σD := sumInvTotientSqTail M D
  set σ := sumInvTotientSq M
  have hT0 : 0 ≤ T := sumInvTotientCoprime_nonneg M W
  have hσD0 : 0 ≤ σD := sumInvTotientSqTail_nonneg M D
  have hσ0 : 0 ≤ σ := sumInvTotientSq_nonneg M
  have hX0 : 0 ≤ (k : ℝ) * CF * T * σD * σ ^ k := by positivity
  have hsplit : sieveYm M m (maynardY k F L M W) r -
      (W.totient : ℝ) / W * L * (∏ i ∈ univ.erase m, sieveG (r i) / ((r i).totient : ℝ)) * Fm =
        (sieveYm M m (maynardY k F L M W) r - cr * S) +
          cr * (S - (Q.totient : ℝ) / Q * L * Fm) := by
    linear_combination (L * Fm) * hcc
  rw [hsplit]
  have hb1 : |sieveYm M m (maynardY k F L M W) r - cr * S| ≤ k * CF * T * σD * σ ^ k := by
    refine h1.trans ?_
    calc (k : ℝ) * CF * cr * T * σD * σ ^ k = cr * (k * CF * T * σD * σ ^ k) := by ring
      _ ≤ 1 * (k * CF * T * σD * σ ^ k) := mul_le_mul_of_nonneg_right hcr1 hX0
      _ = _ := one_mul _
  have hb2 : |cr * (S - (Q.totient : ℝ) / Q * L * Fm)| ≤ K * E' := by
    rw [abs_mul, abs_of_nonneg hcr0, h2, mul_comm K]
    calc cr * _ ≤ 1 * (E' * K) := mul_le_mul hcr1 h3' (abs_nonneg _) zero_le_one
      _ = E' * K := one_mul _
  exact (abs_add_le _ _).trans (add_le_add hb1 hb2)

/-- **The error of the one-dimensional sums.** Suppose `n / φ(n) ≤ C₁ (1 + log (1 + log (n + 1)))^c`
for all `n ≥ 1`. For `P ≥ 1` coprime to `W ≥ 1` with `P ≤ e^L`, `L ≥ 0`, the error factor
`(Q/φ(Q)) (1 + ∑_{p ∣ Q} log p / p)` of the modulus `Q = P W` is at most
`41 C₁ 2^c (W/φ(W)) (1 + ∑_{p ∣ W} log p / p) (1 + log (1 + L))^{c+1}`. -/
theorem self_div_totient_mul_le {C₁ : ℝ} {c : ℕ}
    (hC₁ : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) / n.totient ≤ C₁ * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) ^ c)
    {P W : ℕ} (hP : 1 ≤ P) (hW : 1 ≤ W) (hPW : Nat.Coprime P W) {L : ℝ} (hL : 0 ≤ L)
    (hPL : (P : ℝ) ≤ Real.exp L) :
    (((P * W : ℕ) : ℝ) / (P * W).totient) *
        (1 + ∑ p ∈ (P * W).primeFactors, Real.log p / p) ≤
      41 * C₁ * 2 ^ c * ((W : ℝ) / W.totient * (1 + ∑ p ∈ W.primeFactors, Real.log p / p) *
        (1 + Real.log (1 + L)) ^ (c + 1)) := by
  set ℓ := 1 + Real.log (1 + L) with hℓ
  set lamP := 1 + Real.log (1 + Real.log ((P : ℝ) + 1)) with hlamP
  set SW := ∑ p ∈ W.primeFactors, Real.log p / p with hSW
  set SP := ∑ p ∈ P.primeFactors, Real.log p / p with hSP
  have hlogL : 0 ≤ Real.log (1 + L) := Real.log_nonneg (by linarith)
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hlogP : 0 ≤ Real.log ((P : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlam1 : 1 ≤ lamP := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log ((P : ℝ) + 1) by linarith)
    linarith
  have hlamℓ : lamP ≤ 2 * ℓ := by
    have hexp : (P : ℝ) + 1 ≤ Real.exp (L + 1) := by
      rw [Real.exp_add]
      have h1 : 1 ≤ Real.exp L := Real.one_le_exp hL
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      nlinarith
    have hl1 : Real.log ((P : ℝ) + 1) ≤ L + 1 := by
      rw [← Real.log_exp (L + 1)]
      exact Real.log_le_log (by linarith) hexp
    have hl2 : Real.log (1 + Real.log ((P : ℝ) + 1)) ≤ Real.log (2 * (1 + L)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at hl2
    have hl3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    linarith
  have hφW : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφP : (0 : ℝ) < P.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hWW : 0 ≤ (W : ℝ) / W.totient := by positivity
  have hSW0 : 0 ≤ SW := sum_nonneg fun p _ => div_nonneg
    (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hmul : ((P * W : ℕ) : ℝ) / (P * W).totient = ((P : ℝ) / P.totient) * (W / W.totient) := by
    rw [Nat.totient_mul hPW, Nat.cast_mul, Nat.cast_mul]
    field_simp
  have hpf : ∑ p ∈ (P * W).primeFactors, Real.log p / p = SP + SW := by
    rw [Nat.Coprime.primeFactors_mul hPW, sum_union hPW.disjoint_primeFactors]
  have hSPle : SP ≤ 20 * lamP := sum_primeFactors_log_div_le hP
  have hPφ : (P : ℝ) / P.totient ≤ C₁ * (2 * ℓ) ^ c :=
    (hC₁ P hP).trans (by
      have hC₁0 : 0 ≤ C₁ := by
        rcases le_or_gt 0 C₁ with h | hneg
        · exact h
        · have h0 : 0 < (P : ℝ) / P.totient := by positivity
          have : C₁ * lamP ^ c < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
          linarith [hC₁ P hP]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlamℓ c) hC₁0)
  have hsum : 1 + (SP + SW) ≤ 41 * ℓ * (1 + SW) := by nlinarith
  rw [hmul, hpf, pow_succ]
  have hPφ0 : 0 ≤ (P : ℝ) / P.totient := by positivity
  have hPφ' : (P : ℝ) / P.totient ≤ C₁ * (2 ^ c * ℓ ^ c) := by
    rw [← mul_pow]
    exact hPφ
  calc (P : ℝ) / P.totient * (W / W.totient) * (1 + (SP + SW))
      ≤ (C₁ * (2 ^ c * ℓ ^ c)) * (W / W.totient) * (41 * ℓ * (1 + SW)) := by
        gcongr
        exact mul_nonneg (hPφ0.trans hPφ') hWW
    _ = 41 * C₁ * 2 ^ c * ((W : ℝ) / W.totient * (1 + SW) * (ℓ ^ c * ℓ)) := by ring

end MathlibExt.NumberTheory.MaynardSieve
