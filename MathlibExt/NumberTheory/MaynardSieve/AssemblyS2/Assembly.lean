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
import MathlibExt.NumberTheory.MaynardSieve.AssemblyS2.MainSum
import MathlibExt.NumberTheory.MaynardSieve.AssemblyS2.YmApprox
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Basic
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.S2
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Asymptotic
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Mertens
import MathlibExt.NumberTheory.MaynardSieve.Multiplicative.Tails
import Mathlib.Data.Nat.GCD.BigOperators
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import Mathlib.Tactic

/-!
# Maynard's sieve: the asymptotic of `S₂`

For a smooth Maynard profile `F`, an index `m`, Maynard's choice `y_r = F(log r₁ / L, …,
log r_k / L)` on squarefree `r₁ ⋯ r_k` coprime to `W` and the sieve weights `λ_d` built from it,
the quadratic form `Q₂ = ∑_{d, e} λ_d λ_e / ∏ᵢ φ([dᵢ, eᵢ])` over `d_m = e_m = 1` with
`(dᵢ, eⱼ) = 1` for `i ≠ j` satisfies `Q₂ / ((φ(W)/W) L)^{k+1} → J_k^{(m)}(F)`
(`tendsto_sieveQ₂_div`).

The proof combines the diagonalisation of `Q₂` (`abs_sieveS2_sub_le`), the asymptotic of
`y^{(m)}` (`abs_sieveYm_maynardY_sub_le`), the bounds on the sums of `1 / g`
(`sumInvGCoprime_le`, `sumInvGSq_le`, `sumInvGSqTail_le`) and the main sum
(`tendsto_sum_prod_maynardMarginal_sq_div`).

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Lemmas 5.2-5.3 and 6.2-6.3.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset Filter Topology MathlibExt.NumberTheory.GPYMaynard

variable {k : ℕ} {F : (Fin k → ℝ) → ℝ}

private theorem sieveG_nonneg' (n : ℕ) : 0 ≤ sieveG n :=
  prod_nonneg fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith

/-- `∑ 1 / ∏ᵢ g(uᵢ)` over the tuples with `u_m = 1` and `∏ uᵢ` squarefree and coprime to the even
number `W` is at most `(∑_{v ≤ M, (v, W) = 1} μ(v)² / g(v))^{k-1}`. -/
private theorem sum_one_div_prod_sieveG_le {M W : ℕ} (hM : 1 ≤ M) (m : Fin k) :
    ∑ u ∈ sieveBox k M with u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
      1 / ∏ i, sieveG (u i) ≤ sumInvGCoprime M W ^ (k - 1) := by
  set h : Fin k → ℕ → ℝ := fun i v => if i = m then (if v = 1 then 1 else 0) else
    (if v.Coprime W then ((ArithmeticFunction.moebius v : ℤ) : ℝ) ^ 2 / sieveG v else 0)
    with hh
  have hh0 : ∀ i v, 0 ≤ h i v := by
    intro i v
    simp only [hh]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (sieveG_nonneg' _)
    · exact le_rfl
  have hterm : ∀ u ∈ (sieveBox k M).filter
      (fun u => u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W),
      1 / ∏ i, sieveG (u i) = ∏ i, h i (u i) := by
    intro u hu
    obtain ⟨-, hum, hsq, hcop⟩ := mem_filter.mp hu
    rw [one_div, ← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [hh]
    by_cases hi : i = m
    · rw [ite_eq_left hi, hi, hum, ite_eq_left rfl]
      simp [sieveG]
    · rw [ite_eq_right hi, ite_eq_left (Nat.coprime_fintype_prod_left_iff.1 hcop i),
        moebius_sq_real_of_squarefree ((squarefree_prod_iff.1 hsq).1 i), one_div]
  rw [sum_congr rfl hterm]
  calc ∑ u ∈ (sieveBox k M).filter
        (fun u => u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W),
        ∏ i, h i (u i)
      ≤ ∑ u ∈ sieveBox k M, ∏ i, h i (u i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => prod_nonneg fun i _ => hh0 _ _
    _ = ∏ i, ∑ v ∈ Icc 1 M, h i v := (prod_univ_sum _ _).symm
    _ = sumInvGCoprime M W ^ (k - 1) := by
      rw [← mul_prod_erase univ _ (mem_univ m)]
      have h1 : ∑ v ∈ Icc 1 M, h m v = 1 := by
        simp only [hh, ite_eq_left rfl]
        rw [sum_ite_eq']
        simp [hM]
      have h2 : ∀ i ∈ univ.erase m, ∑ v ∈ Icc 1 M, h i v = sumInvGCoprime M W := by
        intro i hi
        simp only [hh, ite_eq_right (ne_of_mem_erase hi)]
        rw [sumInvGCoprime, sum_filter]
      rw [h1, one_mul, prod_congr rfl h2, prod_const, card_erase_of_mem (mem_univ m), card_univ,
        Fintype.card_fin]

/-- The quadratic form `Q₂` of Maynard's smooth choice of `y`, with `M = ⌊e^L⌋`. -/
private noncomputable def qform₂ (k : ℕ) (F : (Fin k → ℝ) → ℝ) (m : Fin k) (L : ℝ) (W : ℕ) :
    ℝ :=
  ∑ d ∈ sieveBox k ⌊Real.exp L⌋₊ with d m = 1,
    ∑ e ∈ sieveBox k ⌊Real.exp L⌋₊ with e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
      sieveLambda ⌊Real.exp L⌋₊ (maynardY k F L ⌊Real.exp L⌋₊ W) d *
        sieveLambda ⌊Real.exp L⌋₊ (maynardY k F L ⌊Real.exp L⌋₊ W) e /
          ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ)

/-- The diagonal form `∑_u (y^{(m)}_u)² / ∏ᵢ g(uᵢ)` of Maynard's smooth choice of `y`. -/
private noncomputable def ymSum (k : ℕ) (F : (Fin k → ℝ) → ℝ) (m : Fin k) (L : ℝ) (W : ℕ) : ℝ :=
  ∑ u ∈ sieveBox k ⌊Real.exp L⌋₊,
    sieveYm ⌊Real.exp L⌋₊ m (maynardY k F L ⌊Real.exp L⌋₊ W) u ^ 2 / ∏ i, sieveG (u i)

/-- The main sum `∑_u ∏_{i ≠ m} (g(uᵢ)/φ(uᵢ)²) F_m(log u / L)²`. -/
private noncomputable def mainSum₂ (k : ℕ) (F : (Fin k → ℝ) → ℝ) (m : Fin k) (L : ℝ) (W : ℕ) :
    ℝ :=
  ∑ u ∈ sieveBox k ⌊Real.exp L⌋₊ with
      u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W,
    (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ) ^ 2) *
      maynardMarginal m F (fun i => Real.log (u i) / L) ^ 2

/-- The error `C₀ (W/φ(W)) (1 + ∑_{p ∣ W} log p / p)` of `∑_{u ≤ x, (u, W) = 1} μ(u)²/φ(u)`. -/
private noncomputable def errW (C₀ : ℝ) (W : ℕ) : ℝ :=
  C₀ * ((W : ℝ) / W.totient) * (1 + ∑ p ∈ W.primeFactors, Real.log p / p)

private theorem sum_primeFactors_log_div_nonneg (Q : ℕ) :
    0 ≤ ∑ p ∈ Q.primeFactors, Real.log p / p :=
  sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

private theorem errW_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (W : ℕ) : 0 ≤ errW C₀ W :=
  mul_nonneg (mul_nonneg hC₀ (by positivity))
    (by linarith [sum_primeFactors_log_div_nonneg W])

private theorem sumInvTotientCoprime_floor_le {C₀ : ℝ}
    (hC₀ : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤ errW C₀ Q)
    {W : ℕ} (hW : 1 ≤ W) {L : ℝ} (hL : 0 < L) :
    sumInvTotientCoprime ⌊Real.exp L⌋₊ W ≤ (W.totient : ℝ) / W * L + errW C₀ W := by
  have hM1 : (1 : ℝ) ≤ (⌊Real.exp L⌋₊ : ℕ) := by
    have : 1 ≤ ⌊Real.exp L⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hL.le)
    exact_mod_cast this
  have h := hC₀ W hW _ hM1
  rw [Nat.floor_natCast] at h
  have hlog : Real.log (⌊Real.exp L⌋₊ : ℕ) ≤ L := by
    have := Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos L).le)
    rwa [Real.log_exp] at this
  have hc : 0 ≤ (W.totient : ℝ) / W := by positivity
  have h' := (le_abs_self _).trans h
  rw [sumInvTotientCoprime]
  nlinarith [mul_le_mul_of_nonneg_left hlog hc]

/-- The diagonalisation of `Q₂` with the explicit bounds on its error terms. -/
private theorem abs_qform₂_sub_ymSum_le {CF : ℝ} (hCF : ∀ x, |F x| ≤ CF) (m : Fin k)
    {C₀ : ℝ}
    (hC₀ : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤ errW C₀ Q)
    {W D : ℕ} {L : ℝ} (hW : 1 ≤ W) (h2W : 2 ∣ W) (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    (hL : 0 < L) (hD : 1 ≤ D) :
    |qform₂ k F m L W - ymSum k F m L W| ≤
      (k : ℝ) ^ 2 * (CF * (1 + k * Real.exp 2 ^ (k + 1))) ^ 2 * Real.exp 3 ^ (k - 1) *
        (6 * Real.exp 6) * Real.exp 6 ^ (k ^ 2) * (1 / (D : ℝ)) *
          ((W.totient : ℝ) / W * L + errW C₀ W) ^ (k + 1) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact m.elim0
  set M := ⌊Real.exp L⌋₊
  set Y := (W.totient : ℝ) / W * L + errW C₀ W with hY
  have hT := sumInvTotientCoprime_floor_le hC₀ hW hL
  have hT0 : 0 ≤ sumInvTotientCoprime M W :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hY0 : 0 ≤ Y := hT0.trans hT
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  set CF' := CF * (1 + k * Real.exp 2 ^ (k + 1)) with hCF'
  have hCF'0 : 0 ≤ CF' := by positivity
  have hymax : ∀ r, |sieveYm M m (maynardY k F L M W) r| ≤ CF' * Y := fun r =>
    (abs_sieveYm_maynardY_le hCF L hWD m r).trans (mul_le_mul_of_nonneg_left hT hCF'0)
  have h := abs_sieveS2_sub_le (isSieveSupported_maynardY k F L M W) hWD h2W m hymax
  have hTg := (sumInvGCoprime_le h2W M).trans
    (mul_le_mul_of_nonneg_left hT (Real.exp_pos 3).le)
  have hTg0 : 0 ≤ sumInvGCoprime M W :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sieveG_nonneg' _)
  have hσD := sumInvGSqTail_le hD M
  have hσ := sumInvGSq_le M
  have hσD0 : 0 ≤ sumInvGSqTail M D := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hσ0 : 0 ≤ sumInvGSq M := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold qform₂ ymSum
  refine h.trans ?_
  calc (k : ℝ) ^ 2 * (CF' * Y) ^ 2 * sumInvGCoprime M W ^ (k - 1) * sumInvGSqTail M D *
        sumInvGSq M ^ (k ^ 2)
      ≤ (k : ℝ) ^ 2 * (CF' * Y) ^ 2 * (Real.exp 3 * Y) ^ (k - 1) * (6 * Real.exp 6 / D) *
        Real.exp 6 ^ (k ^ 2) := by gcongr
    _ = (k : ℝ) ^ 2 * CF' ^ 2 * Real.exp 3 ^ (k - 1) * (6 * Real.exp 6) * Real.exp 6 ^ (k ^ 2) *
        (1 / (D : ℝ)) * Y ^ (k + 1) := by
        rw [show Y ^ (k + 1) = Y ^ 2 * Y ^ (k - 1) by rw [← pow_add]; congr 1; omega,
          mul_pow, mul_pow]
        ring_nf

/-- The replacement of `y^{(m)}` by its main term, with explicit error terms. -/
private theorem abs_ymSum_sub_mainSum₂_le (hF : MaynardSieve.IsSmoothMaynardProfile k F)
    (m : Fin k) {CF K C₀ C₁ CFm : ℝ} {c₁ : ℕ} (hCF : ∀ x, |F x| ≤ CF)
    (hK : ∀ x, ∫ t in (0 : ℝ)..1, |deriv (fun t => F (Function.update x m t)) t| ≤ K)
    (hK0 : 0 ≤ K) (hC₀0 : 0 ≤ C₀)
    (hC₀ : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤ errW C₀ Q)
    (hC₁ : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) / n.totient ≤ C₁ * (1 + Real.log (1 + Real.log ((n : ℝ) + 1))) ^ c₁)
    (hC₁0 : 0 ≤ C₁) (hCFm : ∀ s, |maynardMarginal m F s| ≤ CFm)
    {W D : ℕ} {L : ℝ} (hW : 1 ≤ W) (h2W : 2 ∣ W) (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    (hL : 0 < L) (hD : (1 : ℝ) ≤ D) :
    |ymSum k F m L W - ((W.totient : ℝ) / W * L) ^ 2 * mainSum₂ k F m L W| ≤
      (K * (C₀ * (41 * C₁ * 2 ^ c₁ * ((W : ℝ) / W.totient *
          (1 + ∑ p ∈ W.primeFactors, Real.log p / p) * (1 + Real.log (1 + L)) ^ (c₁ + 1)))) +
        k * CF * ((W.totient : ℝ) / W * L + errW C₀ W) * (4 * Real.exp 4 / D) *
          Real.exp 2 ^ k) *
      (K * (C₀ * (41 * C₁ * 2 ^ c₁ * ((W : ℝ) / W.totient *
          (1 + ∑ p ∈ W.primeFactors, Real.log p / p) * (1 + Real.log (1 + L)) ^ (c₁ + 1)))) +
        k * CF * ((W.totient : ℝ) / W * L + errW C₀ W) * (4 * Real.exp 4 / D) *
          Real.exp 2 ^ k + 2 * ((W.totient : ℝ) / W * L * CFm)) *
      (Real.exp 3 * ((W.totient : ℝ) / W * L + errW C₀ W)) ^ (k - 1) := by
  set M := ⌊Real.exp L⌋₊ with hMdef
  set y := maynardY k F L M W with hydef
  set X := (W.totient : ℝ) / W * L with hXdef
  set Y := X + errW C₀ W with hYdef
  set A := K * (C₀ * (41 * C₁ * 2 ^ c₁ * ((W : ℝ) / W.totient *
    (1 + ∑ p ∈ W.primeFactors, Real.log p / p) * (1 + Real.log (1 + L)) ^ (c₁ + 1))))
    with hAdef
  set B := k * CF * Y * (4 * Real.exp 4 / D) * Real.exp 2 ^ k with hBdef
  set S' := (sieveBox k M).filter
    (fun u => u m = 1 ∧ Squarefree (∏ i, u i) ∧ Nat.Coprime (∏ i, u i) W) with hS'def
  set z : (Fin k → ℕ) → ℝ := fun u => X * (∏ i ∈ univ.erase m, sieveG (u i) /
    ((u i).totient : ℝ)) * maynardMarginal m F (fun i => Real.log (u i) / L) with hzdef
  have hX : 0 < X := mul_pos (div_pos (by exact_mod_cast Nat.totient_pos.mpr hW)
    (by exact_mod_cast hW)) hL
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hCFm0 : 0 ≤ CFm := (abs_nonneg _).trans (hCFm 0)
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_exp hL.le)
  have hT := sumInvTotientCoprime_floor_le hC₀ hW hL
  have hT0 : 0 ≤ sumInvTotientCoprime M W :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hY0 : 0 ≤ Y := hT0.trans hT
  have hΛ0 : 0 ≤ (W : ℝ) / W.totient * (1 + ∑ p ∈ W.primeFactors, Real.log p / p) *
      (1 + Real.log (1 + L)) ^ (c₁ + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith [sum_primeFactors_log_div_nonneg W]))
      (pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + L by linarith)]) _)
  have hA0 : 0 ≤ A := mul_nonneg hK0 (mul_nonneg hC₀0 (mul_nonneg (by positivity) hΛ0))
  have hB0 : 0 ≤ B := by
    have : (0 : ℝ) < D := by linarith
    positivity
  -- the support of `y^{(m)}`
  have hRS : ymSum k F m L W = ∑ u ∈ S', sieveYm M m y u ^ 2 / ∏ i, sieveG (u i) := by
    unfold ymSum
    refine (sum_filter_of_ne fun u _ hu => ?_).symm
    have h0 : sieveYm M m y u ≠ 0 := fun h => hu (by rw [h]; ring)
    obtain ⟨-, hsq, hcop, -, hum⟩ := sieveYm_support (isSieveSupported_maynardY k F L M W) h0
    exact ⟨hum, hsq, hcop⟩
  -- the approximation of `y^{(m)}`
  have hpt : ∀ u ∈ S', |sieveYm M m y u - z u| ≤ A + B := by
    intro u hu
    obtain ⟨hbox, hum, hsq, hcop⟩ := mem_filter.mp hu
    by_cases hP : ∏ i, u i ≤ M
    · have h := abs_sieveYm_maynardY_sub_le hF hC₀ hK hCF hL hW hWD hbox hsq hcop hum
      have hσD : sumInvTotientSqTail M D ≤ 4 * Real.exp 4 / D := by
        refine sum_moebius_sq_div_totient_sq_le_of_lt hD fun s hs => ?_
        obtain ⟨hs1, hs2⟩ := mem_filter.mp hs
        exact ⟨(mem_Icc.mp hs1).1, fun p hp => by exact_mod_cast hs2 p hp⟩
      have hσ : sumInvTotientSq M ≤ Real.exp 2 := sum_moebius_sq_div_totient_sq_le _
      have hσD0 : 0 ≤ sumInvTotientSqTail M D :=
        sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      have hσ0 : 0 ≤ sumInvTotientSq M :=
        sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
      have b1 : (k : ℝ) * CF * sumInvTotientCoprime M W * sumInvTotientSqTail M D *
          sumInvTotientSq M ^ k ≤ B := by
        simp only [hBdef]
        gcongr
      have hP1 : 1 ≤ ∏ i, u i := Nat.one_le_iff_ne_zero.mpr
        (prod_ne_zero_iff.mpr fun i _ => ((squarefree_prod_iff.1 hsq).1 i).ne_zero)
      have hPL : ((∏ i, u i : ℕ) : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr hP).trans (Nat.floor_le (Real.exp_pos L).le)
      have hC := self_div_totient_mul_le hC₁ hP1 hW hcop hL.le hPL
      have b2 : K * (C₀ * ((((∏ i, u i) * W : ℕ) : ℝ) / ((∏ i, u i) * W).totient) *
          (1 + ∑ p ∈ ((∏ i, u i) * W).primeFactors, Real.log p / p)) ≤ A := by
        simp only [hAdef]
        rw [mul_assoc C₀]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hC₀0) hK0
      have : sieveYm M m y u - z u = sieveYm ⌊Real.exp L⌋₊ m (maynardY k F L ⌊Real.exp L⌋₊ W) u -
          (W.totient : ℝ) / W * L * (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ)) *
            maynardMarginal m F (fun i => Real.log (u i) / L) := rfl
      rw [this]
      linarith
    · have hy0 : sieveYm M m y u = 0 := by
        by_contra h0
        exact hP (sieveYm_support (isSieveSupported_maynardY k F L M W) h0).2.2.2.1
      have hz0 : z u = 0 := by
        have : maynardMarginal m F (fun i => Real.log (u i) / L) = 0 := by
          by_contra h0
          exact hP (prod_le_of_maynardMarginal_ne_zero hF hL
            (fun i => (mem_sieveBox.mp hbox i).1) hum h0)
        simp only [hzdef, this, mul_zero]
      rw [hy0, hz0, sub_zero, abs_zero]
      exact add_nonneg hA0 hB0
  have hzle : ∀ u ∈ S', |z u| ≤ X * CFm := by
    intro u hu
    obtain ⟨-, -, hsq, -⟩ := mem_filter.mp hu
    obtain ⟨h0, h1⟩ := prod_sieveG_div_totient_mem (squarefree_prod_iff.1 hsq).1 (univ.erase m)
    simp only [hzdef]
    rw [abs_mul, abs_mul, abs_of_pos hX, abs_of_nonneg h0]
    have := mul_le_mul (mul_le_mul_of_nonneg_left h1 hX.le)
      (hCFm (fun i => Real.log (u i) / L)) (abs_nonneg _) (by linarith)
    linarith
  have hG : ∀ u ∈ S', 0 < ∏ i, sieveG (u i) := by
    intro u hu
    obtain ⟨-, -, -, hcop⟩ := mem_filter.mp hu
    exact prod_pos fun i _ => sieveG_pos_of_coprime h2W (Nat.coprime_fintype_prod_left_iff.1 hcop i)
  -- the main term
  have hV : ∑ u ∈ S', z u ^ 2 / ∏ i, sieveG (u i) = X ^ 2 * mainSum₂ k F m L W := by
    unfold mainSum₂
    rw [mul_sum]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨-, hum, hsq, hcop⟩ := mem_filter.mp hu
    have hgpos : ∀ i, 0 < sieveG (u i) := fun i =>
      sieveG_pos_of_coprime h2W (Nat.coprime_fintype_prod_left_iff.1 hcop i)
    have hφ : ∀ i, (0 : ℝ) < (u i).totient := fun i => by
      exact_mod_cast Nat.totient_pos.mpr
        (Nat.pos_of_ne_zero ((squarefree_prod_iff.1 hsq).1 i).ne_zero)
    have hGm : ∏ i, sieveG (u i) = ∏ i ∈ univ.erase m, sieveG (u i) :=
      (prod_erase _ (by rw [hum]; simp [sieveG])).symm
    have hfac : ∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ) ^ 2 =
        (∏ i ∈ univ.erase m, sieveG (u i) / ((u i).totient : ℝ)) ^ 2 /
          ∏ i ∈ univ.erase m, sieveG (u i) := by
      rw [← prod_pow, ← prod_div_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := (hgpos i).ne'
      have := (hφ i).ne'
      field_simp
    simp only [hzdef]
    rw [hGm, hfac]
    ring
  -- combine
  rw [hRS, ← hV, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hTg := (sumInvGCoprime_le h2W M).trans (mul_le_mul_of_nonneg_left hT (Real.exp_pos 3).le)
  have hTg0 : 0 ≤ sumInvGCoprime M W :=
    sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sieveG_nonneg' _)
  have hAB : 0 ≤ (A + B) * (A + B + 2 * (X * CFm)) := by
    have : 0 ≤ X * CFm := mul_nonneg hX.le hCFm0
    positivity
  calc ∑ u ∈ S', |sieveYm M m y u ^ 2 / ∏ i, sieveG (u i) - z u ^ 2 / ∏ i, sieveG (u i)|
      ≤ ∑ u ∈ S', (A + B) * (A + B + 2 * (X * CFm)) * (1 / ∏ i, sieveG (u i)) := by
        refine sum_le_sum fun u hu => ?_
        have hGu := hG u hu
        have h1 := hpt u hu
        have h2 := hzle u hu
        rw [← sub_div, abs_div, abs_of_pos hGu, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ hGu.le
        have : sieveYm M m y u ^ 2 - z u ^ 2 =
            (sieveYm M m y u - z u) * ((sieveYm M m y u - z u) + 2 * z u) := by ring
        rw [this, abs_mul]
        refine mul_le_mul h1 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (add_nonneg hA0 hB0)
        rw [abs_mul, abs_two]
        linarith
    _ = (A + B) * (A + B + 2 * (X * CFm)) * ∑ u ∈ S', 1 / ∏ i, sieveG (u i) := by rw [mul_sum]
    _ ≤ (A + B) * (A + B + 2 * (X * CFm)) * sumInvGCoprime M W ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (sum_one_div_prod_sieveG_le hM1 m) hAB
    _ ≤ (A + B) * (A + B + 2 * (X * CFm)) * (Real.exp 3 * Y) ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTg0 hTg _) hAB

/-- **Maynard's `S₂` asymptotic for the quadratic form.** Let `F` be a smooth Maynard profile and
`m : Fin k`; let `W(N) ≥ 1` be even and divisible by every prime `p ≤ D(N)`, with `D(N) → ∞`, and
let `L(N) > 0`. Suppose that for every `a`,
`(W/φ(W)) (1 + ∑_{p ∣ W} log p / p) (1 + log (1 + L))^a / ((φ(W)/W) L) → 0`. With `M = ⌊e^L⌋`
and Maynard's `y_r = F(log r / L)`, the quadratic form `∑_{d, e} λ_d λ_e / ∏ᵢ φ([dᵢ, eᵢ])` over
`d_m = e_m = 1` with `(dᵢ, eⱼ) = 1` for `i ≠ j`, divided by `((φ(W)/W) L)^{k+1}`, tends to
`J_k^{(m)}(F)` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Lemma 5.2 and
Lemma 6.3). -/
theorem tendsto_sieveQ₂_div {k : ℕ} {F : (Fin k → ℝ) → ℝ}
    (hF : MathlibExt.NumberTheory.MaynardSieve.IsSmoothMaynardProfile k F) (m : Fin k)
    {W D : ℕ → ℕ} {L : ℕ → ℝ} (hW : ∀ N, 1 ≤ W N) (h2W : ∀ N, 2 ∣ W N)
    (hWD : ∀ N p, p.Prime → p ≤ D N → p ∣ W N) (hD : Tendsto D atTop atTop)
    (hL : ∀ N, 0 < L N)
    (hE : ∀ a : ℕ, Tendsto (fun N => (W N : ℝ) / (W N).totient *
        (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) * (1 + Real.log (1 + L N)) ^ a /
          (((W N).totient : ℝ) / W N * L N)) atTop (𝓝 0)) :
    Tendsto (fun N =>
      (∑ d ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with d m = 1,
        ∑ e ∈ sieveBox k ⌊Real.exp (L N)⌋₊ with e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
          sieveLambda ⌊Real.exp (L N)⌋₊ (maynardY k F (L N) ⌊Real.exp (L N)⌋₊ (W N)) d *
            sieveLambda ⌊Real.exp (L N)⌋₊ (maynardY k F (L N) ⌊Real.exp (L N)⌋₊ (W N)) e /
              ∏ i, ((Nat.lcm (d i) (e i)).totient : ℝ)) /
        (((W N).totient : ℝ) / W N * L N) ^ (k + 1)) atTop (𝓝 (maynardJ k m F)) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h => by subst h; exact m.elim0
  obtain ⟨C₀, hC₀⟩ := abs_sum_moebius_sq_div_totient_sub_le
  obtain ⟨CF, hCF⟩ := IsSmoothMaynardProfile.exists_abs_le hF
  obtain ⟨K, hK⟩ := IsSmoothMaynardProfile.exists_slice_variation_le hF m
  obtain ⟨CFm, hCFm⟩ := IsSmoothMaynardProfile.exists_abs_maynardMarginal_le hF m
  obtain ⟨C₁, c₁, hC₁⟩ := exists_self_div_totient_le
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  have hCFm0 : 0 ≤ CFm := (abs_nonneg _).trans (hCFm 0)
  have hK0 : 0 ≤ K := (intervalIntegral.integral_nonneg zero_le_one
    (fun t _ => abs_nonneg _)).trans (hK 0)
  have hC₁0 : 0 ≤ C₁ := by
    rcases le_or_gt 0 C₁ with h | hneg
    · exact h
    · have h1 := hC₁ 1 le_rfl
      have h0 : (0 : ℝ) < ((1 : ℕ) : ℝ) / ((1 : ℕ).totient : ℝ) := by simp
      have hpos : (0 : ℝ) < (1 + Real.log (1 + Real.log (((1 : ℕ) : ℝ) + 1))) ^ c₁ := by
        have : 0 ≤ Real.log (1 + Real.log (((1 : ℕ) : ℝ) + 1)) :=
          Real.log_nonneg (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ ((1 : ℕ) : ℝ) + 1 by norm_num)
            linarith)
        positivity
      have : C₁ * (1 + Real.log (1 + Real.log (((1 : ℕ) : ℝ) + 1))) ^ c₁ < 0 :=
        mul_neg_of_neg_of_pos hneg hpos
      exact absurd (h0.trans_le h1) (not_lt.mpr this.le)
  have hC₀' : ∀ Q : ℕ, 1 ≤ Q → ∀ x : ℝ, 1 ≤ x →
      |∑ u ∈ Icc 1 ⌊x⌋₊ with u.Coprime Q,
          ((ArithmeticFunction.moebius u : ℤ) : ℝ) ^ 2 / u.totient -
        ((Q.totient : ℝ) / Q) * Real.log x| ≤ errW |C₀| Q := by
    intro Q hQ x hx
    refine (hC₀ Q hQ x hx).trans ?_
    have h1 : 0 ≤ (Q : ℝ) / Q.totient := by positivity
    have h2 : 0 ≤ 1 + ∑ p ∈ Q.primeFactors, Real.log p / p := by
      linarith [sum_primeFactors_log_div_nonneg Q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) h1) h2
  -- notation
  set X : ℕ → ℝ := fun N => ((W N).totient : ℝ) / W N * L N with hXdef
  set E : ℕ → ℝ := fun N => errW |C₀| (W N) with hEdef
  set Λ : ℕ → ℝ := fun N => (W N : ℝ) / (W N).totient *
    (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) * (1 + Real.log (1 + L N)) ^ (c₁ + 1)
    with hΛdef
  set A : ℕ → ℝ := fun N => K * (|C₀| * (41 * C₁ * 2 ^ c₁ * Λ N)) with hAdef
  set B : ℕ → ℝ := fun N => k * CF * (X N + E N) * (4 * Real.exp 4 / D N) * Real.exp 2 ^ k
    with hBdef
  set K1 : ℝ := (k : ℝ) ^ 2 * (CF * (1 + k * Real.exp 2 ^ (k + 1))) ^ 2 *
    Real.exp 3 ^ (k - 1) * (6 * Real.exp 6) * Real.exp 6 ^ (k ^ 2) with hK1def
  set Bnd : ℕ → ℝ := fun N => K1 * (1 / D N) * (1 + E N / X N) ^ (k + 1) +
    ((A N + B N) / X N) * ((A N + B N) / X N + 2 * CFm) * Real.exp 3 ^ (k - 1) *
      (1 + E N / X N) ^ (k - 1) with hBnddef
  have hX : ∀ N, 0 < X N := fun N => mul_pos (div_pos
    (by exact_mod_cast Nat.totient_pos.mpr (hW N)) (by exact_mod_cast hW N)) (hL N)
  have hDev : ∀ᶠ N in atTop, (1 : ℝ) ≤ D N := by
    filter_upwards [hD.eventually_ge_atTop 1] with N hN
    exact_mod_cast hN
  have hkey : ∀ᶠ N in atTop, |qform₂ k F m (L N) (W N) / X N ^ (k + 1) -
      mainSum₂ k F m (L N) (W N) / X N ^ (k - 1)| ≤ Bnd N := by
    filter_upwards [hDev, hD.eventually_ge_atTop 1] with N hN hN'
    have hXN := hX N
    have h1 := abs_qform₂_sub_ymSum_le hCF m hC₀' (hW N) (h2W N) (hWD N) (hL N)
      hN'
    have h2 := abs_ymSum_sub_mainSum₂_le hF m hCF hK hK0 (abs_nonneg C₀) hC₀' hC₁ hC₁0 hCFm
      (hW N) (h2W N) (hWD N) (hL N) hN
    have h1' : |qform₂ k F m (L N) (W N) - ymSum k F m (L N) (W N)| ≤
        K1 * (1 / (D N : ℝ)) * (X N + E N) ^ (k + 1) := h1
    have h2' : |ymSum k F m (L N) (W N) - X N ^ 2 * mainSum₂ k F m (L N) (W N)| ≤
        (A N + B N) * (A N + B N + 2 * (X N * CFm)) * (Real.exp 3 * (X N + E N)) ^ (k - 1) :=
      h2
    have hXk : X N ^ (k + 1) = X N ^ 2 * X N ^ (k - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow : ∀ j : ℕ, (X N + E N) ^ j = X N ^ j * (1 + E N / X N) ^ j := fun j => by
      rw [← mul_pow]
      congr 1
      field_simp
    have hsplit : qform₂ k F m (L N) (W N) / X N ^ (k + 1) -
        mainSum₂ k F m (L N) (W N) / X N ^ (k - 1) =
          ((qform₂ k F m (L N) (W N) - ymSum k F m (L N) (W N)) +
            (ymSum k F m (L N) (W N) - X N ^ 2 * mainSum₂ k F m (L N) (W N))) /
              X N ^ (k + 1) := by
      rw [hXk]
      field_simp
      ring
    rw [hsplit, abs_div, abs_of_pos (pow_pos hXN _), div_le_iff₀ (pow_pos hXN _)]
    refine (abs_add_le _ _).trans ((add_le_add h1' h2').trans (le_of_eq ?_))
    simp only [hBnddef]
    rw [mul_pow (Real.exp 3), hpow, hpow, hXk]
    field_simp
  have hBnd : Tendsto Bnd atTop (𝓝 0) := by
    have hEX : Tendsto (fun N => E N / X N) atTop (𝓝 0) := by
      have := (hE 0).const_mul |C₀|
      rw [mul_zero] at this
      refine this.congr fun N => ?_
      simp only [hEdef, hXdef, errW]
      rw [pow_zero, mul_one]
      ring
    have hΛX : Tendsto (fun N => Λ N / X N) atTop (𝓝 0) := (hE (c₁ + 1)).congr fun N => rfl
    have hD1 : Tendsto (fun N => 1 / (D N : ℝ)) atTop (𝓝 0) := by
      have := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD)
      simpa [Function.comp_def, one_div] using this
    have hABX : Tendsto (fun N => (A N + B N) / X N) atTop (𝓝 0) := by
      have h1 := hΛX.const_mul (K * (|C₀| * (41 * C₁ * 2 ^ c₁)))
      have h2 := (((tendsto_const_nhds (x := (1 : ℝ))).add hEX).mul hD1).const_mul
        ((k : ℝ) * CF * (4 * Real.exp 4) * Real.exp 2 ^ k)
      have := h1.add h2
      simp only [mul_zero, add_zero] at this
      refine this.congr fun N => ?_
      have hXN := (hX N).ne'
      simp only [hAdef, hBdef]
      field_simp
    have h1 : Tendsto (fun N => K1 * (1 / D N) * (1 + E N / X N) ^ (k + 1)) atTop
        (𝓝 (K1 * 0 * (1 + 0) ^ (k + 1))) :=
      (hD1.const_mul K1).mul ((tendsto_const_nhds.add hEX).pow _)
    have h2 : Tendsto (fun N => ((A N + B N) / X N) * ((A N + B N) / X N + 2 * CFm) *
        Real.exp 3 ^ (k - 1) * (1 + E N / X N) ^ (k - 1)) atTop
        (𝓝 (0 * (0 + 2 * CFm) * Real.exp 3 ^ (k - 1) * (1 + 0) ^ (k - 1))) :=
      ((hABX.mul (hABX.add tendsto_const_nhds)).mul tendsto_const_nhds).mul
        ((tendsto_const_nhds.add hEX).pow _)
    have := h1.add h2
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  have hfin : Tendsto (fun N => qform₂ k F m (L N) (W N) / X N ^ (k + 1) -
      mainSum₂ k F m (L N) (W N) / X N ^ (k - 1)) atTop (𝓝 0) :=
    squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hkey) hBnd
  have hE0 : Tendsto (fun N => (W N : ℝ) / (W N).totient *
      (1 + ∑ p ∈ (W N).primeFactors, Real.log p / p) / (((W N).totient : ℝ) / W N * L N))
      atTop (𝓝 0) := (hE 0).congr fun N => by rw [pow_zero, mul_one]
  have hMain := tendsto_sum_prod_maynardMarginal_sq_div hF m hW h2W hWD hD hL hE0
  have := hMain.add hfin
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun N => ?_)
  change mainSum₂ k F m (L N) (W N) / X N ^ (k - 1) +
    (qform₂ k F m (L N) (W N) / X N ^ (k + 1) - mainSum₂ k F m (L N) (W N) / X N ^ (k - 1)) =
      qform₂ k F m (L N) (W N) / X N ^ (k + 1)
  ring

end MathlibExt.NumberTheory.MaynardSieve
