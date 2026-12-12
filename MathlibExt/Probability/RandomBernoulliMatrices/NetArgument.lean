/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Transfer
public import MathlibExt.Probability.RandomBernoulliMatrices.Compressible
public import MathlibExt.Probability.RandomBernoulliMatrices.Distance
public import MathlibExt.Probability.RandomBernoulliMatrices.Rounding
public import MathlibExt.Probability.RandomBernoulliMatrices.Lattice
public import MathlibExt.Probability.RandomBernoulliMatrices.Averaging.Theorem
public import MathlibExt.Probability.RandomBernoulliMatrices.NetArgument.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# The net argument of the proof of Theorem A

Section 5 of the paper: each dyadic level of the threshold of the random normal has
exponentially small probability.

Write `n = m + 1` and let `Y` be the unit normal to the first `m` columns of `B + s J`. If `Y`
is incompressible with threshold `θ = 𝒯_p(Y, L) ∈ (T/2, T]`, then the vector `(√n / θ) Y`
has an integer approximation `y'` (Lemma 5.2) which, after a permutation from a family of
`Cⁿ` permutations (Corollary 5.4), lies in the admissible set `𝒜(n, δ, ν, T)` (Lemma 5.5)
and has Lévy concentration at least `L_c / N` at scale `√n`, where `N = ⌊ν / T⌋ - 1`. By
Corollary 4.3 (applied with `ε / 2`) there are at most `e^{-M n} (K N)ⁿ` such points of
`𝒜(n, δ, ν, T)`. Each `y'` keeps the small-ball estimates of `(√n / θ) Y`, so by tensorization
the transposed first `m` columns map `y'` to a short vector with probability at most
`(C L T)^m`; on the event that the centered matrix has operator norm `O(√n)`, the vector `y'`
is indeed mapped to a vector of length `O(n)`. Summing over the net gives the bound
`2⁻ⁿ + √n 2⁻ⁿ / K`.

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

/-- Rounding at the threshold (the vector `𝐲(p, x, L, s)` of the paper): if `θ = 𝒯_p(x, L)` is
positive, the vector `(√n / θ) x` has an integer approximation `y'` in `ℓ∞` whose shifted
small-ball probabilities at scales `ε ≥ √n` are at most `C (1 + C) (L θ / √n) ε`, whose
concentration at scale `√n` is at least `c L θ`, and whose coordinate sum is within `C √n` of
that of `(√n / θ) x`. Here `C` and `c` are the constants of the randomized rounding lemma
(Lemma 5.2 of the paper), passed as the hypothesis `hround`. -/
private theorem exists_round_threshold {n : ℕ} {p Cr cr L s θ : ℝ}
    (hround : ∀ (y : Fin n → ℝ) (L' a : ℝ), 0 < L' →
        (∀ t, Real.sqrt n ≤ t → smallBall p y a t ≤ L' * t) →
        ∃ y' : Fin n → ℤ, (∀ i, |y i - y' i| ≤ 1) ∧
          (∀ t, Real.sqrt n ≤ t → smallBall p (fun i => (y' i : ℝ)) a t ≤ Cr * L' * t) ∧
          cr * levyConc p y (Real.sqrt n) ≤ levyConc p (fun i => (y' i : ℝ)) (Real.sqrt n) ∧
          |∑ i, y i - ∑ i, (y' i : ℝ)| ≤ Cr * Real.sqrt n)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hn : 1 ≤ n) (hCr : 0 ≤ Cr) (hcr : 0 ≤ cr) (hL : 1 ≤ L)
    (hs : |s| ≤ 1) (x : Fin n → ℝ) (hθ : threshold p x L = θ) (hθpos : 0 < θ) :
    ∃ y' : Fin n → ℤ, (∀ i, |Real.sqrt n / θ * x i - y' i| ≤ 1) ∧
      (∀ ε, Real.sqrt n ≤ ε →
        smallBall p (fun i => (y' i : ℝ)) (-(s * ∑ i, (y' i : ℝ))) ε ≤
          Cr * (1 + Cr) * (L * θ / Real.sqrt n) * ε) ∧
      cr * (L * θ) ≤ levyConc p (fun i => (y' i : ℝ)) (Real.sqrt n) ∧
      |∑ i, Real.sqrt n / θ * x i - ∑ i, (y' i : ℝ)| ≤ Cr * Real.sqrt n := by
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  set c : ℝ := Real.sqrt n / θ with hc
  have hcpos : 0 < c := div_pos hsqrt hθpos
  set y : Fin n → ℝ := fun i => c * x i with hy
  -- The concentration of `y` at scale `t` is that of `x` at scale `t / c`.
  have hconc : ∀ t, levyConc p y t = levyConc p x (t / c) := by
    intro t
    have h := levyConc_smul (p := p) x hcpos.ne' (t / c)
    rwa [abs_of_pos hcpos, mul_div_cancel₀ _ hcpos.ne'] at h
  set a : ℝ := -(s * ∑ i, y i) with ha
  have hball : ∀ t, Real.sqrt n ≤ t → smallBall p y a t ≤ (L * θ / Real.sqrt n) * t := by
    intro t ht
    have htc : θ ≤ t / c := by
      rw [hc, div_div_eq_mul_div, le_div_iff₀ hsqrt]
      nlinarith
    have htc0 : 0 < t / c := lt_of_lt_of_le hθpos htc
    calc smallBall p y a t ≤ levyConc p y t := smallBall_le_levyConc hp₀ hp₁ y a t
      _ = levyConc p x (t / c) := hconc t
      _ ≤ L * max (t / c) (threshold p x L) := levyConc_le_mul_max_threshold hp₀ hp₁ x hL htc0
      _ = L * (t / c) := by rw [hθ, max_eq_left htc]
      _ = (L * θ / Real.sqrt n) * t := by rw [hc]; field_simp
  obtain ⟨y', h₁, h₂, h₃, h₄⟩ := hround y (L * θ / Real.sqrt n) a (by positivity) hball
  refine ⟨y', h₁, fun ε hε => ?_, ?_, h₄⟩
  · have hd : |a - -(s * ∑ i, (y' i : ℝ))| ≤ Cr * Real.sqrt n := by
      rw [ha, show -(s * ∑ i, y i) - -(s * ∑ i, (y' i : ℝ)) =
        s * -(∑ i, y i - ∑ i, (y' i : ℝ)) by ring, abs_mul, abs_neg]
      calc |s| * |∑ i, y i - ∑ i, (y' i : ℝ)| ≤ 1 * (Cr * Real.sqrt n) :=
            mul_le_mul hs h₄ (abs_nonneg _) zero_le_one
        _ = Cr * Real.sqrt n := one_mul _
    calc smallBall p (fun i => (y' i : ℝ)) (-(s * ∑ i, (y' i : ℝ))) ε
        ≤ smallBall p (fun i => (y' i : ℝ)) a (ε + Cr * Real.sqrt n) :=
          smallBall_le_smallBall_add hp₀ hp₁ _ hd
      _ ≤ Cr * (L * θ / Real.sqrt n) * (ε + Cr * Real.sqrt n) :=
          h₂ _ (by nlinarith [Real.sqrt_nonneg (n : ℝ)])
      _ ≤ Cr * (L * θ / Real.sqrt n) * ((1 + Cr) * ε) := by
          gcongr
          nlinarith
      _ = Cr * (1 + Cr) * (L * θ / Real.sqrt n) * ε := by ring
  · have hθx : L * θ ≤ levyConc p x θ := by
      have h := mul_threshold_le_levyConc hp₀ hp₁ x (by linarith) (hθ ▸ hθpos)
      rwa [hθ] at h
    have hyθ : levyConc p y (Real.sqrt n) = levyConc p x θ := by
      rw [hconc, hc]
      congr 1
      field_simp
    calc cr * (L * θ) ≤ cr * levyConc p x θ := mul_le_mul_of_nonneg_left hθx hcr
      _ = cr * levyConc p y (Real.sqrt n) := by rw [hyθ]
      _ ≤ _ := h₃

/-- On the event that the centered matrix `boolMat w - p J` has operator norm at most
`C √n`, an integer vector `y'` within `1` in `ℓ∞` (and within `C' √n` in coordinate sum) of a
multiple of a vector `X` killed by `boolMat w + s J` is mapped to a vector of length at most
`(C + C') n`. -/
private theorem norm_shifted_int_le {m n : ℕ} {s p Cop Cr c : ℝ} (w : Fin m × Fin n → Bool)
    (hgood : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(boolMat w - constMat p).toEuclideanLin x‖ ≤ Cop * Real.sqrt n * ‖x‖)
    (hsp : |s + p| ≤ 1) (hmn : m ≤ n) (hCop : 0 ≤ Cop)
    (X : EuclideanSpace ℝ (Fin n)) (hX : (boolMat w + constMat s).toEuclideanLin X = 0)
    (y' : Fin n → ℤ) (h₁ : ∀ i, |c * X i - y' i| ≤ 1)
    (h₂ : |∑ i, c * X i - ∑ i, (y' i : ℝ)| ≤ Cr * Real.sqrt n) :
    ‖(boolMat w + constMat s).toEuclideanLin (WithLp.toLp 2 fun i => (y' i : ℝ))‖ ≤
      (Cop + Cr) * n := by
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (y' i : ℝ) with hu
  set z : EuclideanSpace ℝ (Fin n) := c • X - u with hz
  have hAu : (boolMat w + constMat s).toEuclideanLin u =
      -(boolMat w + constMat s).toEuclideanLin z := by
    rw [hz, map_sub, map_smul, hX, smul_zero, zero_sub, neg_neg]
  have hzi : ∀ i, z i = c * X i - y' i := by
    intro i
    simp [hz, hu]
  have hz₁ : ∀ i, |z i| ≤ 1 := fun i => by rw [hzi]; exact h₁ i
  have hzsum : |∑ i, z i| ≤ Cr * Real.sqrt n := by
    simp_rw [hzi]
    rw [sum_sub_distrib]
    exact h₂
  have hsplit : (boolMat w + constMat s).toEuclideanLin z =
      (boolMat w - constMat p).toEuclideanLin z + (constMat (s + p)).toEuclideanLin z := by
    rw [shifted_eq_centered_add w s p, map_add, LinearMap.add_apply]
  have hznorm : ‖z‖ ≤ Real.sqrt n := by
    simpa using norm_le_sqrt_card_of_abs_le_one hz₁
  have hsqm : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [hAu, norm_neg, hsplit]
  calc ‖(boolMat w - constMat p).toEuclideanLin z + (constMat (s + p)).toEuclideanLin z‖
      ≤ ‖(boolMat w - constMat p).toEuclideanLin z‖ + ‖(constMat (s + p)).toEuclideanLin z‖ :=
        norm_add_le _ _
    _ ≤ Cop * Real.sqrt n * Real.sqrt n + 1 * Real.sqrt n * (Cr * Real.sqrt n) := by
        refine add_le_add ((hgood z).trans ?_) ?_
        · exact mul_le_mul_of_nonneg_left hznorm (by positivity)
        · rw [norm_constMat_toEuclideanLin, Fintype.card_fin]
          gcongr
    _ = (Cop + Cr) * n := by
        rw [show Cop * Real.sqrt n * Real.sqrt n + 1 * Real.sqrt n * (Cr * Real.sqrt n) =
          (Cop + Cr) * (Real.sqrt n * Real.sqrt n) by ring, hsq]

/-- The union over a family of permutations of the permuted copies of a finite set of integer
vectors has at most `#perms * #D` elements. -/
private theorem card_biUnion_image_comp_le {n : ℕ} (perms : Finset (Equiv.Perm (Fin n)))
    (D : Finset (Fin n → ℤ)) :
    #(perms.biUnion fun σ => D.image fun u => u ∘ σ.symm) ≤ #perms * #D := by
  calc #(perms.biUnion fun σ => D.image fun u => u ∘ σ.symm)
      ≤ ∑ σ ∈ perms, #(D.image fun u => u ∘ σ.symm) := card_biUnion_le
    _ ≤ ∑ _σ ∈ perms, #D := sum_le_sum fun _ _ => card_image_le
    _ = #perms * #D := by rw [sum_const, smul_eq_mul]

/-- The final estimate of the net argument: with `exp M ≥ 4 C_Π K_A B L`, `N T ≤ 1` and
`1 / T ≤ √n 2ⁿ / K`, the union bound `C_Πⁿ e^{-M n} (K_A N)ⁿ (B L T)^m` over the net is at most
`2⁻ⁿ √n / K`, where `n = m + 1`. -/
private theorem net_sum_le {m : ℕ} {Cπ KA B L M T N K : ℝ} (hCπ : 0 < Cπ) (hKA : 1 ≤ KA)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hT : 0 < T) (hN : 0 ≤ N) (hK : 0 < K) (hNT : N * T ≤ 1)
    (hTK : 1 / T ≤ Real.sqrt (m + 1 : ℕ) * 2 ^ (m + 1) / K)
    (hM : 4 * Cπ * KA * B * L ≤ Real.exp M) :
    Cπ ^ (m + 1) * (Real.exp (-(M * (m + 1 : ℕ))) * (KA * N) ^ (m + 1)) * (B * L * T) ^ m ≤
      (1 / 2) ^ (m + 1) * (Real.sqrt (m + 1 : ℕ) / K) := by
  have hBL : 1 ≤ B * L := by nlinarith
  have he : Real.exp (-(M * (m + 1 : ℕ))) = Real.exp (-M) ^ (m + 1) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hq : 2 * Cπ * KA * B * L * Real.exp (-M) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos M)]
    linarith
  have h1 : (KA * N) ^ (m + 1) * (B * L * T) ^ m ≤ (KA * (B * L)) ^ (m + 1) * (1 / T) := by
    have hNle : N ≤ 1 / T := by rw [le_div_iff₀ hT]; exact hNT
    have hNT0 : 0 ≤ N * T := by positivity
    rw [show (KA * N) ^ (m + 1) * (B * L * T) ^ m =
      KA ^ (m + 1) * (B * L) ^ m * (N * T) ^ m * N by ring]
    calc KA ^ (m + 1) * (B * L) ^ m * (N * T) ^ m * N
        ≤ KA ^ (m + 1) * (B * L) ^ m * 1 * (1 / T) := by
          gcongr
          exact pow_le_one₀ hNT0 hNT
      _ ≤ KA ^ (m + 1) * (B * L) ^ (m + 1) * 1 * (1 / T) := by
          gcongr
          omega
      _ = (KA * (B * L)) ^ (m + 1) * (1 / T) := by ring
  calc Cπ ^ (m + 1) * (Real.exp (-(M * (m + 1 : ℕ))) * (KA * N) ^ (m + 1)) * (B * L * T) ^ m
      = (Cπ * Real.exp (-M)) ^ (m + 1) * ((KA * N) ^ (m + 1) * (B * L * T) ^ m) := by
        rw [he]; ring
    _ ≤ (Cπ * Real.exp (-M)) ^ (m + 1) * ((KA * (B * L)) ^ (m + 1) * (1 / T)) := by
        gcongr
    _ ≤ (Cπ * Real.exp (-M)) ^ (m + 1) *
          ((KA * (B * L)) ^ (m + 1) * (Real.sqrt (m + 1 : ℕ) * 2 ^ (m + 1) / K)) := by
        gcongr
    _ = (2 * Cπ * KA * B * L * Real.exp (-M)) ^ (m + 1) * (Real.sqrt (m + 1 : ℕ) / K) := by
        ring
    _ ≤ (1 / 2) ^ (m + 1) * (Real.sqrt (m + 1 : ℕ) / K) := by
        gcongr

/-- Arithmetic at one level of the net argument (`n = m + 1`). If
`(1 - p + ε)ⁿ K / √n ≤ T ≤ K / √n`, `√n ≥ 4 K / ν` and `(ν / K) √n rⁿ ≤ 1` with
`r = (1 - p + ε/2) / (1 - p + ε)`, then `T > 0`, `ν / T ≥ 4`, and `N = ⌊ν / T⌋₊ - 1` satisfies
`N ≥ 1`, `N T ≤ 1`, `N ≥ ν / (2T)` and `N (1 - p + ε/2)ⁿ ≤ 1` (the hypothesis of Corollary 4.3
with `ε / 2`); moreover `1 / T ≤ √n 2ⁿ / K`. -/
private theorem level_bounds {m : ℕ} {p ε ν K T : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hε₀ : 0 < ε)
    (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) (hK : 0 < K)
    (hT₁ : (1 - p + ε) ^ (m + 1) * K / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ T)
    (hT₂ : T ≤ K / Real.sqrt ((m + 1 : ℕ) : ℝ))
    (hsqrtK : 4 * K / ν ≤ Real.sqrt ((m + 1 : ℕ) : ℝ))
    (hr : ν / K * Real.sqrt ((m + 1 : ℕ) : ℝ) * ((1 - p + ε / 2) / (1 - p + ε)) ^ (m + 1) ≤ 1) :
    0 < T ∧ 4 ≤ ν / T ∧ 1 ≤ ⌊ν / T⌋₊ - 1 ∧ ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ) * T ≤ 1 ∧
      ν / (2 * T) ≤ ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ) ∧
      ((⌊ν / T⌋₊ - 1 : ℕ) : ℝ) * (1 - p + ε / 2) ^ (m + 1) ≤ 1 ∧
      1 / T ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) / K := by
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnpos
  have hq₀ : 0 < 1 - p + ε := by linarith
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity) hT₁
  have hT₁' : (1 - p + ε) ^ (m + 1) * K ≤ T * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    rwa [div_le_iff₀ hsqrt_pos] at hT₁
  have hT₂' : T * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ K := by
    rwa [le_div_iff₀ hsqrt_pos] at hT₂
  have hνT : 4 ≤ ν / T := by
    rw [le_div_iff₀ hTpos]
    have h2 : 4 * K ≤ ν * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hν₀] at hsqrtK
      linarith
    refine le_of_mul_le_mul_right ?_ hsqrt_pos
    linarith
  set N : ℕ := ⌊ν / T⌋₊ - 1 with hNdef
  have hfloor4 : 4 ≤ ⌊ν / T⌋₊ := Nat.le_floor (by exact_mod_cast hνT)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNcast : (N : ℝ) = ⌊ν / T⌋₊ - 1 := by
    rw [hNdef, Nat.cast_sub (by omega), Nat.cast_one]
  have hNle : (N : ℝ) ≤ ν / T := by
    rw [hNcast]
    have := Nat.floor_le (show 0 ≤ ν / T by positivity)
    linarith
  have hNT : (N : ℝ) * T ≤ 1 := by
    calc (N : ℝ) * T ≤ ν / T * T := by gcongr
      _ = ν := div_mul_cancel₀ _ hTpos.ne'
      _ ≤ 1 := hν₁
  have hNge : ν / (2 * T) ≤ N := by
    have h2 := Nat.lt_floor_add_one (ν / T)
    have h3 : ν / (2 * T) = ν / T / 2 := by field_simp
    rw [hNcast, h3]
    linarith
  have hNε : (N : ℝ) * (1 - p + ε / 2) ^ (m + 1) ≤ 1 := by
    have h1 := hr
    rw [div_pow] at h1
    have hb : 0 < (1 - p + ε) ^ (m + 1) := pow_pos (by linarith) _
    have ha : 0 ≤ (1 - p + ε / 2) ^ (m + 1) := pow_nonneg (by linarith) _
    calc (N : ℝ) * (1 - p + ε / 2) ^ (m + 1) ≤ ν / T * (1 - p + ε / 2) ^ (m + 1) := by gcongr
      _ ≤ ν / T * (1 - p + ε / 2) ^ (m + 1) *
            (T * Real.sqrt ((m + 1 : ℕ) : ℝ) / (K * (1 - p + ε) ^ (m + 1))) := by
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [one_le_div (by positivity)]
          linarith
      _ = ν / K * Real.sqrt ((m + 1 : ℕ) : ℝ) *
            ((1 - p + ε / 2) ^ (m + 1) / (1 - p + ε) ^ (m + 1)) := by
          field_simp
      _ ≤ 1 := h1
  have hTK : 1 / T ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) / K := by
    have hb : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 - p + ε) ^ (m + 1) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h2 : (2 : ℝ) ^ (m + 1) * (1 / 2) ^ (m + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [div_le_div_iff₀ hTpos hK]
    calc 1 * K = 2 ^ (m + 1) * ((1 / 2) ^ (m + 1) * K) := by rw [← mul_assoc, h2]
      _ ≤ 2 ^ (m + 1) * ((1 - p + ε) ^ (m + 1) * K) := by gcongr
      _ ≤ 2 ^ (m + 1) * (T * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by gcongr
      _ = Real.sqrt ((m + 1 : ℕ) : ℝ) * 2 ^ (m + 1) * T := by ring
  exact ⟨hTpos, hνT, hN1, hNT, hNge, hNε, hTK⟩

/-- The net point of a realization (one level of the net argument). Let `w` be an
`m × (m + 1)` Boolean matrix whose centered version has operator norm at most `C_op √n`
(`n = m + 1`), and let `X` be an incompressible unit vector with threshold
`θ = 𝒯_p(X, L) ∈ (T/2, T]` killed by `boolMat w + s J`. Then there is an integer vector `y'`
such that

* after a permutation from `perms`, `y'` lies in `𝒜(n, δ, ν, T)` and has concentration at least
  `L_c / N` at scale `√n`;
* the shifted small-ball probabilities of `y'` at scales `ε ≥ √n` are at most
  `C (1 + C) (L T / √n) ε`;
* `boolMat w + s J` maps `y'` to a vector of squared length at most
  `(2 (C_op + C + 1) √n)² m`.

The hypotheses `hround` and `hperm` are Lemma 5.2 and Corollary 5.4 of the paper for this `n`. -/
private theorem exists_int_point_of_level {m N : ℕ} {p s δ ν L T Cr cr Cop Lc : ℝ}
    {perms : Finset (Equiv.Perm (Fin (m + 1)))} {w : Fin m × Fin (m + 1) → Bool}
    {X : EuclideanSpace ℝ (Fin (m + 1))}
    (hround : ∀ (y : Fin (m + 1) → ℝ) (L' a : ℝ), 0 < L' →
        (∀ t, Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ t → smallBall p y a t ≤ L' * t) →
        ∃ y' : Fin (m + 1) → ℤ, (∀ i, |y i - y' i| ≤ 1) ∧
          (∀ t, Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ t →
            smallBall p (fun i => (y' i : ℝ)) a t ≤ Cr * L' * t) ∧
          cr * levyConc p y (Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤
            levyConc p (fun i => (y' i : ℝ)) (Real.sqrt ((m + 1 : ℕ) : ℝ)) ∧
          |∑ i, y i - ∑ i, (y' i : ℝ)| ≤ Cr * Real.sqrt ((m + 1 : ℕ) : ℝ))
    (hperm : ∀ (ν T τ : ℝ), 0 < ν → ν ≤ 1 → 0 < T → 2 ≤ ν / T → T / 2 ≤ τ → τ ≤ T →
        ∀ x ∈ Incomp (m + 1) δ ν, ∀ y : Fin (m + 1) → ℤ,
          (∀ i, |Real.sqrt ((m + 1 : ℕ) : ℝ) / τ * x i - y i| ≤ 1) →
          ∃ σ ∈ perms, ∀ i, y (σ i) ∈ latticeBox (m + 1) δ ν T i)
    (hgood : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
      ‖(boolMat w - constMat p).toEuclideanLin x‖ ≤ Cop * Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖x‖)
    (hXinc : X ∈ Incomp (m + 1) δ ν) (hθ₁ : T / 2 < threshold p (fun i => X i) L)
    (hθ₂ : threshold p (fun i => X i) L ≤ T)
    (hX : (boolMat w + constMat s).toEuclideanLin X = 0)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2) (hs₁ : -1 ≤ s) (hs₀ : s ≤ 0) (hCr : 0 < Cr) (hcr : 0 < cr)
    (hCop : 0 ≤ Cop) (hL : 1 ≤ L) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1) (hT : 0 < T) (hνT : 2 ≤ ν / T)
    (hLcN : Lc / N ≤ cr * L * T / 2) (hm : 1 ≤ m) :
    ∃ y' : Fin (m + 1) → ℤ,
      (∃ σ ∈ perms, y' ∘ σ ∈ Fintype.piFinset (latticeBox (m + 1) δ ν T) ∧
        Lc / N ≤ levyConc p (fun i => ((y' ∘ σ) i : ℝ)) (Real.sqrt ((m + 1 : ℕ) : ℝ))) ∧
      (∀ ε, Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ε →
        smallBall p (fun i => (y' i : ℝ)) (-(s * ∑ i, (y' i : ℝ))) ε ≤
          Cr * (1 + Cr) * (L * T / Real.sqrt ((m + 1 : ℕ) : ℝ)) * ε) ∧
      ∑ a, (bsum (fun i => (y' i : ℝ)) (fun j => w (a, j)) + s * ∑ i, (y' i : ℝ)) ^ 2 ≤
        (2 * (Cop + Cr + 1) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 * Fintype.card (Fin m) := by
  have hp1 : p ≤ 1 := by linarith
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnpos
  set θ := threshold p (fun i => X i) L with hθdef
  have hθpos : 0 < θ := lt_trans (by positivity) hθ₁
  have hs : |s| ≤ 1 := abs_le.2 ⟨hs₁, by linarith⟩
  obtain ⟨y', hy₁, hy₂, hy₃, hy₄⟩ := exists_round_threshold hround hp₀.le hp1 (by omega) hCr.le
    hcr.le hL hs (fun i => X i) hθdef.symm hθpos
  obtain ⟨σ, hσ, hσA⟩ := hperm ν T θ hν₀ hν₁ hT hνT hθ₁.le hθ₂ X hXinc y' hy₁
  refine ⟨y', ⟨σ, hσ, Fintype.mem_piFinset.2 hσA, ?_⟩, fun ε hε => ?_, ?_⟩
  · rw [show (fun i => ((y' ∘ σ) i : ℝ)) = (fun i => (y' i : ℝ)) ∘ σ from rfl,
      levyConc_comp_perm]
    calc Lc / N ≤ cr * L * T / 2 := hLcN
      _ = cr * L * (T / 2) := by ring
      _ ≤ cr * L * θ := mul_le_mul_of_nonneg_left hθ₁.le (by positivity)
      _ = cr * (L * θ) := by ring
      _ ≤ _ := hy₃
  · refine (hy₂ ε hε).trans ?_
    have hε0 : 0 ≤ ε := hsqrt_pos.le.trans hε
    gcongr
  · have hsp : |s + p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hnorm := norm_shifted_int_le w hgood hsp (by omega) hCop X hX y' hy₁ hy₄
    rw [← norm_sq_shifted_toEuclideanLin w s (fun i => (y' i : ℝ)), Fintype.card_fin]
    have hC0 : 0 ≤ Cop + Cr := by positivity
    calc ‖(boolMat w + constMat s).toEuclideanLin (WithLp.toLp 2 fun i => (y' i : ℝ))‖ ^ 2
        ≤ ((Cop + Cr) * ((m + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (Cop + Cr) ^ 2 * ((m : ℝ) + 1) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ (Cop + Cr + 1) ^ 2 * ((m : ℝ) + 1) * (4 * m) := by
          have h4 : m + 1 ≤ 4 * m := by omega
          have h4' : (m : ℝ) + 1 ≤ 4 * m := by exact_mod_cast h4
          have h5 : (Cop + Cr) ^ 2 ≤ (Cop + Cr + 1) ^ 2 :=
            pow_le_pow_left₀ hC0 (by linarith) 2
          exact mul_le_mul (mul_le_mul_of_nonneg_right h5 (by positivity)) h4'
            (by positivity) (by positivity)
      _ = (2 * (Cop + Cr + 1) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 * m := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hnpos.le]
          push_cast
          ring

/-- **The net argument** of the proof of Theorem A. Let `p ∈ (0, 1/2]`, `ε ∈ (0, p / 2]`,
`δ ∈ (0, 1/2]`, `ν ∈ (0, 1]` and `K > 0`. For every `L₁` there are `L ≥ max L₁ 1` and `m₀` such
that for `m ≥ m₀`, `n = m + 1`, `s ∈ [-1, 0]` and `(1 - p + ε)ⁿ K / √n ≤ T ≤ K / √n`, the
probability that the unit normal `Y` to the first `m` columns of `B + s J` is
`(δ, ν)`-incompressible with threshold `𝒯_p(Y, L) ∈ (T / 2, T]` is at most `2⁻ⁿ (1 + √n / K)`.
Uses `exists_int_rounding` (Lemma 5.2),
`exists_perm_family_mem_latticeBox` (Corollary 5.4), `latticeBox_isAdmissible` (Lemma 5.5),
`card_levyConc_ge_le` (Corollary 4.3, with `ε / 2`), `tensorization_one` and
`bernProb_opNorm_le`. -/
theorem bernProb_threshold_level_le {p ε δ ν K : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ p / 2) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) (hν₀ : 0 < ν) (hν₁ : ν ≤ 1)
    (hK : 0 < K) (L₁ : ℝ) :
    ∃ L : ℝ, L₁ ≤ L ∧ 1 ≤ L ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ s : ℝ, -1 ≤ s → s ≤ 0 →
      ∀ T : ℝ, (1 - p + ε) ^ (m + 1) * K / Real.sqrt (m + 1) ≤ T → T ≤ K / Real.sqrt (m + 1) →
        bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool |
            normalExcept (shiftedMat s b) (Fin.last m) ∈ Incomp (m + 1) δ ν ∧
            T / 2 < threshold p (fun i => normalExcept (shiftedMat s b) (Fin.last m) i) L ∧
            threshold p (fun i => normalExcept (shiftedMat s b) (Fin.last m) i) L ≤ T} ≤
          (1 / 2) ^ (m + 1) * (1 + Real.sqrt (m + 1) / K) := by
  have hp1 : p ≤ 1 := by linarith
  -- The constants of the dependencies.
  obtain ⟨Cr, cr, hCr, hcr, hround⟩ := exists_int_rounding
  obtain ⟨Cπ, hCπ, hperm⟩ := exists_perm_family_mem_latticeBox
  obtain ⟨nA, KA, hKA, hadm⟩ := latticeBox_isAdmissible hδ₀ hδ₁ hν₀ hν₁
  obtain ⟨Lc, hLc, hcor⟩ := card_levyConc_ge_le hδ₀ (by linarith) (half_pos hε₀) hp₀ hp₁ hKA
  obtain ⟨Ct, hCt, htens⟩ := tensorization_one.{0, 0}
  obtain ⟨Cop, hCop, hop⟩ := bernProb_opNorm_le hp₀ hp₁
  -- Our constants.
  set L : ℝ := max (max L₁ 1) (4 * Lc / (cr * ν))
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLL₁ : L₁ ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
  have hLc' : 4 * Lc / (cr * ν) ≤ L := le_max_right _ _
  set B : ℝ := 2 * Ct * Cr * (1 + Cr) * (Cop + Cr + 1) + 1 with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 2 * Ct * Cr * (1 + Cr) * (Cop + Cr + 1) := by positivity
    linarith
  set M : ℝ := 4 * Cπ * KA * B * L + 1
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 4 * Cπ * KA * B * L := by positivity
    linarith
  have hMexp : 4 * Cπ * KA * B * L ≤ Real.exp M := by
    have := Real.add_one_le_exp M
    linarith
  obtain ⟨n₀, hn₀1, hcount⟩ := hcor M hM1
  set r : ℝ := (1 - p + ε / 2) / (1 - p + ε) with hrdef
  have hr₀ : 0 ≤ r := by
    rw [hrdef]
    apply div_nonneg <;> linarith
  have hr₁ : r < 1 := by
    rw [hrdef, div_lt_one (by linarith)]
    linarith
  obtain ⟨n₁, hn₁⟩ := exists_mul_sqrt_mul_pow_le hr₀ hr₁ (ν / K)
  refine ⟨L, hLL₁, hL1, max (max n₀ nA) (max n₁ (max ⌈1 / δ⌉₊ ⌈(4 * K / ν) ^ 2⌉₊)) + 1, ?_⟩
  intro m hm s hs₁ hs₀ T hT₁ hT₂
  -- Facts about `n = m + 1`.
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [← hcast] at hT₁ hT₂ ⊢
  have hm1 : 1 ≤ m := by omega
  have hmn₀ : n₀ ≤ m + 1 := by omega
  have hmnA : nA ≤ m + 1 := by omega
  have hmn₁ : n₁ ≤ m + 1 := by omega
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnpos
  have hδn : 1 / ((m + 1 : ℕ) : ℝ) ≤ δ := by
    have h1 : 1 / δ ≤ ((m + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈1 / δ⌉₊ ≤ m + 1 by omega))
    rw [div_le_iff₀ hδ₀] at h1
    rw [div_le_iff₀ hnpos]
    linarith
  have hsqrtK : 4 * K / ν ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    have h1 : (4 * K / ν) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(4 * K / ν) ^ 2⌉₊ ≤ m + 1 by omega))
    calc 4 * K / ν = Real.sqrt ((4 * K / ν) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt h1
  obtain ⟨hTpos, hνT, hN1, hNT, hNge, hNε, hTK⟩ :=
    level_bounds hp₀ hp₁ hε₀ hν₀ hν₁ hK hT₁ hT₂ hsqrtK (hn₁ (m + 1) hmn₁)
  -- The level `N = ⌊ν / T⌋ - 1` and the lattice set `𝒜(n, δ, ν, T)`.
  set N : ℕ := ⌊ν / T⌋₊ - 1
  have hLcN : Lc / N ≤ cr * L * T / 2 := by
    calc Lc / N ≤ Lc / (ν / (2 * T)) := div_le_div_of_nonneg_left hLc.le (by positivity) hNge
      _ = 4 * Lc / (cr * ν) * (cr * T / 2) := by field_simp; ring
      _ ≤ L * (cr * T / 2) := by gcongr
      _ = cr * L * T / 2 := by ring
  set A : Fin (m + 1) → Finset ℤ := latticeBox (m + 1) δ ν T
  have hA : IsAdmissible N (m + 1) KA δ A :=
    hadm (m + 1) hmnA T hTpos (by
      have := (le_div_iff₀ hTpos).1 hνT
      linarith)
  obtain ⟨perms, hpermcard, hpermprop⟩ := hperm (m + 1) (by omega) δ hδn hδ₁
  classical
  set D : Finset (Fin (m + 1) → ℤ) := {u ∈ Fintype.piFinset A |
    Lc / N ≤ levyConc p (fun i => (u i : ℝ)) (Real.sqrt ((m + 1 : ℕ) : ℝ))}
  have hDcard : (#D : ℝ) ≤ Real.exp (-(M * (m + 1 : ℕ))) * #(Fintype.piFinset A) := by
    convert hcount (m + 1) N A hmn₀ hN1 hNε hA
  have hAcard : (#(Fintype.piFinset A) : ℝ) ≤ (KA * N) ^ (m + 1) := by
    rw [Fintype.card_piFinset]
    push_cast
    exact hA.card_prod
  -- The net.
  set KT : ℝ := Cr * (1 + Cr) * (L * T / Real.sqrt ((m + 1 : ℕ) : ℝ)) with hKTdef
  set τ : ℝ := 2 * (Cop + Cr + 1) * Real.sqrt ((m + 1 : ℕ) : ℝ) with hτdef
  set g : (Fin (m + 1) → ℤ) → Fin m → (Fin (m + 1) → Bool) → ℝ :=
    fun u _ v => bsum (fun i => (u i : ℝ)) v + s * ∑ i, (u i : ℝ) with hgdef
  set Net : Finset (Fin (m + 1) → ℤ) :=
    {u ∈ perms.biUnion fun σ => D.image fun u => u ∘ σ.symm |
      ∀ ε, Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ ε →
        smallBall p (fun i => (u i : ℝ)) (-(s * ∑ i, (u i : ℝ))) ε ≤ KT * ε}
  have hNetcard : (#Net : ℝ) ≤
      Cπ ^ (m + 1) * (Real.exp (-(M * (m + 1 : ℕ))) * (KA * N) ^ (m + 1)) := by
    have h1 : #Net ≤ #perms * #D :=
      (card_filter_le _ _).trans (card_biUnion_image_comp_le perms D)
    have h2 : (#Net : ℝ) ≤ #perms * #D := by exact_mod_cast h1
    refine h2.trans (mul_le_mul hpermcard (hDcard.trans ?_) (Nat.cast_nonneg _)
      (by positivity))
    exact mul_le_mul_of_nonneg_left hAcard (Real.exp_pos _).le
  -- The events.
  set Good : Set (Fin m × Fin (m + 1) → Bool) := {w | ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
    ‖(boolMat w - constMat p).toEuclideanLin x‖ ≤ Cop * Real.sqrt ((m + 1 : ℕ) : ℝ) * ‖x‖}
   
  have hGood : bernProb p Goodᶜ ≤ (1 / 2) ^ (m + 1) := by
    have h1 : 1 - (1 / 2) ^ (m + 1) ≤ bernProb p Good := hop m (m + 1) (by omega) (by omega)
    have h2 : bernProb p Goodᶜ = 1 - bernProb p Good := wProb_compl Good
    rw [h2]
    linarith
  set TE : (Fin (m + 1) → ℤ) → Set (Fin m × Fin (m + 1) → Bool) := fun u =>
    {w | ∑ a, (g u a (fun j => w (a, j))) ^ 2 ≤ τ ^ 2 * Fintype.card (Fin m)}
  have hTE : ∀ u ∈ Net, bernProb p (TE u) ≤ (B * L * T) ^ m := by
    intro u hu
    have hu' := (mem_filter.1 hu).2
    have hKT : 0 < KT := by positivity
    have hτ : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ τ := by
      rw [hτdef]
      have h1 : 1 ≤ 2 * (Cop + Cr + 1) := by linarith
      calc Real.sqrt ((m + 1 : ℕ) : ℝ) = 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) := (one_mul _).symm
        _ ≤ 2 * (Cop + Cr + 1) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
    have h1 := htens (Fin m) (Fin (m + 1)) p hp₀.le hp1 (g u) KT (Real.sqrt ((m + 1 : ℕ) : ℝ))
      hKT hsqrt_pos (fun a ε hε => by
        have hset : {w : Fin (m + 1) → Bool | |g u a w| ≤ ε} =
            {v | |bsum (fun i => (u i : ℝ)) v - -(s * ∑ i, (u i : ℝ))| ≤ ε} := by
          ext v
          simp [hgdef, sub_neg_eq_add]
        rw [hset]
        exact hu' ε hε) τ hτ
    refine h1.trans ?_
    rw [Fintype.card_fin]
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have h2 : Ct * KT * τ = 2 * Ct * Cr * (1 + Cr) * (Cop + Cr + 1) * (L * T) := by
      rw [hKTdef, hτdef]
      field_simp
    rw [h2, hBdef]
    have hLT : 0 ≤ L * T := by positivity
    calc 2 * Ct * Cr * (1 + Cr) * (Cop + Cr + 1) * (L * T)
        ≤ 2 * Ct * Cr * (1 + Cr) * (Cop + Cr + 1) * (L * T) + L * T :=
          le_add_of_nonneg_right hLT
      _ = (2 * Ct * Cr * (1 + Cr) * (Cop + Cr + 1) + 1) * L * T := by ring
  set G : Set (Fin m × Fin (m + 1) → Bool) := {w | ∃ X ∈ Incomp (m + 1) δ ν,
    T / 2 < threshold p (fun i => X i) L ∧ threshold p (fun i => X i) L ≤ T ∧
      (boolMat w + constMat s).toEuclideanLin X = 0}
  have hEG : bernProb p {b : Fin (m + 1) × Fin (m + 1) → Bool |
      normalExcept (shiftedMat s b) (Fin.last m) ∈ Incomp (m + 1) δ ν ∧
      T / 2 < threshold p (fun i => normalExcept (shiftedMat s b) (Fin.last m) i) L ∧
      threshold p (fun i => normalExcept (shiftedMat s b) (Fin.last m) i) L ≤ T} ≤
        bernProb p G := by
    rw [← bernProb_firstCols p m G]
    refine wProb_mono (isCoinVec_const hp₀.le hp1) fun b hb => ?_
    obtain ⟨h1, h2, h3⟩ := hb
    exact ⟨_, h1, h2, h3, shifted_firstCols_normalExcept s b⟩
  have hGsub : G ⊆ Goodᶜ ∪ ⋃ u ∈ Net, TE u := by
    intro w hw
    by_cases hwg : w ∈ Good
    swap
    · exact Or.inl hwg
    right
    obtain ⟨X, hXinc, hθ₁, hθ₂, hX⟩ := hw
    obtain ⟨y', ⟨σ, hσ, hσA, hσL⟩, hy₂, hy₃⟩ := exists_int_point_of_level
      (hround (m + 1) p hp₀ hp₁) hpermprop hwg hXinc hθ₁ hθ₂ hX hp₀ hp₁ hs₁ hs₀ hCr hcr hCop.le
      hL1 hν₀ hν₁ hTpos (by linarith) hLcN hm1
    refine Set.mem_biUnion (x := y') ?_ hy₃
    refine mem_filter.2 ⟨mem_biUnion.2 ⟨σ, hσ, mem_image.2 ⟨y' ∘ σ, mem_filter.2 ⟨hσA, hσL⟩,
      ?_⟩⟩, hy₂⟩
    ext i
    simp
  have hGle : bernProb p G ≤ (1 / 2) ^ (m + 1) + #Net * (B * L * T) ^ m := by
    have hqv := isCoinVec_const (ι := Fin m × Fin (m + 1)) hp₀.le hp1
    calc bernProb p G ≤ bernProb p (Goodᶜ ∪ ⋃ u ∈ Net, TE u) := wProb_mono hqv hGsub
      _ ≤ bernProb p Goodᶜ + bernProb p (⋃ u ∈ Net, TE u) := wProb_union_le hqv _ _
      _ ≤ (1 / 2) ^ (m + 1) + ∑ u ∈ Net, bernProb p (TE u) :=
          add_le_add hGood (wProb_biUnion_le hqv Net TE)
      _ ≤ (1 / 2) ^ (m + 1) + ∑ _u ∈ Net, (B * L * T) ^ m :=
          add_le_add le_rfl (sum_le_sum hTE)
      _ = (1 / 2) ^ (m + 1) + #Net * (B * L * T) ^ m := by rw [sum_const, nsmul_eq_mul]
  have hfin := net_sum_le hCπ hKA hB1 hL1 hTpos (Nat.cast_nonneg N) hK hNT hTK hMexp
  calc _ ≤ bernProb p G := hEG
    _ ≤ (1 / 2) ^ (m + 1) + #Net * (B * L * T) ^ m := hGle
    _ ≤ (1 / 2) ^ (m + 1) + Cπ ^ (m + 1) * (Real.exp (-(M * (m + 1 : ℕ))) *
          (KA * N) ^ (m + 1)) * (B * L * T) ^ m := by
        gcongr
    _ ≤ (1 / 2) ^ (m + 1) + (1 / 2) ^ (m + 1) * (Real.sqrt ((m + 1 : ℕ) : ℝ) / K) := by
        gcongr
    _ = (1 / 2) ^ (m + 1) * (1 + Real.sqrt ((m + 1 : ℕ) : ℝ) / K) := by ring

end MathlibExt.Probability.RandomBernoulliMatrices
