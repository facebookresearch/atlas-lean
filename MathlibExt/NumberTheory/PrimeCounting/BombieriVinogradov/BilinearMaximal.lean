/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.LargeSieve
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.PerronSeparation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal bilinear large sieve for primitive characters

The hyperbolic condition $mn \le y$ in a bilinear form is separated by the truncated Perron
formula, and the resulting bilinear forms are bounded by the multiplicative large sieve,
uniformly in the cut-off $y \le x$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 28.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open Complex MeasureTheory

/-- Weighted Cauchy–Schwarz inequality for a double sum over a dependent family of finite sets. -/
private lemma weighted_double_cauchySchwarz {ι : Type*} {κ : ι → Type*} (S : Finset ι)
    (P : ∀ i, Finset (κ i)) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (f g : ∀ i, κ i → ℝ) :
    ∑ i ∈ S, w i * ∑ j ∈ P i, f i j * g i j ≤
      √(∑ i ∈ S, w i * ∑ j ∈ P i, f i j ^ 2) * √(∑ i ∈ S, w i * ∑ j ∈ P i, g i j ^ 2) := by
  have e1 : ∑ i ∈ S, w i * ∑ j ∈ P i, f i j * g i j =
      ∑ p ∈ S.sigma P, (√(w p.1) * f p.1 p.2) * (√(w p.1) * g p.1 p.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i hi)]
  have e2 : ∀ h : ∀ i, κ i → ℝ, ∑ i ∈ S, w i * ∑ j ∈ P i, h i j ^ 2 =
      ∑ p ∈ S.sigma P, (√(w p.1) * h p.1 p.2) ^ 2 := by
    intro h
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [e1, e2 f, e2 g]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **Size of $n^{-s}$.** For a natural number $n \ge 1$ and real numbers $c \ge 0$ and $t$, the
complex power $n^{-(c+it)}$ has norm $n^{-c} \le 1$. -/
private theorem norm_natCast_cpow_neg_le_one {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ‖(n : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ≤ 1 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  apply Real.rpow_le_one_of_one_le_of_nonpos hn'
  simp [hc]

/-- A numerical bound: `exp 2 < 8`. -/
private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

open Classical in
/-- **The maximal bilinear large-sieve inequality with constant $C$.** For a real number $C$,
this is the statement that for all natural numbers $1 \le Q \le x$ with $x \ge 2$, all
$M_1, M, N_1, N$ with $M_1 + M \le x$ and $N_1 + N \le x$, all complex numbers $a_m, b_n$ and all
cut-offs $Y(q, \chi) \le x$,
$$\sum_{q \le Q} \frac{q}{\varphi(q)} \sideset{}{^*}\sum_{\chi \bmod q}
\Bigl|\sum_{\substack{M_1 < m \le M_1 + M \\ N_1 < n \le N_1 + N \\ mn \le Y(q, \chi)}}
a_m b_n \chi(mn)\Bigr| \le C \log x
\Bigl((M + 2Q^2)(N + 2Q^2) \sum_m |a_m|^2 \sum_n |b_n|^2\Bigr)^{1/2}
+ \frac{1}{x} \sum_m |a_m| \sum_n |b_n|,$$
where $\sum^*$ runs over the primitive characters modulo $q$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28. -/
def BilinearMaximalBound (C : ℝ) : Prop :=
  ∀ (Q x M₁ M N₁ N : ℕ), 1 ≤ Q → Q ≤ x → 2 ≤ x → M₁ + M ≤ x → N₁ + N ≤ x →
  ∀ (a b : ℕ → ℂ) (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ), (∀ q χ, Y q χ ≤ x) →
    ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ‖∑ m ∈ Finset.Ioc M₁ (M₁ + M), ∑ n ∈ Finset.Ioc N₁ (N₁ + N),
          if m * n ≤ Y q χ then a m * b n * χ (m * n) else 0‖ ≤
      C * Real.log x * Real.sqrt (((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ((N : ℝ) + 2 * (Q : ℝ) ^ 2) *
        (∑ m ∈ Finset.Ioc M₁ (M₁ + M), ‖a m‖ ^ 2) *
        (∑ n ∈ Finset.Ioc N₁ (N₁ + N), ‖b n‖ ^ 2)) +
      (∑ m ∈ Finset.Ioc M₁ (M₁ + M), ‖a m‖) * (∑ n ∈ Finset.Ioc N₁ (N₁ + N), ‖b n‖) / x

open Classical in
/-- **Maximal bilinear large sieve.** There is an absolute constant $C > 0$ with the following
property. Let $1 \le Q \le x$ with $x \ge 2$, let $M_1, M, N_1, N$ be natural numbers with
$M_1 + M \le x$ and $N_1 + N \le x$, let $a_m, b_n$ be complex numbers, and for each
modulus $q$ and character $\chi$ modulo $q$ let $Y(q, \chi) \le x$ be a natural number.
Then
$$\sum_{q \le Q} \frac{q}{\varphi(q)} \sideset{}{^*}\sum_{\chi \bmod q}
\Bigl|\sum_{\substack{M_1 < m \le M_1 + M \\ N_1 < n \le N_1 + N \\ mn \le Y(q, \chi)}}
a_m b_n \chi(mn)\Bigr| \le C \log x
\Bigl((M + 2Q^2)(N + 2Q^2) \sum_m |a_m|^2 \sum_n |b_n|^2\Bigr)^{1/2}
+ \frac{1}{x} \sum_m |a_m| \sum_n |b_n|,$$
where $\sum^*$ runs over the primitive characters modulo $q$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28, the estimate of the
bilinear sum $S_4$ via the lemma on $\int_{-T}^{T} e^{i \alpha t} \sin(\beta t)\,dt/(\pi t)$. -/
theorem bilinear_maximal_largeSieve : ∃ C : ℝ, 0 < C ∧ BilinearMaximalBound C := by
  refine ⟨11 * Real.exp 2 / Real.pi, by positivity, ?_⟩
  unfold BilinearMaximalBound
  intro Q x M₁ M N₁ N hQ hQx hx hM hN a b Y hY
  set IM := Finset.Ioc M₁ (M₁ + M) with hIM
  set IN := Finset.Ioc N₁ (N₁ + N) with hIN
  set c : ℝ := 1 / Real.log x with hcdef
  set T : ℝ := 8 * (x : ℝ) ^ 5 with hTdef
  have hx2 : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hc : 0 < c := by positivity
  have hcx : c * Real.log x ≤ 1 := by rw [hcdef, one_div, inv_mul_cancel₀ hlogx.ne']
  have hT : 0 < T := by positivity
  have hIMb : ∀ m ∈ IM, 1 ≤ m ∧ m ≤ x := fun m hm => by
    rw [hIM, Finset.mem_Ioc] at hm; omega
  have hINb : ∀ n ∈ IN, 1 ≤ n ∧ n ≤ x := fun n hn => by
    rw [hIN, Finset.mem_Ioc] at hn; omega
  set s : ℝ → ℂ := fun t => (c : ℂ) + t * Complex.I with hs
  have hsne : ∀ t, ‖s t‖ ≠ 0 := by
    intro t h
    rw [norm_eq_zero] at h
    have := congrArg Complex.re h
    simp [hs] at this
    linarith
  set A : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℂ := fun q χ t =>
    ∑ m ∈ IM, a m * χ m * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) with hA
  set B : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℂ := fun q χ t =>
    ∑ n ∈ IN, b n * χ n * (n : ℂ) ^ (-((c : ℂ) + t * Complex.I)) with hB
  set g : (q : ℕ) → DirichletCharacter ℂ q → ℝ → ℝ := fun q χ t =>
    ‖A q χ t‖ * ‖B q χ t‖ / ‖s t‖ with hg
  set Sa := ∑ m ∈ IM, ‖a m‖ with hSa
  set Sb := ∑ n ∈ IN, ‖b n‖ with hSb
  set R := √(((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ((N : ℝ) + 2 * (Q : ℝ) ^ 2) *
    (∑ m ∈ IM, ‖a m‖ ^ 2) * (∑ n ∈ IN, ‖b n‖ ^ 2)) with hR
  set P : (q : ℕ) → Finset (DirichletCharacter ℂ q) := fun q =>
    Finset.univ.filter (fun χ => χ.IsPrimitive) with hP
  set w : ℕ → ℝ := fun q => (q : ℝ) / (q.totient : ℝ) with hw
  have hw0 : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ w q := fun q _ => by positivity
  set K0 : ℝ := Real.exp 2 / (2 * Real.pi) with hK0
  set E0 : ℝ := 3 * Real.exp 2 * (x : ℝ) ^ 2 / (Real.pi * T) * (Sa * Sb) with hE0
  -- one character at a time
  have hchar : ∀ q (χ : DirichletCharacter ℂ q),
      ‖∑ m ∈ IM, ∑ n ∈ IN, if m * n ≤ Y q χ then a m * b n * χ (m * n) else 0‖ ≤
        K0 * (∫ t in (-T)..T, g q χ t) + E0 := by
    intro q χ
    have h := norm_bilinear_sum_le_perron hx IM IN hIMb hINb (fun m => a m * χ m)
      (fun n => b n * χ n) (hY q χ) hc hcx hT
    have hsum : (∑ m ∈ IM, ∑ n ∈ IN, if m * n ≤ Y q χ then a m * b n * χ (m * n) else 0) =
        ∑ m ∈ IM, ∑ n ∈ IN, if m * n ≤ Y q χ then (a m * χ m) * (b n * χ n) else 0 := by
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul]
      split_ifs <;> ring
    rw [hsum]
    refine h.trans (add_le_add le_rfl ?_)
    rw [hE0]
    have hsa : ∑ m ∈ IM, ‖a m * χ m‖ ≤ Sa := Finset.sum_le_sum fun m _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    have hsb : ∑ n ∈ IN, ‖b n * χ n‖ ≤ Sb := Finset.sum_le_sum fun n _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    gcongr
  -- the large sieve at a fixed height
  have hLSa : ∀ t, ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, ‖A q χ t‖ ^ 2 ≤
      ((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ IM, ‖a m‖ ^ 2 := by
    intro t
    have h := primitive_largeSieve Q M₁ M
      (fun m => a m * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)))
    have hA' : ∀ q (χ : DirichletCharacter ℂ q), A q χ t =
        ∑ m ∈ IM, a m * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) * χ m :=
      fun q χ => Finset.sum_congr rfl fun m _ => by ring
    simp only [hA']
    refine h.trans ?_
    gcongr with m hm
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_natCast_cpow_neg_le_one (hIMb m hm).1 hc.le t)
  have hLSb : ∀ t, ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, ‖B q χ t‖ ^ 2 ≤
      ((N : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ IN, ‖b n‖ ^ 2 := by
    intro t
    have h := primitive_largeSieve Q N₁ N
      (fun n => b n * (n : ℂ) ^ (-((c : ℂ) + t * Complex.I)))
    have hB' : ∀ q (χ : DirichletCharacter ℂ q), B q χ t =
        ∑ n ∈ IN, b n * (n : ℂ) ^ (-((c : ℂ) + t * Complex.I)) * χ n :=
      fun q χ => Finset.sum_congr rfl fun n _ => by ring
    simp only [hB']
    refine h.trans ?_
    gcongr with n hn
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_natCast_cpow_neg_le_one (hINb n hn).1 hc.le t)
  -- Cauchy–Schwarz over the characters
  have hpt : ∀ t, ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, g q χ t ≤ R / ‖s t‖ := by
    intro t
    have hcs := weighted_double_cauchySchwarz (Finset.Icc 1 Q) P w hw0
      (fun q χ => ‖A q χ t‖) (fun q χ => ‖B q χ t‖)
    beta_reduce at hcs
    have hrw : ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, g q χ t =
        (∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, ‖A q χ t‖ * ‖B q χ t‖) / ‖s t‖ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
    rw [hrw]
    gcongr
    refine hcs.trans ?_
    rw [hR, show ((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ((N : ℝ) + 2 * (Q : ℝ) ^ 2) *
      (∑ m ∈ IM, ‖a m‖ ^ 2) * (∑ n ∈ IN, ‖b n‖ ^ 2) =
      (((M : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ m ∈ IM, ‖a m‖ ^ 2) *
      (((N : ℝ) + 2 * (Q : ℝ) ^ 2) * ∑ n ∈ IN, ‖b n‖ ^ 2) by ring,
      Real.sqrt_mul (by positivity)]
    gcongr
    · exact hLSa t
    · exact hLSb t
  -- continuity and the swap of the finite sums with the integral
  have hAc : ∀ q (χ : DirichletCharacter ℂ q), Continuous (A q χ) := by
    intro q χ
    refine continuous_finsetSum _ fun m hm => continuous_const.mul ?_
    have : (m : ℂ) ≠ 0 := by exact_mod_cast (by have := (hIMb m hm).1; omega : m ≠ 0)
    exact Continuous.const_cpow (by fun_prop) (Or.inl this)
  have hBc : ∀ q (χ : DirichletCharacter ℂ q), Continuous (B q χ) := by
    intro q χ
    refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
    have : (n : ℂ) ≠ 0 := by exact_mod_cast (by have := (hINb n hn).1; omega : n ≠ 0)
    exact Continuous.const_cpow (by fun_prop) (Or.inl this)
  have hgc : ∀ q (χ : DirichletCharacter ℂ q), Continuous (g q χ) := fun q χ =>
    (((hAc q χ).norm).mul (hBc q χ).norm).div (by fun_prop) hsne
  have hswap : ∫ t in (-T)..T, ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, g q χ t =
      ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, ∫ t in (-T)..T, g q χ t := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
      exact fun χ _ => (hgc q χ).intervalIntegrable _ _
    · exact fun q _ => (continuous_const.mul
        (continuous_finsetSum _ fun χ _ => hgc q χ)).intervalIntegrable _ _
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hint : ∫ t in (-T)..T, ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, g q χ t ≤
      R * (2 * Real.log (2 * T / c + 1)) := by
    have hcont : Continuous fun t : ℝ => 1 / ‖(c : ℂ) + t * Complex.I‖ :=
      continuous_const.div (by fun_prop) hsne
    calc _ ≤ ∫ t in (-T)..T, R * (1 / ‖(c : ℂ) + t * Complex.I‖) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            ((continuous_finsetSum _ fun q _ => continuous_const.mul
              (continuous_finsetSum _ fun χ _ => hgc q χ)).intervalIntegrable _ _)
            ((continuous_const.mul hcont).intervalIntegrable _ _) fun t _ => ?_
          rw [← div_eq_mul_one_div]
          exact hpt t
      _ = R * ∫ t in (-T)..T, 1 / ‖(c : ℂ) + t * Complex.I‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ _ := by
          gcongr
          exact integral_one_div_norm_le hc hT.le
  have hlog : Real.log (2 * T / c + 1) ≤ 11 * Real.log x := by
    have h1 : 2 * T / c = 16 * (x : ℝ) ^ 5 * Real.log x := by
      rw [hcdef, hTdef]
      field_simp
      ring
    have hlx : Real.log x ≤ x := Real.log_le_self (by positivity)
    have h5 : (2:ℝ) ^ 5 ≤ (x : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hx2 5
    have h6 : (1:ℝ) ≤ (x : ℝ) ^ 6 := one_le_pow₀ (by linarith)
    have hbd : 2 * T / c + 1 ≤ (x : ℝ) ^ 11 := by
      rw [h1]
      have hx5 : 0 ≤ (x : ℝ) ^ 5 := by positivity
      have : (x : ℝ) ^ 11 = (x : ℝ) ^ 5 * (x : ℝ) ^ 6 := by ring
      have : (x : ℝ) ^ 6 = (x : ℝ) ^ 5 * x := by ring
      nlinarith
    calc Real.log (2 * T / c + 1) ≤ Real.log ((x : ℝ) ^ 11) :=
          Real.log_le_log (by positivity) hbd
      _ = 11 * Real.log x := by rw [Real.log_pow]; norm_num
  have hcount : ∑ q ∈ Finset.Icc 1 Q, w q * ((P q).card : ℝ) ≤ (x : ℝ) ^ 2 := by
    calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, (Q : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
          have : NeZero q := ⟨by omega⟩
          have hcard : (P q).card ≤ q.totient := by
            calc (P q).card ≤ (Finset.univ : Finset (DirichletCharacter ℂ q)).card :=
                  Finset.card_filter_le _ _
              _ = Nat.card (DirichletCharacter ℂ q) := by
                  rw [Finset.card_univ, Nat.card_eq_fintype_card]
              _ = q.totient := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
          have htot : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
          calc w q * ((P q).card : ℝ) ≤ w q * q.totient := by
                gcongr
            _ = q := by rw [hw]; field_simp
            _ ≤ Q := by exact_mod_cast hqQ
      _ = (Q : ℝ) * Q := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          congr 1
      _ ≤ (x : ℝ) ^ 2 := by
          have : (Q : ℝ) ≤ x := by exact_mod_cast hQx
          have : (0 : ℝ) ≤ Q := by positivity
          nlinarith
  have hK0n : 0 ≤ K0 := by positivity
  have hE0n : 0 ≤ E0 := by positivity
  calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, (K0 * (∫ t in (-T)..T, g q χ t) + E0) := by
        refine Finset.sum_le_sum fun q hq => ?_
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hchar q χ) (hw0 q hq)
    _ = K0 * (∫ t in (-T)..T, ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ P q, g q χ t) +
        E0 * ∑ q ∈ Finset.Icc 1 Q, w q * ((P q).card : ℝ) := by
        rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ K0 * (R * (2 * (11 * Real.log x))) + E0 * (x : ℝ) ^ 2 := by
        gcongr
        exact hint.trans (by gcongr)
    _ ≤ _ := by
        have hmain : K0 * (R * (2 * (11 * Real.log x))) = 11 * Real.exp 2 / Real.pi *
            Real.log x * R := by
          rw [hK0]
          field_simp
        have herr : E0 * (x : ℝ) ^ 2 = 3 * Real.exp 2 / (8 * Real.pi) * (Sa * Sb / x) := by
          rw [hE0, hTdef]
          field_simp
        rw [hmain, herr]
        gcongr
        have hpi := Real.pi_gt_three
        have he := exp_two_lt_eight
        refine mul_le_of_le_one_left (by positivity) ?_
        rw [div_le_one (by positivity)]
        nlinarith

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
