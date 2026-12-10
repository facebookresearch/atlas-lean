/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.LiminfLimsup

import MathlibExt.Combinatorics.Additive.RelativeSzemeredi
import MathlibExt.NumberTheory.GreenTao.PrimeMajorant
import MathlibExt.NumberTheory.PrimeNumberTheorem
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-!
# The Green–Tao theorem

This file proves the Green–Tao theorem: the primes contain arbitrarily long arithmetic
progressions (Green and Tao 2008, Theorem 1.1), in the relative density form of Theorem 1.2: every
set of primes of positive relative upper density contains arbitrarily long arithmetic
progressions. Both theorems of Green–Tao assert infinitely many progressions of each length; we
prove that conclusion as well, both with unbounded starting points and as the infinitude of the
set of pairs `(a, d)`.

Following Section 8 of Conlon–Fox–Zhao (Section 10 for the relative density form), we combine

* the relative Szemerédi theorem on `ZMod N` (`RelativeSzemeredi.relative_szemeredi`);
* the pseudorandom majorant of the `W`-tricked primes (`exists_prime_majorant`);
* the prime number theorem, which places a positive proportion of the set in a dyadic interval
  `(M / 2, M]` for infinitely many `M`.

The `W`-trick picks a residue `b` coprime to `W = primorial w` carrying many elements
`W n + b` of the set with `n` in the upper half `(N / 2, N)`. A weight supported there and
dominated by the majorant has a positive density of nontrivial `(m + 2)`-term progressions in
`ZMod N`. A progression whose terms all lie in the strict upper half `{n | N / 2 < n.val}` lifts
to an arithmetic progression in `ℕ` after possibly reversing the order of its terms. Reversal can
be needed: in `ZMod 11` the progression with `a = 8` and `d = 10` is `8, 7, 6`, which lifts as
`6, 7, 8`.

## Main declarations

* `green_tao_relative_density`, `green_tao_limsup`: existence forms of Theorem 1.2 of Green–Tao.
* `green_tao_relative_density_frequently`, `green_tao_relative_density_infinite`: Theorem 1.2 of
  Green–Tao with its full conclusion, infinitely many progressions of each length.
* `green_tao`: existence form of Theorem 1.1 of Green–Tao.
* `green_tao_frequently`, `green_tao_infinite`: Theorem 1.1 of Green–Tao with its full
  conclusion, infinitely many progressions of each length.
* `green_tao_set`: the primes contain a `Set.IsAPOfLength k` for every `k` (existence form).
* `green_tao_monochromatic`: every finite colouring of the primes has monochromatic progressions
  of every length.

## References

* B. Green and T. Tao, *The primes contain arbitrarily long arithmetic progressions*, Ann. of
  Math. 167 (2008).
* D. Conlon, J. Fox and Y. Zhao, *The Green–Tao theorem: an exposition*, EMS Surv. Math. Sci. 1
  (2014), 257–291, arXiv:1403.2957v2.
-/

namespace MathlibExt.NumberTheory.GreenTao

open Finset Filter
open MathlibExt.Combinatorics.Additive
open scoped BigOperators

@[expose] public section

/-! ### Progressions in the upper half of `ZMod N` lift to `ℕ`

A progression whose terms all lie in the upper half `(N / 2, N)` of `ZMod N` lifts to a
progression in `ℕ` after possibly reversing the order of its terms. -/

private theorem val_add_nsmul_of_le {N : ℕ} [NeZero N] (a d : ZMod N) (hd : d.val ≤ N / 2)
    (L : ℕ) (h : ∀ i ≤ L, N / 2 < (a + i • d).val) :
    ∀ i ≤ L, (a + i • d).val = a.val + i * d.val := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := h (i + 1) hi
    have hlt := ZMod.val_lt (a + i • d)
    have hsucc : a + (i + 1) • d = (a + i • d) + d := by rw [succ_nsmul]; abel
    rw [hsucc, ZMod.val_add, h1] at h2 ⊢
    rw [h1] at hlt
    generalize hu : a.val + i * d.val = u at h2 hlt ⊢
    have hlt2 : u + d.val < N := by
      by_contra hcon
      push Not at hcon
      have hmod : (u + d.val) % N = u + d.val - N := by
        rw [Nat.mod_eq_sub_mod hcon, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at h2
      omega
    rw [Nat.mod_eq_of_lt hlt2, ← hu]
    ring

private theorem exists_nat_ap_of_upper_half {N : ℕ} [NeZero N] (m : ℕ) (a d : ZMod N)
    (hd : d ≠ 0) (h : ∀ j : ℕ, j < m + 2 → N / 2 < (a + j • d).val) :
    ∃ a₀ d₀ : ℕ, 0 < d₀ ∧
      ∀ i : ℕ, i < m + 2 → ∃ j : ℕ, j < m + 2 ∧ (a + j • d).val = a₀ + i * d₀ := by
  have hdv0 : d.val ≠ 0 := fun h0 => hd ((ZMod.val_eq_zero d).mp h0)
  by_cases hdv : d.val ≤ N / 2
  · exact ⟨a.val, d.val, Nat.pos_of_ne_zero hdv0, fun i hi =>
      ⟨i, hi, val_add_nsmul_of_le a d hdv (m + 1) (fun i hi => h i (by omega)) i (by omega)⟩⟩
  · push Not at hdv
    have hnd : (-d).val = N - d.val := by rw [ZMod.neg_val]; simp [hd]
    have hdlt := ZMod.val_lt d
    have key : ∀ i ≤ m + 1, a + (m + 1) • d + i • (-d) = a + (m + 1 - i) • d := by
      intro i hi
      have hsplit : (m + 1) • d = (m + 1 - i) • d + i • d := by
        rw [← add_nsmul, Nat.sub_add_cancel hi]
      rw [hsplit, smul_neg]
      abel
    have h' : ∀ i ≤ m + 1, N / 2 < (a + (m + 1) • d + i • (-d)).val := fun i hi => by
      rw [key i hi]; exact h _ (by omega)
    refine ⟨(a + (m + 1) • d).val, (-d).val, by rw [hnd]; omega,
      fun i hi => ⟨m + 1 - i, by omega, ?_⟩⟩
    rw [← key i (by omega)]
    exact val_add_nsmul_of_le _ (-d) (by rw [hnd]; omega) (m + 1) h' i (by omega)

/-! ### Consequences of the prime number theorem -/

private theorem eventually_primeCounting_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((n : ℝ) / Real.log n) ≤ (Nat.primeCounting n : ℝ) ∧
        (Nat.primeCounting n : ℝ) ≤ (1 + ε) * ((n : ℝ) / Real.log n) := by
  filter_upwards [PrimeNumberTheoremWanted.prime_number_theorem.isLittleO.def hε] with n hn
  have hL : 0 ≤ (n : ℝ) / Real.log n :=
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n)
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg hL] at hn
  have h := abs_le.mp hn
  constructor <;> linarith [h.1, h.2]

private theorem eventually_primeCounting_half_le :
    ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting (n / 2) : ℝ) ≤ 2 / 3 * (Nat.primeCounting n : ℝ) := by
  have hb := eventually_primeCounting_bounds (ε := 1 / 20) (by norm_num)
  have hhalf : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  have hlog : Tendsto (fun n : ℕ => Real.log ((n / 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hhalf)
  filter_upwards [hb, hhalf.eventually hb, hlog.eventually_ge_atTop 10,
    hhalf.eventually_ge_atTop 1] with n hn hX hlX hX1
  have h2X : 2 * (n / 2) ≤ n := by omega
  have h3X : n ≤ 3 * (n / 2) := by omega
  generalize n / 2 = X at hX hlX hX1 h2X h3X ⊢
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hx0 : (0 : ℝ) < X := by linarith
  have hy2 : 2 * (X : ℝ) ≤ n := by exact_mod_cast h2X
  have hy3 : (n : ℝ) ≤ 3 * X := by exact_mod_cast h3X
  have hy0 : (0 : ℝ) < n := by linarith
  have hlxy : Real.log X ≤ Real.log n := Real.log_le_log hx0 (by linarith)
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hly : Real.log n ≤ 2 + Real.log X := by
    calc Real.log n ≤ Real.log (3 * X) := Real.log_le_log hy0 hy3
      _ = Real.log 3 + Real.log X := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ 2 + Real.log X := by linarith
  have hlx0 : 0 < Real.log X := by linarith
  have hly0 : 0 < Real.log n := by linarith
  have key : (X : ℝ) / Real.log X ≤ (38 * n) / (63 * Real.log n) := by
    rw [div_le_div_iff₀ hlx0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hly hx0.le, mul_le_mul_of_nonneg_right hy2 hlx0.le,
      mul_le_mul_of_nonneg_left hlX hx0.le]
  calc (Nat.primeCounting X : ℝ) ≤ (1 + 1 / 20) * ((X : ℝ) / Real.log X) := hX.2
    _ ≤ (1 + 1 / 20) * ((38 * n) / (63 * Real.log n)) := by gcongr
    _ = 2 / 3 * ((1 - 1 / 20) * ((n : ℝ) / Real.log n)) := by ring
    _ ≤ 2 / 3 * (Nat.primeCounting n : ℝ) := by gcongr; exact hn.1

private theorem eventually_log_pow_div_lt (K : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (K * Real.log N) ^ k / (N : ℝ) < c := by
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).const_mul (K ^ k)).comp
    tendsto_natCast_atTop_atTop
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hc)] with N hN
  simp only [Function.comp_apply, one_mul, add_zero] at hN
  rwa [mul_pow, mul_div_assoc]

/-! ### A dyadic interval carrying a positive proportion of the set -/

open scoped Classical in
private theorem frequently_dyadic (A : Set ℕ) {α : ℝ} (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) :
    ∃ᶠ M : ℕ in atTop,
      α / 6 * (Nat.primeCounting M : ℝ) ≤ (((Finset.Ioc (M / 2) M).filter (· ∈ A)).card : ℝ) := by
  rw [Filter.frequently_atTop]
  intro M₀
  by_contra hcon
  push Not at hcon
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp eventually_primeCounting_half_le
  have claim : ∀ M : ℕ, (((Finset.Icc 1 M).filter (· ∈ A)).card : ℝ) ≤
      ((M₀ + M₁ + 1 : ℕ) : ℝ) + α / 2 * (Nat.primeCounting M : ℝ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | _ M ih =>
      have hπ0 : (0 : ℝ) ≤ Nat.primeCounting M := Nat.cast_nonneg _
      rcases lt_or_ge M (M₀ + M₁ + 1) with hMB | hMB
      · have h1 : ((Finset.Icc 1 M).filter (· ∈ A)).card ≤ M :=
          (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (((Finset.Icc 1 M).filter (· ∈ A)).card : ℝ) ≤ ((M₀ + M₁ + 1 : ℕ) : ℝ) := by
          exact_mod_cast h1.trans hMB.le
        nlinarith
      · have hsub : (Finset.Icc 1 M).filter (· ∈ A) ⊆
            (Finset.Icc 1 (M / 2)).filter (· ∈ A) ∪ (Finset.Ioc (M / 2) M).filter (· ∈ A) := by
          intro x hx
          rw [Finset.mem_filter, Finset.mem_Icc] at hx
          rcases le_or_gt x (M / 2) with h | h
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx.1.1, h⟩, hx.2⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hx.1.2⟩, hx.2⟩)
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hcardR : (((Finset.Icc 1 M).filter (· ∈ A)).card : ℝ) ≤
            (((Finset.Icc 1 (M / 2)).filter (· ∈ A)).card : ℝ) +
              (((Finset.Ioc (M / 2) M).filter (· ∈ A)).card : ℝ) := by exact_mod_cast hcard
        have h1 := ih (M / 2) (by omega)
        have h2 := hcon M (by omega)
        have h3 := hM₁ M (by omega)
        nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ α / 2)]
  have hπ := (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).eventually_gt_atTop
    (2 * ((M₀ + M₁ + 1 : ℕ) : ℝ) / α)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hπ
  obtain ⟨N, hN, hNd⟩ := hdens M₂
  have h1 := claim N
  have h2 : 2 * ((M₀ + M₁ + 1 : ℕ) : ℝ) / α < (Nat.primeCounting N : ℝ) := hM₂ N hN
  rw [div_lt_iff₀ hα] at h2
  nlinarith

open scoped Classical in
private theorem ncard_inter_Icc (A : Set ℕ) (N : ℕ) :
    (A ∩ Set.Icc 1 N).ncard = ((Finset.Icc 1 N).filter (· ∈ A)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
  tauto

/-! ### Elementary inequalities -/

private theorem le_mul_self_of_half_lt {N v : ℕ} (hv : N / 2 < v) : N ≤ v * v := by
  have hv' : N / 2 + 1 ≤ v := hv
  have h1 : N ≤ 2 * (N / 2) + 1 := by omega
  nlinarith [Nat.mul_le_mul hv' hv']

private theorem mul_le_sq_of_half_lt {W N v b : ℕ} (hv : N / 2 < v) :
    W * N ≤ (W * v + b) ^ 2 := by
  have h1 := le_mul_self_of_half_lt hv
  nlinarith [Nat.mul_le_mul_left W h1, Nat.mul_le_mul_right (v * v) (Nat.le_mul_self W),
    Nat.zero_le (W * v * b)]

private theorem mul_add_le_sq {W N v b : ℕ} (hv : v < N) (hb : b < W) (hWN : W ≤ N) :
    W * v + b ≤ N ^ 2 := by
  have hv' : v + 1 ≤ N := hv
  nlinarith [Nat.mul_le_mul_left W hv', Nat.mul_le_mul_right N hWN]

/-! ### The window, the residue class and the weight -/

open scoped Classical in
/-- A scale `M`, and a modulus `N ≡ 1 (mod F)` with `M < W N ≤ 2 M`, such that the window
`[W (N / 2 + 1), W N)` carries `≫ M / log M` elements of `A`. -/
private theorem exists_window (A : Set ℕ) {α : ℝ} (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ))
    {W F : ℕ} (hW : 0 < W) (hF : 0 < F) {Q : ℕ → Prop} (hQ : ∀ᶠ N in atTop, Q N) :
    ∃ M N : ℕ, Q N ∧ Nat.Coprime N F ∧ 2 ≤ M ∧ M < W * N ∧ W * N ≤ 2 * M ∧
      α / 24 * ((M : ℝ) / Real.log M) ≤
        (((Finset.Ico (W * (N / 2 + 1)) (W * N)).filter (· ∈ A)).card : ℝ) := by
  have hNof : Tendsto (fun M : ℕ => M / W / F * F + F + 1) atTop atTop := by
    refine tendsto_atTop_mono (fun M => ?_) (Nat.tendsto_div_const_atTop hW.ne')
    have := Nat.lt_div_mul_add (a := M / W) hF
    omega
  have hπ : Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hMev : ∀ᶠ M : ℕ in atTop, (W : ℝ) * ((F : ℝ) + 4) ≤ α / 12 * (Nat.primeCounting M : ℝ) ∧
      1 / 2 * ((M : ℝ) / Real.log M) ≤ (Nat.primeCounting M : ℝ) ∧ W * (F + 1) + 2 ≤ M := by
    have h1 := hπ.eventually_ge_atTop (12 / α * ((W : ℝ) * ((F : ℝ) + 4)))
    have h2 := eventually_primeCounting_bounds (ε := 1 / 2) (by norm_num)
    filter_upwards [h1, h2, eventually_ge_atTop (W * (F + 1) + 2)] with M h1 h2 h3
    refine ⟨?_, by linarith [h2.1], h3⟩
    have h1' : 12 / α * ((W : ℝ) * ((F : ℝ) + 4)) ≤ (Nat.primeCounting M : ℝ) := h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hα] at h1'
    linarith
  obtain ⟨M, hD, ⟨hM1, hM2, hM3⟩, hQN⟩ :=
    ((frequently_dyadic A hα hdens).and_eventually (hMev.and (hNof.eventually hQ))).exists
  obtain ⟨N, hN_def⟩ : ∃ N, N = M / W / F * F + F + 1 := ⟨_, rfl⟩
  have hQN' : Q N := by rw [hN_def]; exact hQN
  have hcop : Nat.Coprime N F := by
    have : N = (M / W / F + 1) * F + 1 := by rw [hN_def]; ring
    rw [this, Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left F
  have hq1 : M / W * W ≤ M := Nat.div_mul_le_self M W
  have hq2 : M < M / W * W + W := Nat.lt_div_mul_add hW
  have hr1 : M / W / F * F ≤ M / W := Nat.div_mul_le_self _ F
  have hr2 : M / W < M / W / F * F + F := Nat.lt_div_mul_add hF
  have hNq1 : M / W + 2 ≤ N := by omega
  have hNq2 : N ≤ M / W + F + 1 := by omega
  have hWN1 : M < W * N := by nlinarith [Nat.mul_le_mul_left W hNq1]
  have hWN2 : W * N ≤ 2 * M := by nlinarith [Nat.mul_le_mul_left W hNq2]
  have hWN3 : W * (N / 2 + 1) ≤ M / 2 + W * (F + 4) + 1 := by
    have h2 : 2 * (N / 2) ≤ N := by omega
    have hM2' : M ≤ 2 * (M / 2) + 1 := by omega
    nlinarith [Nat.mul_le_mul_left W h2, Nat.mul_le_mul_left W hNq2, Nat.zero_le (W * F)]
  refine ⟨M, N, hQN', hcop, by omega, hWN1, hWN2, ?_⟩
  have hS0 : (Finset.Ioc (M / 2) M).filter (· ∈ A) ⊆ Finset.Ioc (M / 2) (M / 2 + W * (F + 4)) ∪
      (Finset.Ico (W * (N / 2 + 1)) (W * N)).filter (· ∈ A) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Ioc] at hx
    rcases le_or_gt x (M / 2 + W * (F + 4)) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨hx.1.1, h⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hx.2⟩)
  have h := (Finset.card_le_card hS0).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at h
  have h' : (((Finset.Ioc (M / 2) M).filter (· ∈ A)).card : ℝ) ≤
      ((W * (F + 4) : ℕ) : ℝ) +
        (((Finset.Ico (W * (N / 2 + 1)) (W * N)).filter (· ∈ A)).card : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  have h2 := mul_le_mul_of_nonneg_left hM2 (by positivity : (0 : ℝ) ≤ α / 12)
  linarith

open scoped Classical in
/-- Pigeonhole over the residues modulo `W`: the elements of `A` in the window
`[W (N / 2 + 1), W N)` are primes coprime to `W`, so one residue class `b` carries a `1 / φ(W)`
share of them, which are the values `W n + b` with `n` in the upper half of `ZMod N`. -/
private theorem exists_residue (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) {W N : ℕ} [NeZero N]
    (hW : 0 < W) (hN : 2 ≤ N) :
    ∃ b : ℕ, b < W ∧ Nat.Coprime b W ∧
      ((((Finset.Ico (W * (N / 2 + 1)) (W * N)).filter (· ∈ A)).card : ℝ) / Nat.totient W ≤
        (((Finset.univ : Finset (ZMod N)).filter
          (fun z => N / 2 < z.val ∧ W * z.val + b ∈ A)).card : ℝ)) := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = (Finset.Ico (W * (N / 2 + 1)) (W * N)).filter (· ∈ A) :=
    ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, t = (Finset.range W).filter (fun b => W.Coprime b) :=
    ⟨_, rfl⟩
  have htcard : t.card = Nat.totient W := by rw [ht, Nat.totient_eq_card_coprime]
  have hφ : 0 < Nat.totient W := Nat.totient_pos.mpr hW
  have hmaps : ∀ x ∈ s, x % W ∈ t := by
    intro x hx
    rw [hs, Finset.mem_filter, Finset.mem_Ico] at hx
    have hp := hA x hx.2
    have h2 : 2 ≤ N / 2 + 1 := by omega
    have hxW : W < x := by nlinarith [Nat.mul_le_mul_left W h2]
    have hcx : Nat.Coprime x W := (Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hdvd => absurd (Nat.le_of_dvd hW hdvd) (by omega))
    have h1 : Nat.Coprime (x % W) W := by
      change Nat.gcd (x % W) W = 1
      rw [← Nat.gcd_rec]
      exact hcx.symm
    rw [ht]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW), h1.symm⟩
  have hφR : (0 : ℝ) < Nat.totient W := by exact_mod_cast hφ
  obtain ⟨b, hbt, hb⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (s.card : ℝ) / Nat.totient W) hmaps (Finset.card_pos.mp (htcard ▸ hφ))
    (le_of_eq (by rw [htcard, nsmul_eq_mul]; field_simp))
  rw [ht, Finset.mem_filter, Finset.mem_range] at hbt
  refine ⟨b, hbt.1, hbt.2.symm, hb.trans ?_⟩
  have hmem : ∀ x ∈ {x ∈ s | x % W = b}, x / W < N ∧ N / 2 < x / W ∧ W * (x / W) + b = x ∧
      x ∈ A := by
    intro x hx
    rw [Finset.mem_filter, hs, Finset.mem_filter, Finset.mem_Ico] at hx
    refine ⟨(Nat.div_lt_iff_lt_mul hW).mpr (by rw [mul_comm]; exact hx.1.1.2), ?_, ?_, hx.1.2⟩
    · have := (Nat.le_div_iff_mul_le hW).mpr
        (by rw [mul_comm]; exact hx.1.1.1 : (N / 2 + 1) * W ≤ x)
      omega
    · have := Nat.div_add_mod x W
      omega
  have hcard := Finset.card_le_card_of_injOn (fun x => ((x / W : ℕ) : ZMod N))
    (s := {x ∈ s | x % W = b})
    (t := (Finset.univ : Finset (ZMod N)).filter (fun z => N / 2 < z.val ∧ W * z.val + b ∈ A))
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4⟩ := hmem x hx
      change ((x / W : ℕ) : ZMod N) ∈ (Finset.univ.filter _ : Finset (ZMod N))
      rw [Finset.mem_filter, ZMod.val_cast_of_lt h1, h3]
      exact ⟨Finset.mem_univ _, h2, h4⟩)
    (fun x hx y hy hxy => by
      obtain ⟨hx1, -, hx3, -⟩ := hmem x hx
      obtain ⟨hy1, -, hy3, -⟩ := hmem y hy
      have h := congrArg ZMod.val hxy
      simp only [ZMod.val_cast_of_lt hx1, ZMod.val_cast_of_lt hy1] at h
      rw [← hx3, ← hy3, h])
  exact_mod_cast hcard

/-- The arithmetic behind the lower bound on the mean of the weight. -/
private theorem mean_bound_arith {α δm φ W N M Lm Lw sc Tc : ℝ} (hα : 0 < α) (hδm : 0 < δm)
    (hφ : 0 < φ) (hW : 0 < W) (hLm : 0 < Lm) (hLmw : Lm ≤ Lw) (hM : 0 < M)
    (hMWN : W * N ≤ 2 * M) (hsc : α / 24 * (M / Lm) ≤ sc) (hTc : sc / φ ≤ Tc) :
    α * δm / 96 * N ≤ Tc * (δm * (φ / W) * (Lw / 2)) := by
  have hLw : 0 < Lw := lt_of_lt_of_le hLm hLmw
  have hX : W * N / 2 ≤ M / Lm * Lw := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hLm]
    nlinarith [mul_le_mul_of_nonneg_left hLmw hM.le, mul_le_mul_of_nonneg_right hMWN hLm.le]
  have hℓ0 : 0 ≤ δm * (φ / W) * (Lw / 2) := by positivity
  calc α * δm / 96 * N = α / 24 * (W * N / 2) * δm / (2 * W) := by field_simp; ring
    _ ≤ α / 24 * (M / Lm * Lw) * δm / (2 * W) := by gcongr
    _ = α / 24 * (M / Lm) * Lw * δm / (2 * W) := by ring
    _ ≤ sc * Lw * δm / (2 * W) := by gcongr
    _ = sc / φ * (δm * (φ / W) * (Lw / 2)) := by field_simp
    _ ≤ Tc * (δm * (φ / W) * (Lw / 2)) := mul_le_mul_of_nonneg_right hTc hℓ0

/-- If the progression density of a bounded weight `f ≥ 0` exceeds the contribution
`B ^ (m + 2) / N` of the trivial progressions, then `f` is nonzero along a nontrivial
`(m + 2)`-term progression. -/
private theorem exists_ap_of_expect {N : ℕ} [NeZero N] (m : ℕ) (f : ZMod N → ℝ) {B c : ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hfB : ∀ z, f z ≤ B) (hBc : B ^ (m + 2) / N < c)
    (hc : c ≤ 𝔼 a : ZMod N, 𝔼 d : ZMod N, ∏ j : Fin (m + 2), f (a + (j : ℕ) • d)) :
    ∃ a d : ZMod N, d ≠ 0 ∧ ∀ j : Fin (m + 2), f (a + (j : ℕ) • d) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hinner : ∀ a : ZMod N,
      (𝔼 d : ZMod N, ∏ j : Fin (m + 2), f (a + (j : ℕ) • d)) ≤ B ^ (m + 2) / N := by
    intro a
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, Finset.sum_eq_single (0 : ZMod N)]
    · gcongr
      simp only [smul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (hf0 a) (hfB a) _
    · intro d _ hd
      obtain ⟨j, hj⟩ := hcon a d hd
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 := Finset.expect_le (s := (Finset.univ : Finset (ZMod N))) Finset.univ_nonempty
    (fun a _ => hinner a)
  linarith

/-! ### The main argument -/

open scoped Classical in
private theorem green_tao_aux (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime) {α : ℝ} (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ))
    (m : ℕ) : ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < m + 2 → a + i * d ∈ A := by
  have hδm : 0 < majorantScale m := majorantScale_pos m
  obtain ⟨c, hc, η, hη, Nrs, hrs⟩ := RelativeSzemeredi.relative_szemeredi m
    (α * majorantScale m / 96) (div_pos (mul_pos hα hδm) (by norm_num))
  obtain ⟨w₀, hpm⟩ := exists_prime_majorant m η hη
  obtain ⟨Npm, hpmw⟩ := hpm w₀ le_rfl
  have hW : 0 < primorial w₀ := primorial_pos w₀
  have hF : 0 < (m + 1).factorial := Nat.factorial_pos _
  set δm := majorantScale m with hδm_def
  set W := primorial w₀ with hW_def
  set F := (m + 1).factorial with hF_def
  obtain ⟨M, N, ⟨hNrs, hNpm, hNW, hNc⟩, hcop, hM2, hWN1, hWN2, hwin⟩ :=
    exists_window A hα hdens hW hF ((eventually_ge_atTop Nrs).and ((eventually_ge_atTop Npm).and
      ((eventually_ge_atTop (W + 4)).and (eventually_log_pow_div_lt (2 * δm) (m + 2) hc))))
  have : NeZero N := ⟨by omega⟩
  obtain ⟨b₀, hb₀W, hb₀cop, hT⟩ := exists_residue A hA (N := N) hW (by omega)
  obtain ⟨hpr, hdom⟩ := hpmw N hNpm b₀ hb₀W.le hb₀cop
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hR1 : 1 < (N : ℝ) ^ majorantExponent m := Real.one_lt_rpow hN1 (majorantExponent_pos m)
  -- the weight
  obtain ⟨P, hP⟩ : ∃ P : ZMod N → Prop,
      P = fun z => N / 2 < z.val ∧ W * z.val + b₀ ∈ A := ⟨_, rfl⟩
  have hPiff : ∀ z, P z ↔ N / 2 < z.val ∧ W * z.val + b₀ ∈ A := fun z => by rw [hP]
  obtain ⟨g, hg⟩ : ∃ g : ZMod N → ℝ, g = fun z => δm * ((Nat.totient W : ℝ) / (W : ℝ)) *
      Real.log ((W * z.val + b₀ : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ZMod N → ℝ, f = fun z => if P z then g z else 0 := ⟨_, rfl⟩
  have hgval : ∀ z, g z = δm * ((Nat.totient W : ℝ) / (W : ℝ)) *
      Real.log ((W * z.val + b₀ : ℕ) : ℝ) := fun z => by rw [hg]
  have hfval : ∀ z, f z = if P z then g z else 0 := fun z => by rw [hf]
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hφW : (Nat.totient W : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one hWR]; exact_mod_cast Nat.totient_le W
  have hφW0 : 0 ≤ (Nat.totient W : ℝ) / (W : ℝ) := by positivity
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    rw [hfval]
    split_ifs
    · rw [hgval]; exact mul_nonneg (mul_nonneg hδm.le hφW0) (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hfν : ∀ z, 0 ≤ f z ∧ f z ≤ primeMajorant W b₀ ((N : ℝ) ^ majorantExponent m) z :=
    fun z => by
    refine ⟨hf0 z, ?_⟩
    rw [hfval]
    split_ifs with hPz
    · rw [hPiff] at hPz
      rw [hgval]
      exact hdom z hPz.1 (hA _ hPz.2)
    · exact primeMajorant_nonneg W b₀ hR1 z
  -- the mean of the weight
  have hWNpos : (0 : ℝ) < ((W * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hW (by omega)
  have hfT : ∀ z ∈ (Finset.univ : Finset (ZMod N)).filter P,
      δm * ((Nat.totient W : ℝ) / W) * (Real.log ((W * N : ℕ) : ℝ) / 2) ≤ f z := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hPz := hz.2
    simp only [hfval, hPz, ↓reduceIte, hgval]
    rw [hPiff] at hPz
    have hsq : W * N ≤ (W * z.val + b₀) ^ 2 := mul_le_sq_of_half_lt hPz.1
    have hpos : (0 : ℝ) < ((W * z.val + b₀ : ℕ) : ℝ) := by exact_mod_cast (hA _ hPz.2).pos
    have hlog2 : Real.log ((W * N : ℕ) : ℝ) ≤ 2 * Real.log ((W * z.val + b₀ : ℕ) : ℝ) := by
      calc Real.log ((W * N : ℕ) : ℝ) ≤ Real.log (((W * z.val + b₀ : ℕ) : ℝ) ^ 2) :=
            Real.log_le_log hWNpos (by exact_mod_cast hsq)
        _ = 2 * Real.log ((W * z.val + b₀ : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hδm.le hφW0)
  have hTP : (Finset.univ : Finset (ZMod N)).filter P =
      (Finset.univ : Finset (ZMod N)).filter (fun z => N / 2 < z.val ∧ W * z.val + b₀ ∈ A) :=
    Finset.filter_congr (fun z _ => hPiff z)
  have hsum : (((Finset.univ : Finset (ZMod N)).filter P).card : ℝ) *
      (δm * ((Nat.totient W : ℝ) / W) * (Real.log ((W * N : ℕ) : ℝ) / 2)) ≤ ∑ z, f z := by
    have h1 := Finset.card_nsmul_le_sum _ f _ hfT
    rw [nsmul_eq_mul] at h1
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => hf0 z))
  have hNpos : (0 : ℝ) < N := by linarith
  have hexp : α * δm / 96 ≤ 𝔼 z, f z := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ hNpos]
    refine le_trans ?_ hsum
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hLm : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hLmw : Real.log M ≤ Real.log ((W * N : ℕ) : ℝ) :=
      Real.log_le_log hMpos (by exact_mod_cast hWN1.le)
    have hMWN : (W : ℝ) * N ≤ 2 * M := by exact_mod_cast hWN2
    rw [hTP]
    exact mean_bound_arith hα hδm (by exact_mod_cast Nat.totient_pos.mpr hW) hWR hLm hLmw hMpos
      hMWN hwin hT
  -- the relative Szemerédi theorem
  have hcount := hrs N hNrs hcop _ f hpr hfν hexp
  -- the trivial progressions contribute less than `c`
  have hfB : ∀ z, f z ≤ 2 * δm * Real.log N := by
    intro z
    rw [hfval]
    split_ifs with hPz
    · rw [hgval]
      rw [hPiff] at hPz
      have hpos : (0 : ℝ) < ((W * z.val + b₀ : ℕ) : ℝ) := by exact_mod_cast (hA _ hPz.2).pos
      have hle : W * z.val + b₀ ≤ N ^ 2 := mul_add_le_sq (ZMod.val_lt z) hb₀W (by omega)
      have hlog : Real.log ((W * z.val + b₀ : ℕ) : ℝ) ≤ 2 * Real.log N := by
        calc Real.log ((W * z.val + b₀ : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
              Real.log_le_log hpos (by exact_mod_cast hle)
          _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
      calc δm * ((Nat.totient W : ℝ) / W) * Real.log ((W * z.val + b₀ : ℕ) : ℝ)
          ≤ δm * 1 * (2 * Real.log N) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hφW hδm.le) hlog (Real.log_natCast_nonneg _)
              (by positivity)
        _ = 2 * δm * Real.log N := by ring
    · exact mul_nonneg (by positivity) (Real.log_natCast_nonneg N)
  obtain ⟨a, d, hd, hnz⟩ := exists_ap_of_expect m f hf0 hfB hNc hcount
  have hcond : ∀ j : Fin (m + 2),
      N / 2 < (a + (j : ℕ) • d).val ∧ W * (a + (j : ℕ) • d).val + b₀ ∈ A := by
    intro j
    rw [← hPiff]
    by_contra hPn
    exact hnz j (by simp only [hfval, hPn, ↓reduceIte])
  obtain ⟨a₀, d₀, hd₀, hap⟩ :=
    exists_nat_ap_of_upper_half m a d hd (fun j hj => (hcond ⟨j, hj⟩).1)
  refine ⟨W * a₀ + b₀, W * d₀, Nat.mul_pos hW hd₀, fun i hi => ?_⟩
  obtain ⟨j, hj, hjv⟩ := hap i hi
  have h : W * (a + j • d).val + b₀ ∈ A := (hcond ⟨j, hj⟩).2
  rw [hjv] at h
  convert h using 1
  ring

/-! ### The Green–Tao theorem -/

/-- **Green–Tao theorem, relative density form, existence version** (Green and Tao 2008,
Theorem 1.2; Conlon–Fox–Zhao, Section 10). Let `A` be a set of primes and `α > 0` such that
`|A ∩ [1, N]| ≥ α π(N)` for infinitely many `N`. Then `A` contains an arithmetic progression
`a, a + d, …, a + (k - 1) d` with `d > 0` of every length `k`. See also
`green_tao_relative_density_frequently` and `green_tao_relative_density_infinite`. -/
public theorem green_tao_relative_density (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime)
    (α : ℝ) (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ))
    (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A := by
  obtain ⟨a, d, hd, h⟩ := green_tao_aux A hA hα (fun N₀ => by
    obtain ⟨N, hN, h⟩ := hdens N₀
    exact ⟨N, hN, by rwa [ncard_inter_Icc] at h⟩) k
  exact ⟨a, d, hd, fun i hi => h i (by omega)⟩

/-- **Green–Tao theorem, upper density form, existence version** (Green and Tao 2008,
Theorem 1.2). A set `A` of primes with positive relative upper density
`limsup |A ∩ [1, N]| / π(N) > 0` contains an arithmetic progression with positive common
difference of every length `k`. See also `green_tao_relative_density_frequently` and
`green_tao_relative_density_infinite`. -/
public theorem green_tao_limsup (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime)
    (hdens : 0 < Filter.limsup (fun N : ℕ =>
      ((A ∩ Set.Icc 1 N).ncard : ℝ) / (Nat.primeCounting N : ℝ))
      Filter.atTop)
    (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A := by
  set L := Filter.limsup (fun N : ℕ =>
    ((A ∩ Set.Icc 1 N).ncard : ℝ) / (Nat.primeCounting N : ℝ)) Filter.atTop with hL
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun N : ℕ =>
      ((A ∩ Set.Icc 1 N).ncard : ℝ) / (Nat.primeCounting N : ℝ)) :=
    isCoboundedUnder_le_of_le atTop (fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hfreq := frequently_lt_of_lt_limsup hcob (half_lt_self hdens)
  refine green_tao_relative_density A hA (L / 2) (half_pos hdens) (fun N₀ => ?_) k
  obtain ⟨N, hN, hlt⟩ := Filter.frequently_atTop.mp hfreq N₀
  refine ⟨N, hN, ?_⟩
  have hπ : (0 : ℝ) < Nat.primeCounting N := by
    rcases (Nat.cast_nonneg (Nat.primeCounting N) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hlt
      linarith [half_pos hdens]
  rw [lt_div_iff₀ hπ] at hlt
  exact hlt.le

/-- **Green–Tao theorem, relative density form, with unbounded starting points** (Green and Tao
2008, Theorem 1.2). Under the hypotheses of `green_tao_relative_density`, for every length `k`
and every bound `B`, the set `A` contains a progression `a, a + d, …, a + (k - 1) d` with `d > 0`
and `a ≥ B`. -/
public theorem green_tao_relative_density_frequently (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime)
    (α : ℝ) (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ))
    (k B : ℕ) :
    ∃ a ≥ B, ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A := by
  obtain ⟨a, d, hd, h⟩ := green_tao_relative_density A hA α hα hdens (B + k)
  refine ⟨a + B * d, by nlinarith, d, hd, fun i hi => ?_⟩
  have h' := h (B + i) (by omega)
  convert h' using 1
  ring

/-- **Green–Tao theorem, relative density form** (Green and Tao 2008, Theorem 1.2). Under the
hypotheses of `green_tao_relative_density`, for every length `k` there are infinitely many pairs
`(a, d)` with `d > 0` such that `a, a + d, …, a + (k - 1) d` all lie in `A`. -/
public theorem green_tao_relative_density_infinite (A : Set ℕ) (hA : ∀ p ∈ A, p.Prime)
    (α : ℝ) (hα : 0 < α)
    (hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      α * (Nat.primeCounting N : ℝ) ≤ ((A ∩ Set.Icc 1 N).ncard : ℝ))
    (k : ℕ) :
    Set.Infinite {p : ℕ × ℕ | 0 < p.2 ∧ ∀ i : ℕ, i < k → p.1 + i * p.2 ∈ A} := by
  intro hfin
  obtain ⟨a, ha, d, hd, h⟩ := green_tao_relative_density_frequently A hA α hα hdens k
    (hfin.toFinset.sup Prod.fst + 1)
  have hmem : (a, d) ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨hd, h⟩
  have hle : a ≤ hfin.toFinset.sup Prod.fst := Finset.le_sup (f := Prod.fst) hmem
  omega

private theorem ncard_primes_inter_Icc (N : ℕ) :
    ({p : ℕ | p.Prime} ∩ Set.Icc 1 N).ncard = Nat.primeCounting N := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_coe,
    Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, h.2.one_le, h.1⟩⟩

/-- The primes have relative density `1` in themselves. -/
private theorem primes_relative_density (N₀ : ℕ) : ∃ N : ℕ, N₀ ≤ N ∧
    1 * (Nat.primeCounting N : ℝ) ≤ (({p : ℕ | p.Prime} ∩ Set.Icc 1 N).ncard : ℝ) :=
  ⟨N₀, le_rfl, by rw [ncard_primes_inter_Icc, one_mul]⟩

/-- **Green–Tao theorem, existence version** (Green and Tao 2008, Theorem 1.1). The primes
contain an arithmetic progression `a, a + d, …, a + (k - 1) d` with `d > 0` of every length `k`.
See also `green_tao_frequently` and `green_tao_infinite`. -/
public theorem green_tao (k : ℕ) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → (a + i * d).Prime :=
  green_tao_relative_density {p : ℕ | p.Prime} (fun _ h => h) 1 one_pos
    primes_relative_density k

/-- **Green–Tao theorem, with unbounded starting points** (Green and Tao 2008, Theorem 1.1). For
every length `k` and every bound `B`, the primes contain a progression
`a, a + d, …, a + (k - 1) d` with `d > 0` and `a ≥ B`. -/
public theorem green_tao_frequently (k B : ℕ) :
    ∃ a ≥ B, ∃ d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → (a + i * d).Prime :=
  green_tao_relative_density_frequently {p : ℕ | p.Prime} (fun _ h => h) 1 one_pos
    primes_relative_density k B

/-- **Green–Tao theorem** (Green and Tao 2008, Theorem 1.1). For every length `k` there are
infinitely many pairs `(a, d)` with `d > 0` such that `a, a + d, …, a + (k - 1) d` are all
prime. -/
public theorem green_tao_infinite (k : ℕ) :
    Set.Infinite {p : ℕ × ℕ | 0 < p.2 ∧ ∀ i : ℕ, i < k → (p.1 + i * p.2).Prime} :=
  green_tao_relative_density_infinite {p : ℕ | p.Prime} (fun _ h => h) 1 one_pos
    primes_relative_density k

/-- **Green–Tao theorem, set form, existence version.** For every `k`, some set of primes is an
arithmetic progression of length `k` in the sense of `Set.IsAPOfLength`. See also
`green_tao_frequently` and `green_tao_infinite`. -/
public theorem green_tao_set (k : ℕ) :
    ∃ S : Set ℕ, S.IsAPOfLength k ∧ ∀ p ∈ S, p.Prime := by
  obtain ⟨a, d, hd, h⟩ := green_tao k
  have hinj : Function.Injective (fun n : Fin k => a + (n : ℕ) • d) := by
    intro x y hxy
    simp only [smul_eq_mul] at hxy
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by omega))
  refine ⟨{a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}, ⟨a, d, ?_, rfl⟩, ?_⟩
  · have hS : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} =
        Set.range (fun n : Fin k => a + (n : ℕ) • d) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_range, Nat.cast_lt]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, hn⟩, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨n, n.isLt, rfl⟩
    rw [hS, ENat.card_congr (Equiv.ofInjective _ hinj).symm, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
  · rintro p ⟨n, hn, rfl⟩
    rw [smul_eq_mul]
    exact h n (by exact_mod_cast hn)

/-- **Green–Tao theorem, colouring form** (van der Waerden's theorem in the primes; a consequence of
Green and Tao 2008, Theorem 1.2: some colour class has positive relative upper density). For every
colouring `c` of the natural numbers with `r ≥ 1` colours and every `k`, some colour class contains
`k` primes in arithmetic progression with positive common difference. -/
public theorem green_tao_monochromatic (k : ℕ) {r : ℕ} (hr : 0 < r) (c : ℕ → Fin r) :
    ∃ a d : ℕ, 0 < d ∧ ∃ γ : Fin r, ∀ i : ℕ, i < k → (a + i * d).Prime ∧ c (a + i * d) = γ := by
  classical
  have hcount : ∀ (γ : Fin r) (N : ℕ), ({p : ℕ | p.Prime ∧ c p = γ} ∩ Set.Icc 1 N).ncard =
      ((Nat.primesLE N).filter (fun p => c p = γ)).card := by
    intro γ N
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.coe_filter,
      Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨h.2.2, h.1.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.2, h.2⟩, h.1.2.one_le, h.1.1⟩⟩
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpig : ∀ N : ℕ, ∃ γ : Fin r, (Nat.primeCounting N : ℝ) / r ≤
      (((Nat.primesLE N).filter (fun p => c p = γ)).card : ℝ) := by
    intro N
    obtain ⟨γ, -, hγ⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := Nat.primesLE N) (t := (Finset.univ : Finset (Fin r))) (f := c)
      (b := (Nat.primeCounting N : ℝ) / r) (fun p _ => Finset.mem_univ _)
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
      (le_of_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.primesLE_card_eq_primeCounting]
        field_simp))
    exact ⟨γ, hγ⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin r, ∃ᶠ N in atTop, (Nat.primeCounting N : ℝ) / r ≤
      (((Nat.primesLE N).filter (fun p => c p = γ)).card : ℝ) := by
    by_contra hcon
    simp only [not_exists] at hcon
    have hall := Filter.eventually_all.mpr fun γ => Filter.not_frequently.mp (hcon γ)
    obtain ⟨N, hN⟩ := hall.exists
    obtain ⟨γ, hγ⟩ := hpig N
    exact hN γ hγ
  have hdens : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 / (r : ℝ) * (Nat.primeCounting N : ℝ) ≤
      (({p : ℕ | p.Prime ∧ c p = γ} ∩ Set.Icc 1 N).ncard : ℝ) := by
    intro N₀
    obtain ⟨N, hN, hle⟩ := Filter.frequently_atTop.mp hγ N₀
    refine ⟨N, hN, ?_⟩
    rw [hcount, one_div_mul_eq_div]
    exact hle
  obtain ⟨a, d, hd, h⟩ := green_tao_relative_density {p : ℕ | p.Prime ∧ c p = γ}
    (fun p hp => hp.1) (1 / r) (one_div_pos.mpr (by exact_mod_cast hr)) hdens k
  exact ⟨a, d, hd, γ, h⟩

end

end MathlibExt.NumberTheory.GreenTao
