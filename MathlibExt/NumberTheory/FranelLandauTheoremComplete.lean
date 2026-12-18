/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.Farey
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import MathlibExt.Analysis.Complex.PhragmenLindelofHalfStrip
import MathlibExt.Analysis.PerronKernel
import MathlibExt.NumberTheory.LSeries.InvRiemannZeta
import MathlibExt.NumberTheory.LSeries.InvRiemannZetaGrowth
import MathlibExt.NumberTheory.LSeries.LindelofOfRiemannHypothesis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Franel–Landau theorem (1924)

This module proves `MetaMathlibExt.franel_landau`: the Riemann hypothesis holds if and only if
the mean-square Farey discrepancy satisfies `∑_{k=0}^{L_N - 1} δ_{N,k}^2 = O(N^{-1 + ε})` for
every `ε > 0`.

## Proof structure

* **Section A (Farey cardinality & Mertens function)**: Identifies `fareyFinset N \ {0}` with
  reduced fractions `a / d` (`1 ≤ a ≤ d ≤ N`, `gcd(a, d) = 1`), proves
  `(fareySeq N).length = 1 + ∑_{d=1}^N φ(d)`, and establishes the quadratic bounds
  `c₁ N² ≤ Φ(N) ≤ N²`.
* **Section B (Landau's reverse implication `∑ δ² → M(N)`)**: Evaluates the Ramanujan sum
  `∑_{r ∈ F_N \ {0}} exp(2πi r) = M(N)`, compares against the vanishing geometric sum
  `∑_{k=1}^{L_N - 1} exp(2πi k / (L_N - 1)) = 0`, and applies Cauchy–Schwarz.
* **Section C (Franel's forward implication `M(N) → ∑ δ²`)**: Proves the exact cube-telescoping
  inequality `(1 / (2 m)) ∑ δ_k^2 ≤ ∫_0^1 (N_F(t) / m - t)^2 dt + 1 / (2 m^2)`, the Möbius
  formula `N_F(t) - m t = -∑_{j=1}^N M(⌊N/j⌋) (Int.fract (j t) - 1/2) - 1/2`, Franel's integral
  `∫_0^1 (Int.fract (a t) - 1/2) (Int.fract (b t) - 1/2) dt = gcd(a, b)^2 / (12 a b)` via the
  Chinese Remainder Theorem, and the `gcd` double-sum bound.
* **Section D (Littlewood's theorem `RH ↔ M(N)`)**: Proves `M(N) = O(N^{1/2 + ε}) → RH` via
  Mellin representation `1/ζ(s) = s ∫_1^∞ M(⌊x⌋) x^{-s-1} dx`, identity theorem, and functional
  equation; and `RH → M(N) = O(N^{1/2 + ε})` via `inv_zeta_le_rpow_uniform_of_riemannHypothesis`,
  Phragmén–Lindelöf on `[1, 2]`, Perron's formula (`PerronKernel.perron_bound`), and Cauchy's
  rectangular integral theorem.
-/

namespace MetaMathlibExt

open scoped BigOperators Asymptotics Real Rat Topology
open ArithmeticFunction Complex Filter MeasureTheory

@[expose] public section

/-! ## Section A: Mertens function and Farey sequence cardinality -/

/-- The Mertens summatory function `M(N) = ∑_{n=1}^N μ(n)`. -/
private def mertens (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ)

/-- The totient summatory function `Φ(N) = ∑_{d=1}^N φ(d)`. -/
private def totientSum (N : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 N, Nat.totient d

/-- The set of coprime pairs `(a, d)` with `1 ≤ a ≤ d ≤ N`. -/
private def fareyPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p => p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2

private lemma mem_fareyPairs {N : ℕ} {p : ℕ × ℕ} :
    p ∈ fareyPairs N ↔ 1 ≤ p.2 ∧ p.2 ≤ N ∧ 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 := by
  simp only [fareyPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hd1, hdN⟩⟩, had, hcop⟩
    exact ⟨hd1, hdN, ha1, had, hcop⟩
  · rintro ⟨hd1, hdN, ha1, had, hcop⟩
    exact ⟨⟨⟨ha1, had.trans hdN⟩, ⟨hd1, hdN⟩⟩, had, hcop⟩

private lemma card_fareyPairs (N : ℕ) : (fareyPairs N).card = totientSum N := by
  unfold totientSum
  have hpart : (fareyPairs N).card =
      ∑ d ∈ Finset.Icc 1 N, ((Finset.Icc 1 d).filter fun a => Nat.Coprime a d).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · rintro ⟨a, d⟩ h
      rw [mem_fareyPairs] at h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
      exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
    · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact Prod.ext heq.2 heq.1
    · rintro ⟨d, a⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at h
      exact ⟨(a, d), mem_fareyPairs.mpr ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩, rfl⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun a _ => a % d) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt a (by omega), ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha.2.gcd_eq_one
  · intro a₁ ha₁ a₂ ha₂ hmod
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    rcases ha₁.1.2.eq_or_lt with rfl | h1lt <;> rcases ha₂.1.2.eq_or_lt with rfl | h2lt
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h2lt] at hmod
      omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt h1lt] at hmod
      omega
    · rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmod
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    by_cases hb0 : b = 0
    · subst hb0
      have hd1 : d = 1 := by simpa [Nat.coprime_zero_right] using hb.2
      subst hd1
      exact ⟨1, by simp, by simp⟩
    · refine ⟨b, ?_, Nat.mod_eq_of_lt hb.1⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hb.2.symm⟩

private lemma fareyFinset_erase_zero_eq_image (N : ℕ) :
    (Farey.fareyFinset N).erase 0 =
      (fareyPairs N).image (fun p => (p.1 : ℚ) / (p.2 : ℚ)) := by
  ext q
  simp only [Finset.mem_erase, Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_image, mem_fareyPairs]
  constructor
  · rintro ⟨hq0, d, ⟨hd1, hdN⟩, a, ⟨_, had⟩, rfl⟩
    have ha0 : a ≠ 0 := by
      intro h; subst h; simp at hq0
    have hq_pos : 0 < ((a : ℤ) /. (d : ℤ) : ℚ) := by
      rw [Rat.divInt_eq_div]
      exact div_pos (by exact_mod_cast (by omega : 0 < a))
        (by exact_mod_cast (by omega : 0 < d))
    set q := ((a : ℤ) /. (d : ℤ) : ℚ)
    refine ⟨(q.num.natAbs, q.den), ⟨?_, ?_, ?_, ?_, q.reduced⟩, ?_⟩
    · exact q.den_pos
    · have hle : q.den ≤ d := by
        have h1 : q = (a : ℚ) / (d : ℚ) := by simp [q, Rat.divInt_eq_div]
        have hden : q.den ∣ d := by
          have : q.num * (d : ℤ) = (a : ℤ) * (q.den : ℤ) := by
            have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (d : ℚ) :=
              (Rat.num_div_den q).trans h1
            have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
            have hqden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
            have hmul : (q.num : ℚ) * (d : ℚ) = (a : ℚ) * (q.den : ℚ) :=
              (div_eq_div_iff hqden0 hd0).mp hq_eq
            exact_mod_cast hmul
          have hcop : IsCoprime (q.den : ℤ) q.num := by
            simpa [Int.isCoprime_iff_nat_coprime, Nat.coprime_comm] using q.reduced.symm
          have hdvd : (q.den : ℤ) ∣ q.num * (d : ℤ) := ⟨(a : ℤ), by linarith⟩
          exact Int.ofNat_dvd.mp (hcop.dvd_of_dvd_mul_left hdvd)
        exact Nat.le_of_dvd (by omega) hden
      exact hle.trans hdN
    · have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
      omega
    · have hq_le1 : q ≤ 1 := by
        rw [show q = (a : ℚ) / (d : ℚ) by simp [q, Rat.divInt_eq_div]]
        rw [div_le_one (by exact_mod_cast (by omega : 0 < d))]
        exact_mod_cast had
      have hnum_le : q.num ≤ (q.den : ℤ) := by
        have := Rat.num_div_den q
        rw [← this, div_le_one (by exact_mod_cast q.den_pos)] at hq_le1
        exact_mod_cast hq_le1
      have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
      omega
    · have hnum_pos : 0 ≤ q.num := (Rat.num_pos.mpr hq_pos).le
      conv_rhs => rw [← Rat.num_div_den q]
      congr 1
      have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos
      have h2 : (q.num : ℚ) = ((q.num.natAbs : ℤ) : ℚ) := by rw [h1]
      rw [h2]
      simp
  · rintro ⟨⟨a, d⟩, ⟨hd1, hdN, ha1, had, _⟩, rfl⟩
    refine ⟨?_, d, ⟨hd1, hdN⟩, a, ⟨Nat.zero_le a, had⟩, ?_⟩
    · exact (div_pos (by exact_mod_cast (by omega : 0 < a))
        (by exact_mod_cast (by omega : 0 < d))).ne'
    · simp [Rat.divInt_eq_div]

private lemma fareyPairs_injOn (N : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) (fareyPairs N) := by
  intro ⟨a₁, d₁⟩ h₁ ⟨a₂, d₂⟩ h₂ heq
  rw [Finset.mem_coe, mem_fareyPairs] at h₁ h₂
  have hd₁ : (d₁ : ℚ) ≠ 0 := by exact_mod_cast (by omega : d₁ ≠ 0)
  have hd₂ : (d₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : d₂ ≠ 0)
  have hmul_q : (a₁ : ℚ) * (d₂ : ℚ) = (a₂ : ℚ) * (d₁ : ℚ) := by
    field_simp [hd₁, hd₂] at heq
    linarith
  have hmul : a₁ * d₂ = a₂ * d₁ := by exact_mod_cast hmul_q
  have hd1_dvd : d₁ ∣ d₂ := h₁.2.2.2.2.symm.dvd_of_dvd_mul_left ⟨a₂, by linarith⟩
  have hd2_dvd : d₂ ∣ d₁ := h₂.2.2.2.2.symm.dvd_of_dvd_mul_left ⟨a₁, by linarith⟩
  have hd_eq : d₁ = d₂ := Nat.dvd_antisymm hd1_dvd hd2_dvd
  subst hd_eq
  have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d₁) hmul
  subst ha_eq
  rfl

private lemma zero_mem_fareyFinset {N : ℕ} (hN : 1 ≤ N) : (0 : ℚ) ∈ Farey.fareyFinset N := by
  simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  exact ⟨1, ⟨le_rfl, hN⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩

private lemma one_mem_fareyFinset {N : ℕ} (hN : 1 ≤ N) : (1 : ℚ) ∈ Farey.fareyFinset N := by
  simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
  exact ⟨1, ⟨le_rfl, hN⟩, 1, ⟨zero_le_one, le_rfl⟩, by simp⟩

private lemma fareySeq_length_eq {N : ℕ} (hN : 1 ≤ N) :
    (Farey.fareySeq N).length = totientSum N + 1 := by
  rw [Farey.fareySeq, Finset.length_sort]
  have hcard := Finset.card_erase_add_one (zero_mem_fareyFinset hN)
  rw [fareyFinset_erase_zero_eq_image, Finset.card_image_of_injOn (fareyPairs_injOn N),
    card_fareyPairs] at hcard
  exact hcard.symm

private lemma fareySeq_strictMono (N : ℕ) : StrictMono (Farey.fareySeq N).get := by
  intro i j hij
  have hle := (List.pairwise_iff_get.mp ((Farey.fareyFinset N).pairwise_sort (· ≤ ·))) i j hij
  have hne := (List.pairwise_iff_get.mp ((Farey.fareyFinset N).sort_nodup (· ≤ ·))) i j hij
  exact lt_of_le_of_ne hle hne

private lemma fareySeq_get_zero {N : ℕ} (hN : 1 ≤ N) :
    (Farey.fareySeq N).get ⟨0, by rw [fareySeq_length_eq hN]; omega⟩ = 0 := by
  have h0mem : (0 : ℚ) ∈ Farey.fareySeq N := by
    rw [Farey.fareySeq, Finset.mem_sort]; exact zero_mem_fareyFinset hN
  have hle : (Farey.fareySeq N).get ⟨0, by rw [fareySeq_length_eq hN]; omega⟩ ≤ 0 := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h0mem
    rw [← hk]
    exact (fareySeq_strictMono N).monotone (Nat.zero_le k)
  have hge : 0 ≤ (Farey.fareySeq N).get ⟨0, by rw [fareySeq_length_eq hN]; omega⟩ := by
    have hmem : (Farey.fareySeq N).get ⟨0, by rw [fareySeq_length_eq hN]; omega⟩ ∈
        Farey.fareyFinset N := by
      rw [← Finset.mem_sort (r := (· ≤ ·))]; exact List.get_mem _ _
    simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hmem
    obtain ⟨d, ⟨hd1, _⟩, a, _, hq⟩ := hmem
    rw [← hq, Rat.divInt_eq_div]
    positivity
  exact le_antisymm hle hge

private lemma fareySeq_get_last {N : ℕ} (hN : 1 ≤ N) :
    (Farey.fareySeq N).get ⟨(Farey.fareySeq N).length - 1,
      by rw [fareySeq_length_eq hN]; omega⟩ = 1 := by
  have h1mem : (1 : ℚ) ∈ Farey.fareySeq N := by
    rw [Farey.fareySeq, Finset.mem_sort]; exact one_mem_fareyFinset hN
  have hge : 1 ≤ (Farey.fareySeq N).get ⟨(Farey.fareySeq N).length - 1,
      by rw [fareySeq_length_eq hN]; omega⟩ := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h1mem
    rw [← hk]
    exact (fareySeq_strictMono N).monotone (Nat.le_sub_one_of_lt k.2)
  have hle : (Farey.fareySeq N).get ⟨(Farey.fareySeq N).length - 1,
      by rw [fareySeq_length_eq hN]; omega⟩ ≤ 1 := by
    have hmem : (Farey.fareySeq N).get ⟨(Farey.fareySeq N).length - 1,
        by rw [fareySeq_length_eq hN]; omega⟩ ∈ Farey.fareyFinset N := by
      rw [← Finset.mem_sort (r := (· ≤ ·))]; exact List.get_mem _ _
    simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hmem
    obtain ⟨d, ⟨hd1, _⟩, a, ⟨_, had⟩, hq⟩ := hmem
    rw [← hq, Rat.divInt_eq_div, div_le_one (by exact_mod_cast (by omega : 0 < d))]
    exact_mod_cast had
  exact le_antisymm hle hge

private lemma totientSum_le (N : ℕ) : totientSum N ≤ N * (N + 1) / 2 := by
  unfold totientSum
  have h1 : ∑ d ∈ Finset.Icc 1 N, Nat.totient d ≤ ∑ d ∈ Finset.Icc 1 N, d :=
    Finset.sum_le_sum fun d _ => Nat.totient_le d
  have h2 : ∑ d ∈ Finset.Icc 1 N, d = N * (N + 1) / 2 := by
    clear h1
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self k).two_dvd
      have h1 : (2 * t) / 2 = t := Nat.mul_div_cancel_left t (by norm_num)
      have h2 : (k + 1) * (k + 1 + 1) = 2 * (t + (k + 1)) := by nlinarith
      rw [ht, h1, h2, Nat.mul_div_cancel_left _ (by norm_num)]
  exact h1.trans_eq h2

private lemma totientSum_le_sq (N : ℕ) : (totientSum N : ℝ) ≤ (N : ℝ) ^ 2 := by
  have h1 : (totientSum N : ℝ) ≤ ((N * (N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast totientSum_le N
  have h2 : ((N * (N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    have := Nat.cast_div_le (m := N * (N + 1)) (n := 2) (α := ℝ)
    push_cast at this
    exact this
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [totientSum]
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith

private lemma sum_totientSum_div_eq (N : ℕ) :
    ∑ g ∈ Finset.Icc 1 N, totientSum (N / g) = N * (N + 1) / 2 := by
  have hcard : (∑ g ∈ Finset.Icc 1 N, (fareyPairs (N / g)).card) =
      (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p => p.1 ≤ p.2).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun x _ => (x.1 * x.2.1, x.1 * x.2.2)) ?_ ?_ ?_
    · rintro ⟨g, a, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, mem_fareyPairs] at h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      obtain ⟨⟨hg1, _⟩, ⟨hd1, hdNg, ha1, had, _⟩⟩ := h
      have hgd : g * d ≤ N := by
        calc g * d ≤ g * (N / g) := Nat.mul_le_mul_left g hdNg
          _ ≤ N := Nat.mul_div_le N g
      have hga : g * a ≤ g * d := Nat.mul_le_mul_left g had
      exact ⟨⟨⟨by nlinarith, hga.trans hgd⟩, ⟨by nlinarith, hgd⟩⟩, hga⟩
    · rintro ⟨g₁, a₁, d₁⟩ h₁ ⟨g₂, a₂, d₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Icc, mem_fareyPairs] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      have hg_eq : g₁ = g₂ := by
        have h1 : Nat.gcd (g₁ * a₁) (g₁ * d₁) = g₁ := by
          rw [Nat.gcd_mul_left, h₁.2.2.2.2.2.gcd_eq_one, mul_one]
        have h2 : Nat.gcd (g₂ * a₂) (g₂ * d₂) = g₂ := by
          rw [Nat.gcd_mul_left, h₂.2.2.2.2.2.gcd_eq_one, mul_one]
        rw [← h1, heq.1, heq.2, h2]
      subst hg_eq
      have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g₁) heq.1
      have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g₁) heq.2
      subst ha_eq; subst hd_eq; rfl
    · rintro ⟨a, d⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
      obtain ⟨⟨⟨ha1, _⟩, ⟨hd1, hdN⟩⟩, had⟩ := h
      set g := Nat.gcd a d
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d (by omega)
      have hgdvd_a : g ∣ a := Nat.gcd_dvd_left a d
      have hgdvd_d : g ∣ d := Nat.gcd_dvd_right a d
      have hgN : g ≤ N := (Nat.le_of_dvd (by omega) hgdvd_d).trans hdN
      refine ⟨⟨g, a / g, d / g⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, mem_fareyPairs]
        refine ⟨⟨hgpos, hgN⟩, ?_, ?_, ?_, ?_, Nat.coprime_div_gcd_div_gcd hgpos⟩
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgdvd_d) hgpos
        · exact Nat.div_le_div_right hdN
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgdvd_a) hgpos
        · exact Nat.div_le_div_right had
      · simp only [Prod.mk.injEq]
        exact ⟨Nat.mul_div_cancel' hgdvd_a, Nat.mul_div_cancel' hgdvd_d⟩
  simp_rw [card_fareyPairs] at hcard
  rw [hcard]
  have hsum : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p => p.1 ≤ p.2).card =
      ∑ d ∈ Finset.Icc 1 N, d := by
    have h1 : (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter fun p => p.1 ≤ p.2).card =
        ∑ d ∈ Finset.Icc 1 N, (Finset.Icc 1 d).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · rintro ⟨a, d⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
        simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨h.1.2, h.1.1.1, h.2⟩
      · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Prod.ext heq.2 heq.1
      · rintro ⟨d, a⟩ h
        simp only [Finset.mem_sigma, Finset.mem_Icc] at h
        exact ⟨(a, d), by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨h.2.1, h.2.2.trans h.1.2⟩, h.1⟩, h.2.2⟩, rfl⟩
    rw [h1]
    exact Finset.sum_congr rfl fun d _ => by simp
  rw [hsum]
  clear hcard hsum
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self k).two_dvd
    have h1 : (2 * t) / 2 = t := Nat.mul_div_cancel_left t (by norm_num)
    have h2 : (k + 1) * (k + 1 + 1) = 2 * (t + (k + 1)) := by nlinarith
    rw [ht, h1, h2, Nat.mul_div_cancel_left _ (by norm_num)]

private lemma totientSum_ge_sq {N : ℕ} (hN : 256 ≤ N) :
    (N : ℝ) ^ 2 / 16 ≤ (totientSum N : ℝ) := by
  have hsum := sum_totientSum_div_eq N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : (N : ℝ) * ((N : ℝ) + 1) / 2 = ∑ g ∈ Finset.Icc 1 N, (totientSum (N / g) : ℝ) := by
    have hev : 2 ∣ N * (N + 1) := (Nat.even_mul_succ_self N).two_dvd
    have hcast : ((N * (N + 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
      rw [Nat.cast_div hev (by norm_num)]; push_cast; ring
    rw [← hcast, ← hsum, Nat.cast_sum]
  have hsplit : ∑ g ∈ Finset.Icc 1 N, (totientSum (N / g) : ℝ) =
      (totientSum N : ℝ) + ∑ g ∈ Finset.Icc 2 N, (totientSum (N / g) : ℝ) := by
    have : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp), Nat.div_one]
  -- Bound `totientSum (N / g) ≤ (N / g)^2 / 2 + (N / g) / 2`
  have htail_term : ∀ g ∈ Finset.Icc 2 N,
      (totientSum (N / g) : ℝ) ≤ (N : ℝ) ^ 2 / (2 * (g : ℝ) ^ 2) + (N : ℝ) / (2 * (g : ℝ)) := by
    intro g hg
    rw [Finset.mem_Icc] at hg
    have hgpos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    have hle1 : (totientSum (N / g) : ℝ) ≤ ((N / g : ℕ) : ℝ) * (((N / g : ℕ) : ℝ) + 1) / 2 := by
      calc (totientSum (N / g) : ℝ)
          ≤ (((N / g) * (N / g + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast totientSum_le (N / g)
        _ ≤ ((N / g : ℕ) : ℝ) * (((N / g : ℕ) : ℝ) + 1) / 2 := by
            have := Nat.cast_div_le (m := (N / g) * (N / g + 1)) (n := 2) (α := ℝ)
            push_cast at this; exact this
    have hdiv : ((N / g : ℕ) : ℝ) ≤ (N : ℝ) / (g : ℝ) := Nat.cast_div_le
    calc (totientSum (N / g) : ℝ)
        ≤ ((N / g : ℕ) : ℝ) * (((N / g : ℕ) : ℝ) + 1) / 2 := hle1
      _ ≤ ((N : ℝ) / (g : ℝ)) * ((N : ℝ) / (g : ℝ) + 1) / 2 := by gcongr
      _ = (N : ℝ) ^ 2 / (2 * (g : ℝ) ^ 2) + (N : ℝ) / (2 * (g : ℝ)) := by ring
  -- Bound `∑_{g=2}^N 1/g^2 ≤ 3/4` via telescoping `1/g^2 ≤ 1/(g-1) - 1/g` for `g ≥ 3`
  have hinv_sq : ∑ g ∈ Finset.Icc 2 N, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 3 / 4 := by
    have hsplit2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit2, Finset.sum_insert (by simp)]
    have htele : ∑ g ∈ Finset.Icc 3 N, (1 : ℝ) / (g : ℝ) ^ 2 ≤
        ∑ g ∈ Finset.Icc 3 N, ((1 : ℝ) / ((g : ℝ) - 1) - 1 / (g : ℝ)) := by
      refine Finset.sum_le_sum fun g hg => ?_
      rw [Finset.mem_Icc] at hg
      have hg3 : (3 : ℝ) ≤ g := by exact_mod_cast hg.1
      have hg1 : (0 : ℝ) < (g : ℝ) - 1 := by linarith
      have hg0 : (0 : ℝ) < g := by linarith
      have hsub : (1 : ℝ) / ((g : ℝ) - 1) - 1 / (g : ℝ) = 1 / (((g : ℝ) - 1) * (g : ℝ)) := by
        field_simp [hg1.ne', hg0.ne']; ring
      rw [hsub]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    have htele_val : ∑ g ∈ Finset.Icc 3 N, ((1 : ℝ) / ((g : ℝ) - 1) - 1 / (g : ℝ)) =
        1 / 2 - 1 / (N : ℝ) := by
      have hshift : ∀ k : ℕ, 2 ≤ k →
          ∑ g ∈ Finset.Icc 3 k, ((1 : ℝ) / ((g : ℝ) - 1) - 1 / (g : ℝ)) = 1 / 2 - 1 / (k : ℝ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          have hemp : Finset.Icc 3 2 = ∅ := by decide
          rw [hemp, Finset.sum_empty]; norm_num
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          push_cast; ring
      exact hshift N (by omega)
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have h22 : (1 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
    linarith [h22, htele, htele_val]
  -- Bound `∑_{g=2}^N 1/g ≤ 2 * √N` via telescoping `1/g ≤ 2 * (√g - √(g - 1))`
  have hinv_sqrt : ∑ g ∈ Finset.Icc 2 N, (1 : ℝ) / (g : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have htele : ∑ g ∈ Finset.Icc 2 N, (1 : ℝ) / (g : ℝ) ≤
        ∑ g ∈ Finset.Icc 2 N, (2 * (Real.sqrt (g : ℝ) - Real.sqrt ((g : ℝ) - 1))) := by
      refine Finset.sum_le_sum fun g hg => ?_
      rw [Finset.mem_Icc] at hg
      have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg.1
      have hg0 : (0 : ℝ) < g := by linarith
      have hgm1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by linarith
      have hprod : (Real.sqrt (g : ℝ) - Real.sqrt ((g : ℝ) - 1)) *
          (Real.sqrt (g : ℝ) + Real.sqrt ((g : ℝ) - 1)) = 1 := by
        nlinarith [Real.sq_sqrt hg0.le, Real.sq_sqrt hgm1]
      have hsum_le : Real.sqrt (g : ℝ) + Real.sqrt ((g : ℝ) - 1) ≤ 2 * (g : ℝ) := by
        have h1 : Real.sqrt (g : ℝ) ≤ g := by
          nlinarith [Real.sq_sqrt hg0.le, Real.sqrt_nonneg (g : ℝ)]
        have h2 : Real.sqrt ((g : ℝ) - 1) ≤ Real.sqrt (g : ℝ) := Real.sqrt_le_sqrt (by linarith)
        linarith
      have hsum_pos : 0 < Real.sqrt (g : ℝ) + Real.sqrt ((g : ℝ) - 1) := by
        have : 0 < Real.sqrt (g : ℝ) := Real.sqrt_pos.mpr hg0
        linarith [Real.sqrt_nonneg ((g : ℝ) - 1)]
      rw [div_le_iff₀ hg0]
      nlinarith [hprod, hsum_le, hsum_pos]
    have htele_val : ∑ g ∈ Finset.Icc 2 N, (2 * (Real.sqrt (g : ℝ) - Real.sqrt ((g : ℝ) - 1))) =
        2 * (Real.sqrt (N : ℝ) - 1) := by
      have hshift : ∀ k : ℕ, 1 ≤ k →
          ∑ g ∈ Finset.Icc 2 k, (2 * (Real.sqrt (g : ℝ) - Real.sqrt ((g : ℝ) - 1))) =
            2 * (Real.sqrt (k : ℝ) - 1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          have hemp : Finset.Icc 2 1 = ∅ := by decide
          rw [hemp, Finset.sum_empty]; simp
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          push_cast; ring
      exact hshift N (by omega)
    linarith [htele, htele_val]
  have htail_sum : ∑ g ∈ Finset.Icc 2 N, (totientSum (N / g) : ℝ) ≤
      (N : ℝ) ^ 2 / 2 * (3 / 4) + (N : ℝ) / 2 * (2 * Real.sqrt (N : ℝ)) := by
    calc ∑ g ∈ Finset.Icc 2 N, (totientSum (N / g) : ℝ)
        ≤ ∑ g ∈ Finset.Icc 2 N, ((N : ℝ) ^ 2 / (2 * (g : ℝ) ^ 2) + (N : ℝ) / (2 * (g : ℝ))) :=
          Finset.sum_le_sum htail_term
      _ = (N : ℝ) ^ 2 / 2 * (∑ g ∈ Finset.Icc 2 N, (1 : ℝ) / (g : ℝ) ^ 2) +
            (N : ℝ) / 2 * (∑ g ∈ Finset.Icc 2 N, (1 : ℝ) / (g : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun g _ => by ring
      _ ≤ (N : ℝ) ^ 2 / 2 * (3 / 4) + (N : ℝ) / 2 * (2 * Real.sqrt (N : ℝ)) := by
          gcongr
  have hsqrtN : 16 * Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h256 : (256 : ℝ) ≤ N := by exact_mod_cast hN
    have h16 : (16 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [show (16 : ℝ) = Real.sqrt 256 by
        rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h256
    nlinarith [Real.sq_sqrt hNpos.le]
  have hNsqrt : (N : ℝ) * Real.sqrt (N : ℝ) ≤ (N : ℝ) ^ 2 / 16 := by nlinarith
  linarith [h1, hsplit, htail_sum, hNsqrt]

/-! ## Section B: Landau's reverse implication (`∑ δ² → M(N)`) -/

/-- Ramanujan sum for `h = 1`: `∑_{1 ≤ a ≤ d, gcd(a, d) = 1} exp(2πi a / d) = μ(d)`. -/
private lemma ramanujan_sum_one (d : ℕ) (hd : 1 ≤ d) :
    ∑ a ∈ (Finset.Icc 1 d).filter (fun a => Nat.Coprime a d),
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (d : ℂ)) =
    (ArithmeticFunction.moebius d : ℂ) := by
  -- Use Möbius inversion: `∑_{k | d} c_k = ∑_{a=1}^d exp(2πi a / d) = if d = 1 then 1 else 0`.
  have hgeom : ∀ m : ℕ, 1 ≤ m →
      ∑ a ∈ Finset.Icc 1 m, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) =
      if m = 1 then 1 else 0 := by
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1; simp [Complex.exp_two_pi_mul_I]
    · rw [ite_eq_right hm1]
      set ζ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
      have hζ_pow : ∀ a : ℕ, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) = ζ ^ a := by
        intro a
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      simp_rw [hζ_pow]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        field_simp [hm0] at hk
        have hk1_int : (1 : ℤ) = (m : ℤ) * k := by exact_mod_cast hk
        have hdvd : (m : ℤ) ∣ 1 := ⟨k, by linarith⟩
        have : m ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos hdvd
        omega
      have hζ_m : ζ ^ m = 1 := by
        rw [← Complex.exp_nat_mul]
        have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        rw [show (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I by
          field_simp [hm0]]
        exact Complex.exp_two_pi_mul_I
      have hshift : ∑ a ∈ Finset.Icc 1 m, ζ ^ a = ζ * ∑ a ∈ Finset.range m, ζ ^ a := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
        · intro a ha; simp only [Finset.mem_Icc] at ha; simp only [Finset.mem_range]; omega
        · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Icc] at ha₁ ha₂; omega
        · intro b hb; simp only [Finset.mem_range] at hb
          exact ⟨b + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro a ha; simp only [Finset.mem_Icc] at ha
          rw [← pow_succ', Nat.sub_add_cancel ha.1]
      rw [hshift, geom_sum_eq hζ_ne1, hζ_m, sub_self, zero_div, mul_zero]
  -- Define `c : ℕ → ℂ` as the Ramanujan sum and show `∑_{k | m} c k = if m = 1 then 1 else 0`
  let c : ArithmeticFunction ℂ :=
    ⟨fun m => if m = 0 then 0 else
      ∑ a ∈ (Finset.Icc 1 m).filter (fun a => Nat.Coprime a m),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)), by simp⟩
  have hconv : c * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0; simp [c]
    · rw [ArithmeticFunction.mul_apply]
      have h1 : (1 : ArithmeticFunction ℂ) m = if m = 1 then 1 else 0 := by
        simp [ArithmeticFunction.one_apply]
      rw [h1, ← hgeom m (by omega)]
      -- Partition `Icc 1 m` by `g = gcd(a, m)`, setting `k = m / g`
      have hpart : ∑ a ∈ Finset.Icc 1 m,
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ)) =
          ∑ k ∈ m.divisors, ∑ a ∈ (Finset.Icc 1 k).filter (fun a => Nat.Coprime a k),
            Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (k : ℂ)) := by
        rw [Finset.sum_sigma' (s := m.divisors)
          (t := fun k => (Finset.Icc 1 k).filter (fun a => Nat.Coprime a k))]
        refine Finset.sum_bij (fun a _ => ⟨m / Nat.gcd a m, a / Nat.gcd a m⟩) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_Icc] at ha
          simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          have hgpos : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_left m (by omega)
          have hga : Nat.gcd a m ∣ a := Nat.gcd_dvd_left a m
          have hgm : Nat.gcd a m ∣ m := Nat.gcd_dvd_right a m
          refine ⟨⟨Nat.div_dvd_of_dvd hgm, hm0⟩,
            ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hga) hgpos, Nat.div_le_div_right ha.2⟩,
            Nat.coprime_div_gcd_div_gcd hgpos⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_Icc] at ha₁ ha₂
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          have hg1 : Nat.gcd a₁ m ∣ m := Nat.gcd_dvd_right a₁ m
          have hg2 : Nat.gcd a₂ m ∣ m := Nat.gcd_dvd_right a₂ m
          have hg_eq : Nat.gcd a₁ m = Nat.gcd a₂ m := by
            have h1 := Nat.mul_div_cancel' hg1
            have h2 := Nat.mul_div_cancel' hg2
            rw [heq.1] at h1
            have hkpos : 0 < m / Nat.gcd a₂ m :=
              Nat.div_pos (Nat.le_of_dvd (by omega) hg2) (Nat.gcd_pos_of_pos_left m (by omega))
            exact Nat.eq_of_mul_eq_mul_right hkpos (h1.trans h2.symm)
          have ha1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ m)
          have ha2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ m)
          rw [← ha1, ← ha2, heq.2, hg_eq]
        · rintro ⟨k, b⟩ h
          simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc] at h
          obtain ⟨⟨hkdvd, _⟩, ⟨hb1, hbk⟩, hcop⟩ := h
          have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd (by omega)
          set g := m / k
          have hgpos : 0 < g := Nat.div_pos (Nat.le_of_dvd (by omega) hkdvd) hkpos
          have hgk : g * k = m := Nat.div_mul_cancel hkdvd
          refine ⟨g * b, ?_, ?_⟩
          · simp only [Finset.mem_Icc]
            exact ⟨by nlinarith, by nlinarith⟩
          · have hgcd : Nat.gcd (g * b) m = g := by
              rw [← hgk, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
            simp only [Sigma.mk.inj_iff, heq_eq_eq, hgcd]
            exact ⟨by rw [← hgk, Nat.mul_div_cancel_left k hgpos],
              Nat.mul_div_cancel_left b hgpos⟩
        · intro a ha
          simp only [Finset.mem_Icc] at ha
          have hgpos : 0 < Nat.gcd a m := Nat.gcd_pos_of_pos_left m (by omega)
          have hga : (Nat.gcd a m : ℂ) * ((a / Nat.gcd a m : ℕ) : ℂ) = (a : ℂ) := by
            exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left a m)
          have hgm : (Nat.gcd a m : ℂ) * ((m / Nat.gcd a m : ℕ) : ℂ) = (m : ℂ) := by
            exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right a m)
          have hg0 : (Nat.gcd a m : ℂ) ≠ 0 := by exact_mod_cast hgpos.ne'
          have hk0 : ((m / Nat.gcd a m : ℕ) : ℂ) ≠ 0 := by
            exact_mod_cast (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a m))
              hgpos).ne'
          congr 1
          rw [← hga, ← hgm]
          field_simp [hg0, hk0]
      rw [hpart, Nat.sum_divisorsAntidiagonal (f := fun k l => c k * (ArithmeticFunction.zeta :
        ArithmeticFunction ℂ) l)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) (by omega)).ne'
      have hmk0 : m / k ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hk))
          (Nat.pos_of_ne_zero hk0)).ne'
      simp [c, hk0, hmk0, ArithmeticFunction.zeta_apply]
  have hceq : c = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
    have h1 : c * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℂ) =
        1 * (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by rw [hconv]
    rw [mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one, one_mul] at h1
    exact h1
  have := congr_arg (fun f : ArithmeticFunction ℂ => f d) hceq
  simpa [c, (show d ≠ 0 by omega)] using this

private lemma mertens_eq_sum_exp_farey {N : ℕ} (hN : 1 ≤ N) :
    (mertens N : ℂ) =
      ∑ k : Fin (Farey.fareySeq N).length,
        if k.1 = 0 then 0 else
          Complex.exp (2 * Real.pi * Complex.I * (((Farey.fareySeq N).get k : ℚ) : ℂ)) := by
  -- First sum over `fareyPairs N` equals `mertens N`
  have hpairs : (mertens N : ℂ) =
      ∑ p ∈ fareyPairs N, Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) / (p.2 : ℂ)) := by
    unfold mertens
    rw [Complex.ofReal_sum]
    have hpart : ∑ p ∈ fareyPairs N,
        Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) / (p.2 : ℂ)) =
        ∑ d ∈ Finset.Icc 1 N, ∑ a ∈ (Finset.Icc 1 d).filter (fun a => Nat.Coprime a d),
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (d : ℂ)) := by
      rw [Finset.sum_sigma' (s := Finset.Icc 1 N)
        (t := fun d => (Finset.Icc 1 d).filter (fun a => Nat.Coprime a d))]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨a, d⟩ h
        rw [mem_fareyPairs] at h
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩
      · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Prod.ext heq.2 heq.1
      · rintro ⟨d, a⟩ h
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at h
        exact ⟨(a, d), mem_fareyPairs.mpr ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩, rfl⟩
      · intro _ _; rfl
    rw [hpart]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    exact (ramanujan_sum_one d hd.1).symm
  rw [hpairs]
  -- Biject `fareyPairs N` with `(fareyFinset N).erase 0`
  have himg : ∑ p ∈ fareyPairs N,
      Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) / (p.2 : ℂ)) =
      ∑ q ∈ (Farey.fareyFinset N).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) := by
    rw [fareyFinset_erase_zero_eq_image, Finset.sum_image (fareyPairs_injOn N)]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring_nf
  rw [himg]
  -- Now relate `∑ q ∈ (fareyFinset N).erase 0` to `∑ k : Fin (fareySeq N).length` with `k.1 ≠ 0`
  have hsum_all : ∑ q ∈ Farey.fareyFinset N,
      (if q = 0 then (0 : ℂ) else Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) =
      ∑ q ∈ (Farey.fareyFinset N).erase 0, Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) := by
    rw [← Finset.add_sum_erase _ _ (zero_mem_fareyFinset hN)]
    simp only [ite_true, zero_add]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hq)]
  rw [← hsum_all]
  symm
  refine Finset.sum_bij (fun k _ => (Farey.fareySeq N).get k) ?_ ?_ ?_ ?_
  · intro k _
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    exact List.get_mem _ _
  · intro k₁ _ k₂ _ heq
    exact (fareySeq_strictMono N).injective heq
  · intro q hq
    have hq_mem : q ∈ Farey.fareySeq N := by
      rw [Farey.fareySeq, Finset.mem_sort]; exact hq
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hq_mem
    exact ⟨k, Finset.mem_univ k, hk⟩
  · intro k _
    by_cases hk0 : k.1 = 0
    · have hget : (Farey.fareySeq N).get k = 0 := by
        have hk : k = ⟨0, by rw [fareySeq_length_eq hN]; omega⟩ := Fin.ext hk0
        rw [hk]; exact fareySeq_get_zero hN
      rw [ite_eq_left hk0, ite_eq_left hget]
    · have hget_ne : (Farey.fareySeq N).get k ≠ 0 := by
        have h0 : (Farey.fareySeq N).get ⟨0, by rw [fareySeq_length_eq hN]; omega⟩ = 0 :=
          fareySeq_get_zero hN
        intro h
        have hlt := fareySeq_strictMono N
          (show (⟨0, by rw [fareySeq_length_eq hN]; omega⟩ : Fin _) < k from
            Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hk0))
        rw [h0, h] at hlt
        exact lt_irrefl 0 hlt
      rw [ite_eq_right hk0, ite_eq_right hget_ne]

/-- **Landau's reverse direction (1924)**: If the mean-square Farey discrepancy is `O(N^{-1 + ε})`
for every `ε > 0`, then `M(N) = O(N^{1/2 + ε})` for every `ε > 0`. -/
private lemma mertens_isBigO_of_farey_discrepancy
    (hF : ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
        ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
          ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
        =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-1 + ε))) :
    ∀ ε : ℝ, 0 < ε → mertens =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)) := by
  intro ε hε
  obtain ⟨C, hC⟩ := (hF (2 * ε) (by positivity)).bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * Real.pi * Real.sqrt (2 * max C 0),
    Filter.eventually_atTop.mpr ⟨max N₀ 2, fun N hN => ?_⟩⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hN1 : 1 ≤ N := by omega
  have hN0 : N₀ ≤ N := le_of_max_le_left hN
  set L := (Farey.fareySeq N).length
  set m := L - 1
  have hm_eq : m = totientSum N := by simp [m, L, fareySeq_length_eq hN1]
  have hm2 : 2 ≤ m := by
    rw [hm_eq, totientSum]
    have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 N := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
      rcases hx with rfl | rfl <;> omega
    calc 2 = Nat.totient 1 + Nat.totient 2 := by decide
      _ = ∑ d ∈ ({1, 2} : Finset ℕ), Nat.totient d := by simp
      _ ≤ ∑ d ∈ Finset.Icc 1 N, Nat.totient d := Finset.sum_le_sum_of_subset hsub
  -- Vanishing geometric sum `∑_{k=1}^m exp(2πi k / m) = 0`
  have hgeom0 : ∑ k : Fin L,
      (if k.1 = 0 then (0 : ℂ) else
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (m : ℂ))) = 0 := by
    set ζ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm0] at hk
      have hk1_int : (1 : ℤ) = (m : ℤ) * k := by exact_mod_cast hk
      have hdvd : (m : ℤ) ∣ 1 := ⟨k, by linarith⟩
      have : m ≤ 1 := by exact_mod_cast Int.le_of_dvd one_pos hdvd
      omega
    have hζ_m : ζ ^ m = 1 := by
      rw [← Complex.exp_nat_mul]
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      rw [show (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) = 2 * Real.pi * Complex.I by
        field_simp [hm0]]
      exact Complex.exp_two_pi_mul_I
    have hsum_eq : ∑ k : Fin L,
        (if k.1 = 0 then (0 : ℂ) else
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (m : ℂ))) =
        ζ * ∑ j ∈ Finset.range m, ζ ^ j := by
      rw [Finset.mul_sum]
      have hL : L = m + 1 := by omega
      rw [Fin.sum_univ_eq_sum_range (fun k => if k = 0 then (0 : ℂ) else
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))), hL,
        Finset.sum_range_succ']
      simp only [ite_true, add_zero, Nat.succ_ne_zero, ite_false]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_succ', ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsum_eq, geom_sum_eq hζ_ne1, hζ_m, sub_self, zero_div, mul_zero]
  -- Bound `|M(N)| ≤ 2π ∑_k |δ_{N,k}|`
  have hM_le : |mertens N| ≤ 2 * Real.pi * ∑ k : Fin L,
      |((((Farey.fareySeq N).get k : ℚ) : ℝ) - ((k : ℕ) : ℝ) / (m : ℝ))| := by
    have hnorm : |mertens N| = ‖(mertens N : ℂ)‖ := (Complex.norm_real _).symm
    have hdiff : (mertens N : ℂ) = ∑ k : Fin L,
        ((if k.1 = 0 then (0 : ℂ) else
            Complex.exp (2 * Real.pi * Complex.I * (((Farey.fareySeq N).get k : ℚ) : ℂ))) -
          (if k.1 = 0 then (0 : ℂ) else
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (m : ℂ)))) := by
      rw [Finset.sum_sub_distrib, hgeom0, sub_zero]
      exact mertens_eq_sum_exp_farey hN1
    rw [hnorm, hdiff]
    calc ‖∑ k : Fin L, ((if k.1 = 0 then (0 : ℂ) else
            Complex.exp (2 * Real.pi * Complex.I * (((Farey.fareySeq N).get k : ℚ) : ℂ))) -
          (if k.1 = 0 then (0 : ℂ) else
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (m : ℂ))))‖
        ≤ ∑ k : Fin L, ‖(if k.1 = 0 then (0 : ℂ) else
            Complex.exp (2 * Real.pi * Complex.I * (((Farey.fareySeq N).get k : ℚ) : ℂ))) -
          (if k.1 = 0 then (0 : ℂ) else
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (m : ℂ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin L, (2 * Real.pi *
            |((((Farey.fareySeq N).get k : ℚ) : ℝ) - ((k : ℕ) : ℝ) / (m : ℝ))|) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk0 : k.1 = 0
          · simp only [hk0, ite_true, sub_self, norm_zero]
            positivity
          · simp only [hk0, ite_false]
            set x : ℝ := (((Farey.fareySeq N).get k : ℚ) : ℝ)
            set y : ℝ := ((k : ℕ) : ℝ) / (m : ℝ)
            have hx : 2 * Real.pi * Complex.I * (((Farey.fareySeq N).get k : ℚ) : ℂ) =
                ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
              push_cast [x]; ring
            have hy : 2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (m : ℂ) =
                ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I := by
              push_cast [y]; ring
            rw [hx, hy]
            have hlip : ∀ a b : ℝ,
                ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤
                  |a - b| := fun a b => by
              have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
                  Complex.exp ((b : ℂ) * Complex.I) *
                    (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
                rw [mul_sub, mul_one, ← Complex.exp_add]
                congr 1; push_cast; ring
              rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
              set θ := a - b
              have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ θ ^ 2 := by
                rw [Complex.sq_norm, Complex.normSq_apply]
                simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
                  Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
                have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
                  have := Real.cos_two_mul' (θ / 2)
                  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
                  rw [show 2 * (θ / 2) = θ by ring] at this
                  linarith
                have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
                  have := Real.sin_two_mul (θ / 2)
                  rw [show 2 * (θ / 2) = θ by ring] at this
                  exact this
                have hsc := Real.sin_sq_add_cos_sq (θ / 2)
                have hval : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
                    4 * Real.sin (θ / 2) ^ 2 := by
                  rw [hcos, hsin]
                  nlinarith [hsc]
                rw [hval]
                have hle : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
                have hsq_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
                  rw [← sq_abs, ← sq_abs (θ / 2)]
                  exact pow_le_pow_left₀ (abs_nonneg _) hle 2
                linarith
              exact le_of_sq_le_sq (by simpa [sq_abs] using hsq) (abs_nonneg θ)
            calc ‖Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) -
                  Complex.exp ((2 * Real.pi * y : ℝ) * Complex.I)‖
                ≤ |2 * Real.pi * x - 2 * Real.pi * y| := hlip _ _
              _ = 2 * Real.pi * |x - y| := by
                  rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
      _ = 2 * Real.pi * ∑ k : Fin L,
            |((((Farey.fareySeq N).get k : ℚ) : ℝ) - ((k : ℕ) : ℝ) / (m : ℝ))| :=
          (Finset.mul_sum _ _ _).symm
  -- Apply Cauchy–Schwarz: `(∑_k |δ_k|)^2 ≤ L * ∑_k δ_k^2`
  set S := ∑ k : Fin L,
      ((((Farey.fareySeq N).get k : ℚ) : ℝ) - ((k : ℕ) : ℝ) / (m : ℝ)) ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS : (∑ k : Fin L,
      |((((Farey.fareySeq N).get k : ℚ) : ℝ) - ((k : ℕ) : ℝ) / (m : ℝ))|) ≤
      Real.sqrt ((L : ℝ) * S) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun _ => (1 : ℝ))
      (fun k => |((((Farey.fareySeq N).get k : ℚ) : ℝ) - ((k : ℕ) : ℝ) / (m : ℝ))|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at hsq
    exact Real.le_sqrt_of_sq_le hsq
  have hS_bound : S ≤ max C 0 * (N : ℝ) ^ (-1 + 2 * ε) := by
    have h := hN₀ N hN0
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [Real.norm_of_nonneg hS_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hNpos.le _))
  have hL_bound : (L : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
    have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have : (L : ℝ) = (totientSum N : ℝ) + 1 := by exact_mod_cast fareySeq_length_eq hN1
    nlinarith [totientSum_le_sq N]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)]
  calc |mertens N|
      ≤ 2 * Real.pi * Real.sqrt ((L : ℝ) * S) := hM_le.trans (by gcongr)
    _ ≤ 2 * Real.pi * Real.sqrt (2 * (N : ℝ) ^ 2 * (max C 0 * (N : ℝ) ^ (-1 + 2 * ε))) := by
        gcongr
    _ = 2 * Real.pi * Real.sqrt (2 * max C 0 * ((N : ℝ) ^ (1 / 2 + ε)) ^ 2) := by
        congr 2
        have hr1 : (N : ℝ) ^ 2 * (N : ℝ) ^ (-1 + 2 * ε) = ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos,
            ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 + ε)) 2, ← Real.rpow_mul hNpos.le]
          congr 1; push_cast; ring
        calc 2 * (N : ℝ) ^ 2 * (max C 0 * (N : ℝ) ^ (-1 + 2 * ε))
            = 2 * max C 0 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (-1 + 2 * ε)) := by ring
          _ = 2 * max C 0 * ((N : ℝ) ^ (1 / 2 + ε)) ^ 2 := by rw [hr1]
    _ = 2 * Real.pi * Real.sqrt (2 * max C 0) * (N : ℝ) ^ (1 / 2 + ε) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.rpow_nonneg hNpos.le _)]
        ring

/-! ## Section C: Franel's forward implication (`M(N) → ∑ δ²`) -/

private lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hfs : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t => ∑ i ∈ insert x s, f i t) = fun t => f x t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert hx
    rw [hfun]
    exact hfx.add hfs

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hfx : IntervalIntegrable (f x) volume a b := hf x (Finset.mem_insert_self x s)
    have hfs : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b :=
      intervalIntegrable_sum s f a b fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add hfx hfs,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma sum_divisors_moebius_real (n : ℕ) :
    ∑ g ∈ n.divisors, (ArithmeticFunction.moebius g : ℝ) = if n = 1 then 1 else 0 := by
  have hZ : ∑ g ∈ n.divisors, (ArithmeticFunction.moebius g : ℤ) = if n = 1 then 1 else 0 := by
    have h := congr_arg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)] at h
      have h1 : (1 : ArithmeticFunction ℤ) n = if n = 1 then 1 else 0 := by
        simp [ArithmeticFunction.one_apply]
      rw [h1] at h
      rw [← h]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hng0 : n / g ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hg))
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) (Nat.pos_of_ne_zero hn0))).ne'
      simp [ArithmeticFunction.zeta_apply, hng0]
  exact_mod_cast hZ

/-- Exact cube-telescoping inequality relating the mean-square discrepancy of any strictly
increasing sequence `0 = x_0 < x_1 < ... < x_m = 1` to the `L²` norm of its counting function. -/
private lemma discrepancy_sq_le_integral {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → ℝ)
    (h0 : x ⟨0, by omega⟩ = 0) (hm1 : x ⟨m, by omega⟩ = 1) (hmono : StrictMono x) :
    let Nf : ℝ → ℝ := fun t =>
      (((Finset.univ : Finset (Fin (m + 1))).filter (fun k => 1 ≤ k.1 ∧ x k ≤ t)).card : ℝ)
    (1 / (2 * (m : ℝ))) * ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, (Nf t / (m : ℝ) - t) ^ 2) + 1 / (2 * (m : ℝ) ^ 2) := by
  intro Nf
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- On `(x k, x (k+1))`, `Nf t = k`
  have hNf_Ioo : ∀ (k : ℕ) (hk : k < m) (t : ℝ),
      t ∈ Set.Ioo (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩) → Nf t = (k : ℝ) := by
    intro k hk t ht
    dsimp only [Nf]
    have hfilt : (Finset.univ : Finset (Fin (m + 1))).filter (fun j => 1 ≤ j.1 ∧ x j ≤ t) =
        (Finset.univ : Finset (Fin (m + 1))).filter (fun j => 1 ≤ j.1 ∧ j.1 ≤ k) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj1, hxj⟩
        refine ⟨hj1, ?_⟩
        by_contra hgt
        push Not at hgt
        have hle : x ⟨k + 1, by omega⟩ ≤ x j := hmono.monotone (Fin.mk_le_mk.mpr hgt)
        linarith [ht.2]
      · rintro ⟨hj1, hjk⟩
        refine ⟨hj1, ?_⟩
        have hle : x j ≤ x ⟨k, by omega⟩ := hmono.monotone (Fin.mk_le_mk.mpr hjk)
        linarith [ht.1]
    rw [hfilt]
    have hcard : ((Finset.univ : Finset (Fin (m + 1))).filter
        (fun j => 1 ≤ j.1 ∧ j.1 ≤ k)).card = (Finset.range k).card := by
      refine Finset.card_bij (fun (j : Fin (m + 1)) _ => j.1 - 1) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro b hb
        simp only [Finset.mem_range] at hb
        exact ⟨⟨b + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
          by simp⟩
    rw [Finset.card_range] at hcard
    exact_mod_cast hcard
  -- Integrability and exact integral on each subinterval `[x k, x (k + 1)]`
  let piece : ℕ → ℝ := fun k =>
    if hk : k < m then
      ((x ⟨k + 1, by omega⟩ - (k : ℝ) / (m : ℝ)) ^ 3 -
        (x ⟨k, by omega⟩ - (k : ℝ) / (m : ℝ)) ^ 3) / 3
    else 0
  have hint_piece : ∀ (k : ℕ) (hk : k < m),
      IntervalIntegrable (fun t => (Nf t / (m : ℝ) - t) ^ 2) volume
        (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩) ∧
      (∫ t in (x ⟨k, by omega⟩)..(x ⟨k + 1, by omega⟩), (Nf t / (m : ℝ) - t) ^ 2) = piece k := by
    intro k hk
    set a := x ⟨k, by omega⟩
    set b := x ⟨k + 1, by omega⟩
    have hab : a ≤ b :=
      (hmono (show (⟨k, by omega⟩ : Fin (m + 1)) < ⟨k + 1, by omega⟩ from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
        (Nf t / (m : ℝ) - t) ^ 2 = ((k : ℝ) / (m : ℝ) - t) ^ 2 := by
      rw [Set.uIoc_of_le hab]
      have hnb : ∀ᵐ t ∂volume, t ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [hnb] with t htb ht
      rw [hNf_Ioo k hk t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩]
    have hcont : IntervalIntegrable (fun t => ((k : ℝ) / (m : ℝ) - t) ^ 2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) a b
    have hint : IntervalIntegrable (fun t => (Nf t / (m : ℝ) - t) ^ 2) volume a b :=
      hcont.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hae] with t ht hmem; exact (ht hmem).symm))
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae]
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => (s - (k : ℝ) / (m : ℝ)) ^ 3 / 3)
          (((k : ℝ) / (m : ℝ) - t) ^ 2) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s - (k : ℝ) / (m : ℝ)) ^ 3 / 3)
          ((3 * (t - (k : ℝ) / (m : ℝ)) ^ 2 * 1) / 3) t :=
        ((hasDerivAt_id t).sub_const _).pow 3 |>.div_const 3
      convert h1 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    simp only [piece, hk, dite_true]
    ring
  -- Sum over `k ∈ Finset.range m`
  have hsum_int : (∫ t in (0 : ℝ)..1, (Nf t / (m : ℝ) - t) ^ 2) =
      ∑ k ∈ Finset.range m, piece k := by
    have hgen : ∀ r : ℕ, (hr : r ≤ m) →
        (∫ t in (x ⟨0, by omega⟩)..(x ⟨r, by omega⟩), (Nf t / (m : ℝ) - t) ^ 2) =
        ∑ k ∈ Finset.range r, piece k := by
      intro r hr
      induction r with
      | zero => simp
      | succ k ih =>
        have hpiece := hint_piece k (by omega)
        have hleft_int : IntervalIntegrable (fun t => (Nf t / (m : ℝ) - t) ^ 2) volume
            (x ⟨0, by omega⟩) (x ⟨k, by omega⟩) := by
          clear ih hpiece
          induction k with
          | zero => exact IntervalIntegrable.refl
          | succ j ihj =>
            exact (ihj (by omega)).trans (hint_piece j (by omega)).1
        rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hpiece.1,
          ih (by omega), hpiece.2, Finset.sum_range_succ]
    have htot := hgen m le_rfl
    rwa [h0, hm1] at htot
  -- Expand the telescoping cube sum in terms of `δ k = x k - k / m`
  set δ : ℕ → ℝ := fun k => if hk : k ≤ m then x ⟨k, by omega⟩ - (k : ℝ) / (m : ℝ) else 0
  have hδ0 : δ 0 = 0 := by
    simp only [δ, Nat.zero_le, ↓reduceDIte, Nat.cast_zero, zero_div, sub_zero]
    exact h0
  have hδm : δ m = 0 := by
    simp only [δ, le_rfl, ↓reduceDIte, div_self hmpos.ne']
    rw [hm1, sub_self]
  have hcube : ∑ k ∈ Finset.range m, piece k =
      (1 / (m : ℝ)) * (∑ k ∈ Finset.range m, (δ (k + 1)) ^ 2) +
        (1 / (m : ℝ) ^ 2) * (∑ k ∈ Finset.range m, δ (k + 1)) + 1 / (3 * (m : ℝ) ^ 2) := by
    have hterm : ∀ k ∈ Finset.range m,
        piece k =
        ((δ (k + 1)) ^ 3 - (δ k) ^ 3) / 3 + (1 / (m : ℝ)) * (δ (k + 1)) ^ 2 +
          (1 / (m : ℝ) ^ 2) * δ (k + 1) + 1 / (3 * (m : ℝ) ^ 3) := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [piece, hk, dite_true]
      have hdk : δ k = x ⟨k, by omega⟩ - (k : ℝ) / (m : ℝ) := by simp [δ, (by omega : k ≤ m)]
      have hdk1 : δ (k + 1) = x ⟨k + 1, by omega⟩ - ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by
        simp [δ, (by omega : k + 1 ≤ m)]
      have hrel : x ⟨k + 1, by omega⟩ - (k : ℝ) / (m : ℝ) = δ (k + 1) + 1 / (m : ℝ) := by
        rw [hdk1]; push_cast; ring
      rw [hrel, ← hdk]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have htele : ∑ k ∈ Finset.range m, ((δ (k + 1)) ^ 3 - (δ k) ^ 3) / 3 = 0 := by
      have : ∑ k ∈ Finset.range m, ((δ (k + 1)) ^ 3 - (δ k) ^ 3) / 3 =
          ((δ m) ^ 3 - (δ 0) ^ 3) / 3 := by
        rw [← Finset.sum_div, Finset.sum_range_sub (fun k => (δ k) ^ 3) m]
      rw [this, hδm, hδ0]; ring
    have hconst : ∑ _k ∈ Finset.range m, (1 : ℝ) / (3 * (m : ℝ) ^ 3) = 1 / (3 * (m : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hmpos.ne']
    rw [htele, zero_add, hconst]
  -- Relate `∑ k : Fin (m + 1), (x k - k/m)^2` to `∑ k ∈ range m, (δ (k + 1))^2`
  have hsum_fin : ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2 =
      ∑ k ∈ Finset.range m, (δ (k + 1)) ^ 2 := by
    have h1 : ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2 =
        ∑ k : Fin (m + 1), (δ k.1) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [δ, Nat.le_of_lt_succ k.2]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k => (δ k) ^ 2), Finset.sum_range_succ']
    simp [hδ0]
  -- AM-GM: `- (1 / m^2) * δ (k + 1) ≤ (1 / (2 m)) * (δ (k + 1))^2 + 1 / (2 m^3)`
  have hamgm : -(1 / (m : ℝ) ^ 2) * (∑ k ∈ Finset.range m, δ (k + 1)) ≤
      (1 / (2 * (m : ℝ))) * (∑ k ∈ Finset.range m, (δ (k + 1)) ^ 2) + 1 / (2 * (m : ℝ) ^ 2) := by
    have hterm : ∀ k ∈ Finset.range m,
        -(1 / (m : ℝ) ^ 2) * δ (k + 1) ≤
          (1 / (2 * (m : ℝ))) * (δ (k + 1)) ^ 2 + 1 / (2 * (m : ℝ) ^ 3) := fun k _ => by
      have hsq : 0 ≤ (δ (k + 1) / Real.sqrt (2 * (m : ℝ)) +
          1 / (Real.sqrt (2 * (m : ℝ)) * (m : ℝ))) ^ 2 := sq_nonneg _
      have h2m : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have hss : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt h2m.le
      have hexp : (δ (k + 1) / Real.sqrt (2 * (m : ℝ)) +
          1 / (Real.sqrt (2 * (m : ℝ)) * (m : ℝ))) ^ 2 =
          (1 / (2 * (m : ℝ))) * (δ (k + 1)) ^ 2 + (1 / (m : ℝ) ^ 2) * δ (k + 1) +
            1 / (2 * (m : ℝ) ^ 3) := by
        have hs0 : Real.sqrt (2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2m).ne'
        field_simp [hs0, hmpos.ne']
        nlinarith [hss]
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hsum
    have hc : (m : ℝ) * (1 / (2 * (m : ℝ) ^ 3)) = 1 / (2 * (m : ℝ) ^ 2) := by
      field_simp [hmpos.ne']
    linarith [hsum, hc]
  have h3pos : (0 : ℝ) ≤ 1 / (3 * (m : ℝ) ^ 2) := by positivity
  rw [hsum_int, hcube, hsum_fin]
  have hhalf : (1 / (2 * (m : ℝ))) * (∑ k ∈ Finset.range m, (δ (k + 1)) ^ 2) +
      (1 / (2 * (m : ℝ))) * (∑ k ∈ Finset.range m, (δ (k + 1)) ^ 2) =
      (1 / (m : ℝ)) * (∑ k ∈ Finset.range m, (δ (k + 1)) ^ 2) := by ring
  linarith [hamgm, h3pos, hhalf]

/-- Möbius counting identity for Farey fractions: for `N ≥ 1` and `t ∈ [0, 1]`,
`#{q ∈ F_N \ {0} : q ≤ t} = ∑_{j=1}^N M(⌊N/j⌋) * ⌊j t⌋`. -/
private lemma fareyCount_eq_sum_mertens {N : ℕ} (_hN : 1 ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((((Farey.fareyFinset N).erase 0).filter (fun q : ℚ => (q : ℝ) ≤ t)).card : ℝ) =
      ∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Nat.floor ((j : ℝ) * t) : ℝ) := by
  -- Biject with `{(a, d) ∈ fareyPairs N | (a : ℝ) / d ≤ t}`
  have hcard_pairs :
      (((Farey.fareyFinset N).erase 0).filter (fun q : ℚ => (q : ℝ) ≤ t)).card =
      ((fareyPairs N).filter (fun p => (p.1 : ℝ) ≤ (p.2 : ℝ) * t)).card := by
    rw [fareyFinset_erase_zero_eq_image]
    symm
    refine Finset.card_bij (fun p _ => (p.1 : ℚ) / (p.2 : ℚ)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_image_of_mem _ hp.1, ?_⟩
      have hdpos : (0 : ℝ) < p.2 := by
        have := (mem_fareyPairs.mp hp.1).1; exact_mod_cast (by omega : 0 < p.2)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      exact (div_le_iff₀ hdpos).mpr (by simpa [mul_comm] using hp.2)
    · intro p₁ hp₁ p₂ hp₂ heq
      exact fareyPairs_injOn N (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq
    · intro q hq
      rw [Finset.mem_filter, Finset.mem_image] at hq
      obtain ⟨⟨p, hp, rfl⟩, hqt⟩ := hq
      refine ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
      have hdpos : (0 : ℝ) < p.2 := by
        have := (mem_fareyPairs.mp hp).1; exact_mod_cast (by omega : 0 < p.2)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at hqt
      simpa [mul_comm] using (div_le_iff₀ hdpos).mp hqt
  rw [hcard_pairs]
  -- Rewrite indicator `[Nat.Coprime a d]` via Möbius inversion `∑_{g | gcd(a, d)} μ(g)`
  have hind : ∀ a d : ℕ, 1 ≤ d →
      (if Nat.Coprime a d then (1 : ℝ) else 0) =
        ∑ g ∈ (Nat.gcd a d).divisors, (ArithmeticFunction.moebius g : ℝ) := by
    intro a d _
    rw [sum_divisors_moebius_real (Nat.gcd a d)]
  -- Express cardinality as double sum over `d ∈ Icc 1 N`, `a ∈ Icc 1 ⌊d * t⌋₊`
  have hsum_ad : (((fareyPairs N).filter (fun p => (p.1 : ℝ) ≤ (p.2 : ℝ) * t)).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (Nat.floor ((d : ℝ) * t)),
        if Nat.Coprime a d then (1 : ℝ) else 0 := by
    have hnat : ((fareyPairs N).filter (fun p => (p.1 : ℝ) ≤ (p.2 : ℝ) * t)).card =
        ∑ d ∈ Finset.Icc 1 N, ((Finset.Icc 1 (Nat.floor ((d : ℝ) * t))).filter
          (fun a => Nat.Coprime a d)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
      · rintro ⟨a, d⟩ h
        rw [Finset.mem_filter, mem_fareyPairs] at h
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        refine ⟨⟨h.1.1, h.1.2.1⟩, ⟨h.1.2.2.1, ?_⟩, h.1.2.2.2.2⟩
        exact Nat.le_floor h.2
      · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        exact Prod.ext heq.2 heq.1
      · rintro ⟨d, a⟩ h
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at h
        have ha_le_dt : (a : ℝ) ≤ (d : ℝ) * t :=
          (Nat.le_floor_iff (by positivity)).mp h.2.1.2
        have ha_le_d : a ≤ d := by
          have : (a : ℝ) ≤ (d : ℝ) := ha_le_dt.trans (mul_le_of_le_one_right (by positivity) ht1)
          exact_mod_cast this
        refine ⟨(a, d), ?_, rfl⟩
        rw [Finset.mem_filter, mem_fareyPairs]
        exact ⟨⟨h.1.1, h.1.2, h.2.1.1, ha_le_d, h.2.2⟩, ha_le_dt⟩
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [hsum_ad]
  -- Substitute Möbius sum and swap summation order to `(g, j)` with `g * j ≤ N`
  have hswap : (∑ d ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 (Nat.floor ((d : ℝ) * t)),
        if Nat.Coprime a d then (1 : ℝ) else 0) =
      ∑ g ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius g : ℝ) *
        ∑ j ∈ Finset.Icc 1 (N / g), (Nat.floor ((j : ℝ) * t) : ℝ) := by
    have h1 : ∀ d ∈ Finset.Icc 1 N,
        (∑ a ∈ Finset.Icc 1 (Nat.floor ((d : ℝ) * t)),
          if Nat.Coprime a d then (1 : ℝ) else 0) =
        ∑ g ∈ d.divisors, (ArithmeticFunction.moebius g : ℝ) *
          (Nat.floor (((d / g : ℕ) : ℝ) * t) : ℝ) := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      simp_rw [hind _ d hd.1]
      -- Swap `a` and `g | d`: `g | gcd(a, d) ↔ g | d ∧ g | a`
      have hswap_a : (∑ a ∈ Finset.Icc 1 (Nat.floor ((d : ℝ) * t)),
            ∑ g ∈ (Nat.gcd a d).divisors, (ArithmeticFunction.moebius g : ℝ)) =
          ∑ g ∈ d.divisors, ∑ a ∈ (Finset.Icc 1 (Nat.floor ((d : ℝ) * t))).filter (fun a => g ∣ a),
            (ArithmeticFunction.moebius g : ℝ) := by
        have hrew : ∀ a ∈ Finset.Icc 1 (Nat.floor ((d : ℝ) * t)),
            ∑ g ∈ (Nat.gcd a d).divisors, (ArithmeticFunction.moebius g : ℝ) =
            ∑ g ∈ d.divisors, if g ∣ a then (ArithmeticFunction.moebius g : ℝ) else 0 := by
          intro a _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext g
          simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
          have hd0 : d ≠ 0 := by omega
          have hgcd0 : Nat.gcd a d ≠ 0 := (Nat.gcd_pos_of_pos_right a (by omega)).ne'
          tauto
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_filter]
      rw [hswap_a]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hgdvd : g ∣ d := Nat.dvd_of_mem_divisors hg
      have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgdvd (by omega)
      have hcard_mult : ((Finset.Icc 1 (Nat.floor ((d : ℝ) * t))).filter (fun a => g ∣ a)).card =
          (Finset.Icc 1 (Nat.floor (((d / g : ℕ) : ℝ) * t))).card := by
        refine Finset.card_bij (fun a _ => a / g) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_Icc] at ha
          simp only [Finset.mem_Icc]
          have ha_dt : (a : ℝ) ≤ (d : ℝ) * t :=
            (Nat.le_floor_iff (by positivity)).mp ha.1.2
          have hmul_a : (g : ℝ) * ((a / g : ℕ) : ℝ) = (a : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' ha.2
          have hmul_d : (g : ℝ) * ((d / g : ℕ) : ℝ) = (d : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' hgdvd
          have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
          refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) ha.2) hgpos, ?_⟩
          refine Nat.le_floor ?_
          rw [← hmul_a, ← hmul_d, mul_assoc] at ha_dt
          exact le_of_mul_le_mul_left ha_dt hgR
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_filter] at ha₁ ha₂
          rw [← Nat.mul_div_cancel' ha₁.2, ← Nat.mul_div_cancel' ha₂.2, heq]
        · intro b hb
          simp only [Finset.mem_Icc] at hb
          have hb_dt : (b : ℝ) ≤ ((d / g : ℕ) : ℝ) * t :=
            (Nat.le_floor_iff (by positivity)).mp hb.2
          have hmul_d : (g : ℝ) * ((d / g : ℕ) : ℝ) = (d : ℝ) := by
            exact_mod_cast Nat.mul_div_cancel' hgdvd
          have hgb_dt : ((g * b : ℕ) : ℝ) ≤ (d : ℝ) * t := by
            push_cast
            rw [← hmul_d, mul_assoc]
            exact mul_le_mul_of_nonneg_left hb_dt (by positivity)
          refine ⟨g * b, ?_, Nat.mul_div_cancel_left b hgpos⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by nlinarith, Nat.le_floor hgb_dt⟩, dvd_mul_right g b⟩
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard_mult
      exact_mod_cast hcard_mult
    rw [Finset.sum_congr rfl h1]
    -- Now swap `(d, g | d)` to `(g, j = d / g)` with `g ∈ Icc 1 N`, `j ∈ Icc 1 (N / g)`
    rw [Finset.sum_sigma' (s := Finset.Icc 1 N) (t := fun d => d.divisors)]
    symm
    rw [Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _,
      Finset.sum_sigma' (s := Finset.Icc 1 N) (t := fun g => Finset.Icc 1 (N / g))]
    refine Finset.sum_bij (fun x _ => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨g, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
      have hgj : g * j ≤ N := (Nat.mul_le_mul_left g h.2.2).trans (Nat.mul_div_le N g)
      exact ⟨⟨by nlinarith, hgj⟩, dvd_mul_right g j, by nlinarith⟩
    · rintro ⟨g₁, j₁⟩ h₁ ⟨g₂, j₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h₁ h₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hmul, rfl⟩
      have hj : j₁ = j₂ := Nat.eq_of_mul_eq_mul_left (by omega : 0 < g₁) hmul
      subst hj; rfl
    · rintro ⟨d, g⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
      have hgpos : 0 < g := Nat.pos_of_dvd_of_pos h.2.1 (by omega)
      refine ⟨⟨g, d / g⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc]
        exact ⟨⟨hgpos, (Nat.le_of_dvd (by omega) h.2.1).trans h.1.2⟩,
          Nat.div_pos (Nat.le_of_dvd (by omega) h.2.1) hgpos, Nat.div_le_div_right h.1.2⟩
      · exact Sigma.ext (Nat.mul_div_cancel' h.2.1) (heq_of_eq rfl)
    · rintro ⟨g, j⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      simp [Nat.mul_div_cancel_left j (by omega : 0 < g)]
  rw [hswap]
  -- Finally swap `(g, j)` to `(j, g)` with `g ≤ N / j`
  rw [Finset.sum_congr rfl fun g _ => Finset.mul_sum _ _ _,
    Finset.sum_sigma' (s := Finset.Icc 1 N) (t := fun g => Finset.Icc 1 (N / g))]
  symm
  unfold mertens
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _,
    Finset.sum_sigma' (s := Finset.Icc 1 N) (t := fun j => Finset.Icc 1 (N / j))]
  refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, g⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
    have hgj : g * j ≤ N := by
      calc g * j = j * g := mul_comm g j
        _ ≤ j * (N / j) := Nat.mul_le_mul_left j h.2.2
        _ ≤ N := Nat.mul_div_le N j
    exact ⟨⟨h.2.1, (Nat.le_mul_of_pos_right g (by omega : 0 < j)).trans hgj⟩,
      h.1.1, (Nat.le_div_iff_mul_le (by omega : 0 < g)).mpr (by rw [mul_comm]; exact hgj)⟩
  · rintro ⟨j₁, g₁⟩ _ ⟨j₂, g₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, rfl⟩; rfl
  · rintro ⟨g, j⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    have hgj : j * g ≤ N := by
      calc j * g = g * j := mul_comm j g
        _ ≤ g * (N / g) := Nat.mul_le_mul_left g h.2.2
        _ ≤ N := Nat.mul_div_le N g
    exact ⟨⟨j, g⟩, by
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨h.2.1, (Nat.le_mul_of_pos_right j (by omega : 0 < g)).trans hgj⟩,
        h.1.1, (Nat.le_div_iff_mul_le (by omega : 0 < j)).mpr (by rw [mul_comm]; exact hgj)⟩,
      by simp⟩
  · intro _ _; rfl

/-- Fundamental Mertens sum identity: `∑_{j=1}^N M(⌊N/j⌋) = 1` for `N ≥ 1`. -/
private lemma sum_mertens_div_eq_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, mertens (N / j) = 1 := by
  unfold mertens
  rw [Finset.sum_sigma' (s := Finset.Icc 1 N) (t := fun j => Finset.Icc 1 (N / j))]
  have hbij : ∑ x ∈ (Finset.Icc 1 N).sigma (fun j => Finset.Icc 1 (N / j)),
      (ArithmeticFunction.moebius x.2 : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ g ∈ n.divisors, (ArithmeticFunction.moebius g : ℝ) := by
    rw [Finset.sum_sigma' (s := Finset.Icc 1 N) (t := fun n => n.divisors)]
    refine Finset.sum_bij (fun x _ => ⟨x.1 * x.2, x.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨j, g⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
      have hjg : j * g ≤ N := (Nat.mul_le_mul_left j h.2.2).trans (Nat.mul_div_le N j)
      exact ⟨⟨by nlinarith, hjg⟩, dvd_mul_left g j, by nlinarith⟩
    · rintro ⟨j₁, g₁⟩ h₁ ⟨j₂, g₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h₁ h₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hmul, rfl⟩
      have hj : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < g₁) hmul
      subst hj; rfl
    · rintro ⟨n, g⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
      have hgpos : 0 < g := Nat.pos_of_dvd_of_pos h.2.1 (by omega)
      have hjpos : 0 < n / g := Nat.div_pos (Nat.le_of_dvd (by omega) h.2.1) hgpos
      refine ⟨⟨n / g, g⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc]
        have hng : (n / g) * g = n := Nat.div_mul_cancel h.2.1
        exact ⟨⟨hjpos, (Nat.le_mul_of_pos_right (n / g) hgpos).trans (hng.le.trans h.1.2)⟩,
          hgpos, (Nat.le_div_iff_mul_le hjpos).mpr (by rw [mul_comm, hng]; exact h.1.2)⟩
      · exact Sigma.ext (Nat.div_mul_cancel h.2.1) (heq_of_eq rfl)
    · intro _ _; rfl
  rw [hbij]
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      ∑ g ∈ n.divisors, (ArithmeticFunction.moebius g : ℝ) = if n = 1 then 1 else 0 :=
    fun n _ => sum_divisors_moebius_real n
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  simp [hN]

/-- Franel's elementary integral for coprime positive integers `p, q`:
`∫_0^1 (Int.fract (p t) - 1/2) (Int.fract (q t) - 1/2) dt = 1 / (12 p q)`, proved via the
Chinese Remainder Theorem. -/
private lemma integral_fract_sub_half_mul_coprime {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    ∫ t in (0 : ℝ)..1, (Int.fract ((p : ℝ) * t) - 1 / 2) * (Int.fract ((q : ℝ) * t) - 1 / 2) =
      1 / (12 * (p : ℝ) * (q : ℝ)) := by
  have hppos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set M := p * q
  have hMnat : 0 < M := Nat.mul_pos (by omega) (by omega)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hMnat
  set f : ℝ → ℝ := fun t => (Int.fract ((p : ℝ) * t) - 1 / 2) * (Int.fract ((q : ℝ) * t) - 1 / 2)
  -- On `(k / M, (k + 1) / M)`,
  -- `f ((k + u) / M) = ((k % q + u) / q - 1/2) * ((k % p + u) / p - 1/2)`
  have hpiece : ∀ k ∈ Finset.range M,
      IntervalIntegrable f volume ((k : ℝ) / (M : ℝ)) (((k + 1 : ℕ) : ℝ) / (M : ℝ)) ∧
      (∫ t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), f t) =
        (1 / (M : ℝ)) * ∫ u in (0 : ℝ)..1,
          (((k % q : ℕ) : ℝ) + u) / (q : ℝ) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) -
            (1 / 2) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) := by
    intro k hk
    set a := (k : ℝ) / (M : ℝ)
    set b := ((k + 1 : ℕ) : ℝ) / (M : ℝ)
    have hab : a ≤ b := by
      dsimp only [a, b]; gcongr; exact_mod_cast Nat.le_succ k
    set g : ℝ → ℝ := fun t =>
      (((k % q : ℕ) : ℝ) + ((M : ℝ) * t - (k : ℝ))) / (q : ℝ) *
        ((((k % p : ℕ) : ℝ) + ((M : ℝ) * t - (k : ℝ))) / (p : ℝ) - 1 / 2) -
      (1 / 2) * ((((k % p : ℕ) : ℝ) + ((M : ℝ) * t - (k : ℝ))) / (p : ℝ) - 1 / 2)
    have hEq : Set.EqOn f g (Set.Ioo a b) := by
      intro t ht
      set u := (M : ℝ) * t - (k : ℝ)
      have hu0 : 0 < u := by
        have h1 : (k : ℝ) < (M : ℝ) * t := by
          have := (div_lt_iff₀ hMpos).mp ht.1
          linarith
        linarith
      have hu1 : u < 1 := by
        have h2 : (M : ℝ) * t < (k : ℝ) + 1 := by
          have := (lt_div_iff₀ hMpos).mp ht.2
          push_cast at this; linarith
        linarith
      have hpt : (p : ℝ) * t = ((k / q : ℕ) : ℝ) + (((k % q : ℕ) : ℝ) + u) / (q : ℝ) := by
        have hdiv : (k : ℝ) = (q : ℝ) * ((k / q : ℕ) : ℝ) + ((k % q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod k q).symm
        have hMt : (M : ℝ) * t = (k : ℝ) + u := by linarith
        have hMdef : (M : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast rfl
        have : (p : ℝ) * t = ((M : ℝ) * t) / (q : ℝ) := by
          rw [hMdef]; field_simp [hqpos.ne']
        rw [this, hMt, hdiv]
        field_simp [hqpos.ne']
        ring
      have hqt : (q : ℝ) * t = ((k / p : ℕ) : ℝ) + (((k % p : ℕ) : ℝ) + u) / (p : ℝ) := by
        have hdiv : (k : ℝ) = (p : ℝ) * ((k / p : ℕ) : ℝ) + ((k % p : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod k p).symm
        have hMt : (M : ℝ) * t = (k : ℝ) + u := by linarith
        have hMdef : (M : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast rfl
        have : (q : ℝ) * t = ((M : ℝ) * t) / (p : ℝ) := by
          rw [hMdef]; field_simp [hppos.ne']
        rw [this, hMt, hdiv]
        field_simp [hppos.ne']
        ring
      have hfp : Int.fract ((p : ℝ) * t) = (((k % q : ℕ) : ℝ) + u) / (q : ℝ) := by
        rw [hpt, show ((k / q : ℕ) : ℝ) = ((k / q : ℤ) : ℝ) by norm_cast,
          Int.fract_intCast_add]
        refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
        rw [div_lt_one hqpos]
        have hmod : k % q + 1 ≤ q := Nat.mod_lt k (by omega)
        have hmodR : ((k % q : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hmod
        linarith
      have hfq : Int.fract ((q : ℝ) * t) = (((k % p : ℕ) : ℝ) + u) / (p : ℝ) := by
        rw [hqt, show ((k / p : ℕ) : ℝ) = ((k / p : ℤ) : ℝ) by norm_cast,
          Int.fract_intCast_add]
        refine Int.fract_eq_self.mpr ⟨by positivity, ?_⟩
        rw [div_lt_one hppos]
        have hmod : k % p + 1 ≤ p := Nat.mod_lt k (by omega)
        have hmodR : ((k % p : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hmod
        linarith
      dsimp only [f, g]
      rw [hfp, hfq]
      ring
    have hg_int : IntervalIntegrable g volume a b := Continuous.intervalIntegrable (by fun_prop) a b
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → f t = g t := by
      rw [Set.uIoc_of_le hab]
      have hnb : ∀ᵐ t ∂volume, t ≠ b := by
        rw [ae_iff]; simp
      filter_upwards [hnb] with t htb ht
      exact hEq ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hf_int : IntervalIntegrable f volume a b :=
      hg_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hae] with t ht hmem; exact (ht hmem).symm))
    refine ⟨hf_int, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae]
    -- Change of variable `u = M * t - k` (`t = (u + k) / M`)
    have hsub := intervalIntegral.integral_comp_mul_sub
      (a := a) (b := b) (c := (M : ℝ)) (d := (k : ℝ))
      (f := fun u : ℝ =>
        (((k % q : ℕ) : ℝ) + u) / (q : ℝ) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) -
          (1 / 2) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2)) hMpos.ne'
    have hca : (M : ℝ) * a - (k : ℝ) = 0 := by dsimp only [a]; field_simp [hMpos.ne']; ring
    have hcb : (M : ℝ) * b - (k : ℝ) = 1 := by
      dsimp only [b]; field_simp [hMpos.ne']; push_cast; ring
    rw [hca, hcb, smul_eq_mul] at hsub
    simpa [g, one_div] using hsub
  -- Sum over `k ∈ Finset.range M`
  have hsum_int : (∫ t in (0 : ℝ)..1, f t) =
      (1 / (M : ℝ)) * ∑ k ∈ Finset.range M, ∫ u in (0 : ℝ)..1,
        (((k % q : ℕ) : ℝ) + u) / (q : ℝ) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) -
          (1 / 2) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) := by
    have hgen : ∀ r : ℕ, r ≤ M →
        (∫ t in (0 : ℝ)..((r : ℝ) / (M : ℝ)), f t) =
        ∑ k ∈ Finset.range r, (∫ t in ((k : ℝ) / (M : ℝ))..(((k + 1 : ℕ) : ℝ) / (M : ℝ)), f t) := by
      intro r hr
      induction r with
      | zero => simp
      | succ k ih =>
        have hleft : IntervalIntegrable f volume 0 ((k : ℝ) / (M : ℝ)) := by
          clear ih
          induction k with
          | zero => simp
          | succ j ihj =>
            exact (ihj (by omega)).trans (hpiece j (Finset.mem_range.mpr (by omega))).1
        rw [← intervalIntegral.integral_add_adjacent_intervals hleft
          (hpiece k (Finset.mem_range.mpr (by omega))).1, ih (by omega), Finset.sum_range_succ]
    have hM1 : (M : ℝ) / (M : ℝ) = 1 := div_self hMpos.ne'
    have htot := hgen M le_rfl
    rw [hM1] at htot
    rw [htot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => (hpiece k hk).2
  rw [hsum_int, ← intervalIntegral_sum]
  swap
  · intro k _; exact Continuous.intervalIntegrable (by fun_prop) 0 1
  -- Apply CRT bijection `k ∈ range (p * q) ↔ (k % q, k % p) ∈ range q × range p`
  have hcrt : ∀ u : ℝ,
      (∑ k ∈ Finset.range M,
        ((((k % q : ℕ) : ℝ) + u) / (q : ℝ) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) -
          (1 / 2) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2))) =
      (u - 1 / 2) ^ 2 := by
    intro u
    have hfact : ∀ k : ℕ,
        (((k % q : ℕ) : ℝ) + u) / (q : ℝ) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) -
          (1 / 2) * ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) =
        ((((k % q : ℕ) : ℝ) + u) / (q : ℝ) - 1 / 2) *
          ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) := fun k => by ring
    simp_rw [hfact]
    have hbij : ∑ k ∈ Finset.range M,
        ((((k % q : ℕ) : ℝ) + u) / (q : ℝ) - 1 / 2) *
          ((((k % p : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) =
        ∑ x ∈ Finset.range q ×ˢ Finset.range p,
          ((((x.1 : ℕ) : ℝ) + u) / (q : ℝ) - 1 / 2) *
            ((((x.2 : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2) := by
      refine Finset.sum_bij (fun k _ => (k % q, k % p)) ?_ ?_ ?_ ?_
      · intro k _
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.mod_lt k (by omega), Nat.mod_lt k (by omega)⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_range] at hk₁ hk₂
        simp only [Prod.mk.injEq] at heq
        have hmod_q : k₁ ≡ k₂ [MOD q] := heq.1
        have hmod_p : k₁ ≡ k₂ [MOD p] := heq.2
        have hmod_M : k₁ ≡ k₂ [MOD M] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_p, hmod_q⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod_M
        exact hmod_M
      · rintro ⟨r, s⟩ hrs
        simp only [Finset.mem_product, Finset.mem_range] at hrs
        obtain ⟨k, hkp, hkq⟩ := Nat.chineseRemainder hcop s r
        refine ⟨k % M, Finset.mem_range.mpr (Nat.mod_lt k hMnat), ?_⟩
        simp only [Prod.mk.injEq]
        have hk_mod_q : (k % M) % q = k % q := Nat.mod_mod_of_dvd k (dvd_mul_left q p)
        have hk_mod_p : (k % M) % p = k % p := Nat.mod_mod_of_dvd k (dvd_mul_right p q)
        exact ⟨by rw [hk_mod_q, hkq, Nat.mod_eq_of_lt hrs.1],
          by rw [hk_mod_p, hkp, Nat.mod_eq_of_lt hrs.2]⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hprod_eq : (∑ r ∈ Finset.range q, ∑ s ∈ Finset.range p,
        ((((r : ℕ) : ℝ) + u) / (q : ℝ) - 1 / 2) * ((((s : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2)) =
        (∑ r ∈ Finset.range q, ((((r : ℕ) : ℝ) + u) / (q : ℝ) - 1 / 2)) *
          (∑ s ∈ Finset.range p, ((((s : ℕ) : ℝ) + u) / (p : ℝ) - 1 / 2)) :=
      (Finset.sum_mul_sum _ _ _ _).symm
    rw [hprod_eq]
    have hsum_lin : ∀ n : ℕ, 1 ≤ n →
        ∑ r ∈ Finset.range n, ((((r : ℕ) : ℝ) + u) / (n : ℝ) - 1 / 2) = u - 1 / 2 := by
      intro n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hsum_r : ∀ k : ℕ, ∑ r ∈ Finset.range k, (r : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        intro k
        induction k with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      calc ∑ r ∈ Finset.range n, ((((r : ℕ) : ℝ) + u) / (n : ℝ) - 1 / 2)
          = (∑ r ∈ Finset.range n, (r : ℝ) / (n : ℝ)) +
              (∑ _r ∈ Finset.range n, (u / (n : ℝ) - 1 / 2)) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = (∑ r ∈ Finset.range n, (r : ℝ)) / (n : ℝ) +
              (n : ℝ) * (u / (n : ℝ) - 1 / 2) := by
              rw [← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((n : ℝ) * ((n : ℝ) - 1) / 2) / (n : ℝ) + (n : ℝ) * (u / (n : ℝ) - 1 / 2) := by
              rw [hsum_r n]
        _ = u - 1 / 2 := by field_simp [hnpos.ne']; ring
    rw [hsum_lin q hq, hsum_lin p hp, sq]
  simp_rw [hcrt]
  have hint_sq : (∫ u in (0 : ℝ)..1, (u - 1 / 2) ^ 2) = 1 / 12 := by
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 3 / 3) ((u - 1 / 2) ^ 2) u := fun u _ => by
      have h1 : HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 3 / 3)
          ((3 * (u - 1 / 2) ^ 2 * 1) / 3) u :=
        ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).pow 3 |>.div_const 3
      convert h1 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  rw [hint_sq]
  have hMdef : (M : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast rfl
  rw [hMdef]
  ring

/-- Franel's integral for arbitrary positive integers `a, b`:
`∫_0^1 (Int.fract (a t) - 1/2) (Int.fract (b t) - 1/2) dt = gcd(a, b)^2 / (12 a b)`. -/
private lemma integral_fract_sub_half_mul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∫ t in (0 : ℝ)..1, (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2) =
      (Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ)) := by
  set g := Nat.gcd a b
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  set p := a / g
  set q := b / g
  have hp : 1 ≤ p := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)) hgpos
  have hq : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a b)) hgpos
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hgpos
  have ha_eq : (a : ℝ) = (g : ℝ) * (p : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : (b : ℝ) = (g : ℝ) * (q : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  -- By `g`-periodicity, `∫_0^1 h(g * t) dt = ∫_0^1 h(u) du`
  set h : ℝ → ℝ := fun u => (Int.fract ((p : ℝ) * u) - 1 / 2) * (Int.fract ((q : ℝ) * u) - 1 / 2)
  have hper : ∀ u : ℝ, h (u + 1) = h u := fun u => by
    dsimp only [h]
    have h1 : (p : ℝ) * (u + 1) = (p : ℝ) * u + ((p : ℤ) : ℝ) := by push_cast; ring
    have h2 : (q : ℝ) * (u + 1) = (q : ℝ) * u + ((q : ℤ) : ℝ) := by push_cast; ring
    rw [h1, h2, Int.fract_add_intCast, Int.fract_add_intCast]
  have hchg : (∫ t in (0 : ℝ)..1,
      (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) =
      (1 / (g : ℝ)) * ∫ u in (0 : ℝ)..(g : ℝ), h u := by
    have heq : (fun t : ℝ =>
        (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) =
        fun t : ℝ => h ((g : ℝ) * t) := by
      ext t; dsimp only [h]; rw [ha_eq, hb_eq]; ring_nf
    rw [heq]
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := (g : ℝ)) h
      (by exact_mod_cast hgpos.ne')
    simpa [one_div] using hsub
  have hint_01 : IntervalIntegrable h volume 0 1 := by
    have hm : Measurable h := by
      dsimp only [h]
      exact ((measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const).mul
        ((measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const)
    refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
      hm.aestronglyMeasurable ?_
    filter_upwards with u
    dsimp only [h]
    have h1 : |Int.fract ((p : ℝ) * u) - 1 / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.fract_nonneg ((p : ℝ) * u), Int.fract_lt_one ((p : ℝ) * u)]
    have h2 : |Int.fract ((q : ℝ) * u) - 1 / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.fract_nonneg ((q : ℝ) * u), Int.fract_lt_one ((q : ℝ) * u)]
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsum_per : (∫ u in (0 : ℝ)..(g : ℝ), h u) = (g : ℝ) * ∫ u in (0 : ℝ)..1, h u := by
    have hiter : ∀ n : ℕ, ∀ v : ℝ, h (v + n) = h v := by
      intro n; induction n with
      | zero => intro v; simp
      | succ s ihs => intro v; rw [Nat.cast_succ, ← add_assoc, hper, ihs]
    have hstep_int : ∀ m : ℕ, IntervalIntegrable h volume (m : ℝ) ((m : ℝ) + 1) := by
      intro m
      have h1 := hint_01.comp_sub_right (m : ℝ)
      rw [zero_add, add_comm (1 : ℝ) (m : ℝ)] at h1
      refine h1.congr_ae (ae_of_all _ fun u => ?_)
      have : u = (u - (m : ℝ)) + (m : ℝ) := by ring
      conv_rhs => rw [this]
      exact (hiter m (u - (m : ℝ))).symm
    have hgen : ∀ k : ℕ, (∫ u in (0 : ℝ)..(k : ℝ), h u) = (k : ℝ) * ∫ u in (0 : ℝ)..1, h u := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hleft_int : IntervalIntegrable h volume 0 (m : ℝ) := by
          clear ih
          induction m with
          | zero => rw [Nat.cast_zero]
          | succ r ihr => simpa [Nat.cast_succ] using ihr.trans (hstep_int r)
        have hstep : (∫ u in (m : ℝ)..((m : ℝ) + 1), h u) = ∫ u in (0 : ℝ)..1, h u := by
          have := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) (d := (m : ℝ)) h
          rw [zero_add, add_comm (1 : ℝ) (m : ℝ)] at this
          rw [← this]
          exact intervalIntegral.integral_congr fun u _ => hiter m u
        rw [Nat.cast_succ,
          ← intervalIntegral.integral_add_adjacent_intervals hleft_int (hstep_int m),
          ih, hstep]
        ring
    exact hgen g
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
  rw [hchg, hsum_per, one_div, inv_mul_cancel_left₀ hgR,
    integral_fract_sub_half_mul_coprime hp hq hcop, ha_eq, hb_eq]
  field_simp [hgR]

/-- **Franel's forward direction (1924)**: If `M(N) = O(N^{1/2 + ε})` for every `ε > 0`, then
the mean-square Farey discrepancy is `O(N^{-1 + ε})` for every `ε > 0`. -/
private lemma farey_discrepancy_isBigO_of_mertens
    (hM : ∀ ε : ℝ, 0 < ε → mertens =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε))) :
    ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
        ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
          ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
        =O[atTop] (fun N : ℕ => (N : ℝ) ^ (-1 + ε)) := by
  intro ε hε
  set ε' := min (ε / 2) (1 / 4)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_le : 2 * ε' ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4)]
  -- Global bound `|mertens n| ≤ K * n^(1/2 + ε')` for all `n ≥ 1`
  obtain ⟨C, hC⟩ := (hM ε' hε').bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  set K := max (max C 1) ((N₀ : ℝ) + 1)
  have hK_pos : 0 < K := by positivity
  have hM_all : ∀ n : ℕ, 1 ≤ n → |mertens n| ≤ K * (n : ℝ) ^ (1 / 2 + ε') := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    by_cases hge : N₀ ≤ n
    · have h := hN₀ n hge
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C 1).trans (le_max_left _ _)) (Real.rpow_nonneg hnpos.le _))
    · have hlt : n ≤ N₀ := by omega
      have htriv : |mertens n| ≤ (n : ℝ) := by
        unfold mertens
        calc |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)|
            ≤ ∑ k ∈ Finset.Icc 1 n, |(ArithmeticFunction.moebius k : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have : |ArithmeticFunction.moebius k| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
              exact_mod_cast this
          _ = (n : ℝ) := by simp
      have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε') :=
        Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
      have hnle : (n : ℝ) ≤ K := by
        have : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt
        linarith [le_max_right (max C 1) ((N₀ : ℝ) + 1)]
      calc |mertens n| ≤ (n : ℝ) := htriv
        _ ≤ K * 1 := by linarith
        _ ≤ K * (n : ℝ) ^ (1 / 2 + ε') := mul_le_mul_of_nonneg_left h1le hK_pos.le
  -- Convergent p-series `S₁ = ∑' a ≥ 1, a^{-(3/2 + ε')}` and `S₂ = ∑' g ≥ 1, g^{-(1 + 2ε')}`
  have hsum1 : Summable (fun a : ℕ => ((a : ℝ) ^ (-(3 / 2 + ε')))) := by
    have h := Real.summable_nat_rpow_inv (p := 3 / 2 + ε') |>.mpr (by linarith)
    refine h.congr fun a => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg a)]
  have hsum2 : Summable (fun g : ℕ => ((g : ℝ) ^ (-(1 + 2 * ε')))) := by
    have h := Real.summable_nat_rpow_inv (p := 1 + 2 * ε') |>.mpr (by linarith)
    refine h.congr fun g => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg g)]
  set S₁ := ∑' a : ℕ, (a : ℝ) ^ (-(3 / 2 + ε'))
  set S₂ := ∑' g : ℕ, (g : ℝ) ^ (-(1 + 2 * ε'))
  have hS1_nonneg : 0 ≤ S₁ := tsum_nonneg fun a => Real.rpow_nonneg (Nat.cast_nonneg a) _
  have hS2_nonneg : 0 ≤ S₂ := tsum_nonneg fun g => Real.rpow_nonneg (Nat.cast_nonneg g) _
  rw [Asymptotics.isBigO_iff]
  refine ⟨32 * (K ^ 2 / 12 * S₂ * S₁ ^ 2 + 1 / 4) + 16,
    Filter.eventually_atTop.mpr ⟨256, fun N hN => ?_⟩⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set L := (Farey.fareySeq N).length
  set m := totientSum N
  have hL : L = m + 1 := fareySeq_length_eq hN1
  have hm_ge : (N : ℝ) ^ 2 / 16 ≤ (m : ℝ) := totientSum_ge_sq hN
  have hm_pos : (0 : ℝ) < m := by nlinarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < m := by
      have : (256 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    exact_mod_cast this.le
  -- Apply `discrepancy_sq_le_integral` to `x k = (fareySeq N).get k`
  let x : Fin (m + 1) → ℝ := fun k => (((Farey.fareySeq N).get (Fin.cast hL.symm k) : ℚ) : ℝ)
  have hx0 : x ⟨0, by omega⟩ = 0 := by
    dsimp only [x]
    have := fareySeq_get_zero hN1
    exact_mod_cast this
  have hxm : x ⟨m, by omega⟩ = 1 := by
    dsimp only [x]
    have hlast := fareySeq_get_last hN1
    have hcast : Fin.cast hL.symm ⟨m, by omega⟩ = ⟨L - 1, by rw [hL]; omega⟩ := by
      ext; simp [hL]
    rw [hcast]
    exact_mod_cast hlast
  have hx_mono : StrictMono x := fun i j hij => by
    dsimp only [x]
    exact_mod_cast fareySeq_strictMono N (Fin.cast_strictMono hL.symm hij)
  have hdisc := discrepancy_sq_le_integral hm1 x hx0 hxm hx_mono
  -- Relate `Nf t` to `fareyCount`
  let Nf : ℝ → ℝ := fun t =>
    (((Finset.univ : Finset (Fin (m + 1))).filter (fun k => 1 ≤ k.1 ∧ x k ≤ t)).card : ℝ)
  have hNf_eq : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Nf t - (m : ℝ) * t =
        -(∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) - 1 / 2 := by
    intro t ht0 ht1
    have hcard_eq : Nf t =
        ((((Farey.fareyFinset N).erase 0).filter (fun q : ℚ => (q : ℝ) ≤ t)).card : ℝ) := by
      dsimp only [Nf]
      congr 1
      refine Finset.card_bij (fun k _ => (Farey.fareySeq N).get (Fin.cast hL.symm k)) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨⟨?_, ?_⟩, hk.2⟩
        · intro h0
          have hlt := hx_mono (show (⟨0, by omega⟩ : Fin (m + 1)) < k from
            Fin.mk_lt_mk.mpr (by omega : 0 < k.1))
          rw [hx0] at hlt
          dsimp only [x] at hlt
          rw [h0, Rat.cast_zero] at hlt
          exact lt_irrefl 0 hlt
        · rw [← Finset.mem_sort (r := (· ≤ ·))]
          exact List.get_mem _ _
      · intro k₁ _ k₂ _ heq
        exact (Fin.cast_strictMono hL.symm).injective ((fareySeq_strictMono N).injective heq)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_erase] at hq
        have hq_mem : q ∈ Farey.fareySeq N := by
          rw [Farey.fareySeq, Finset.mem_sort]; exact hq.1.2
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hq_mem
        refine ⟨Fin.cast hL k, ?_, by simpa using hk⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · by_contra h0
          have hk0 : k = ⟨0, by rw [fareySeq_length_eq hN1]; omega⟩ :=
            Fin.ext (by simp at h0; omega)
          rw [hk0, fareySeq_get_zero hN1] at hk
          exact hq.1.1 hk.symm
        · dsimp only [x]
          have hcast_eq : Fin.cast hL.symm (Fin.cast hL k) = k := by simp
          rw [hcast_eq, hk]
          exact hq.2
    rw [hcard_eq, fareyCount_eq_sum_mertens hN1 ht0 ht1]
    have hm_formula : (m : ℝ) = ∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (j : ℝ) := by
      have h1 := fareyCount_eq_sum_mertens hN1 zero_le_one le_rfl
      have hfilt1 : ((Farey.fareyFinset N).erase 0).filter (fun q : ℚ => (q : ℝ) ≤ 1) =
          (Farey.fareyFinset N).erase 0 := by
        refine Finset.filter_true_of_mem fun q hq => ?_
        have hqmem := Finset.mem_of_mem_erase hq
        simp only [Farey.fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image] at hqmem
        obtain ⟨d, ⟨hd1, _⟩, a, ⟨_, had⟩, rfl⟩ := hqmem
        rw [Rat.divInt_eq_div]
        push_cast
        exact (div_le_one (by exact_mod_cast (by omega : 0 < d))).mpr (by exact_mod_cast had)
      rw [hfilt1, fareyFinset_erase_zero_eq_image,
        Finset.card_image_of_injOn (fareyPairs_injOn N), card_fareyPairs] at h1
      simpa [m] using h1
    rw [hm_formula, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hsum1_eq := sum_mertens_div_eq_one hN1
    have hrew : ∑ j ∈ Finset.Icc 1 N,
        (mertens (N / j) * (Nat.floor ((j : ℝ) * t) : ℝ) - mertens (N / j) * (j : ℝ) * t) =
        -(∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) -
          (1 / 2) * ∑ j ∈ Finset.Icc 1 N, mertens (N / j) := by
      rw [Finset.mul_sum, ← neg_add', ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfr : Int.fract ((j : ℝ) * t) = (j : ℝ) * t - (Nat.floor ((j : ℝ) * t) : ℝ) := by
        rw [Int.fract, Int.floor_eq_iff.mpr ⟨Nat.floor_le (by positivity),
          by simpa using Nat.lt_floor_add_one ((j : ℝ) * t)⟩]
        norm_cast
      rw [hfr]; ring
    rw [hrew, hsum1_eq, mul_one]
  -- Evaluate `∫_0^1 (Nf t - m t)^2 dt` using Franel's integral
  have hint_eval : (∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2) =
      (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        mertens (N / a) * mertens (N / b) * ((Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ)))) +
        1 / 4 := by
    have hcongr : (∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2) =
        ∫ t in (0 : ℝ)..1,
          ((∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) ^ 2 +
            (∑ j ∈ Finset.Icc 1 N,
              mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) + 1 / 4) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [hNf_eq t ht.1 ht.2]
      ring
    rw [hcongr]
    -- Each `(Int.fract (j t) - 1/2)` is bounded measurable with integral 0
    have hint_j : ∀ j : ℕ, 1 ≤ j →
        IntervalIntegrable (fun t : ℝ => Int.fract ((j : ℝ) * t) - 1 / 2) volume 0 1 ∧
        (∫ t in (0 : ℝ)..1, (Int.fract ((j : ℝ) * t) - 1 / 2)) = 0 := by
      intro j hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hmeas : Measurable (fun t : ℝ => Int.fract ((j : ℝ) * t) - 1 / 2) :=
        (measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const
      have hint : IntervalIntegrable (fun t : ℝ => Int.fract ((j : ℝ) * t) - 1 / 2) volume 0 1 := by
        refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
        refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
          hmeas.aestronglyMeasurable ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Int.fract_nonneg ((j : ℝ) * t), Int.fract_lt_one ((j : ℝ) * t)]
      refine ⟨hint, ?_⟩
      -- By `j`-periodicity, `∫_0^1 (fract (j t) - 1/2) dt = ∫_0^1 (u - 1/2) du = 0`
      have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (c := (j : ℝ))
        (fun u : ℝ => Int.fract u - 1 / 2) hjpos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      rw [hsub]
      have hper : ∀ k : ℕ, (∫ u in (0 : ℝ)..(k : ℝ), (Int.fract u - 1 / 2)) = 0 := by
        have h01 : (∫ u in (0 : ℝ)..1, (Int.fract u - 1 / 2)) = 0 := by
          have heq : (∫ u in (0 : ℝ)..1, (Int.fract u - 1 / 2)) =
              ∫ u in (0 : ℝ)..1, (u - 1 / 2) := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [Set.uIoc_of_le zero_le_one]
            have hnb : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by
              rw [ae_iff]; simp
            filter_upwards [hnb] with u hu1 hu
            rw [Int.fract_eq_self.mpr ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩]
          rw [heq]
          have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 2 / 2) (u - 1 / 2) u := fun u _ => by
            have h1 : HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 2 / 2)
                ((2 * (u - 1 / 2) ^ 1 * 1) / 2) u :=
              ((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).pow 2 |>.div_const 2
            convert h1 using 1; ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (Continuous.intervalIntegrable (by fun_prop) 0 1)]
          norm_num
        have hint_unit : IntervalIntegrable (fun u : ℝ => Int.fract u - 1 / 2) volume 0 1 := by
          have hm : Measurable (fun u : ℝ => Int.fract u - 1 / 2) :=
            measurable_fract.sub measurable_const
          refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
          refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
            hm.aestronglyMeasurable ?_
          filter_upwards with u
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [Int.fract_nonneg u, Int.fract_lt_one u]
        have hstep_int : ∀ r : ℕ, IntervalIntegrable (fun u : ℝ => Int.fract u - 1 / 2) volume
            (r : ℝ) ((r : ℝ) + 1) := by
          intro r
          have h1 := hint_unit.comp_sub_right (r : ℝ)
          rw [zero_add, add_comm (1 : ℝ) (r : ℝ)] at h1
          refine h1.congr_ae (ae_of_all _ fun u => ?_)
          have : u = (u - (r : ℝ)) + ((r : ℤ) : ℝ) := by push_cast; ring
          dsimp only
          conv_rhs => rw [this]
          rw [Int.fract_add_intCast]
        intro k
        induction k with
        | zero => simp
        | succ r ih =>
          have hleft_int :
              IntervalIntegrable (fun u : ℝ => Int.fract u - 1 / 2) volume 0 (r : ℝ) := by
            clear ih
            induction r with
            | zero => rw [Nat.cast_zero]
            | succ s ihs => simpa [Nat.cast_succ] using ihs.trans (hstep_int s)
          have hstep : (∫ u in (r : ℝ)..((r : ℝ) + 1), (Int.fract u - 1 / 2)) = 0 := by
            have := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := 1) (d := (r : ℝ))
              (fun u : ℝ => Int.fract u - 1 / 2)
            rw [zero_add, add_comm (1 : ℝ) (r : ℝ)] at this
            rw [← this]
            have heq : (∫ x in (0 : ℝ)..1, (Int.fract (x + (r : ℝ)) - 1 / 2)) =
                ∫ x in (0 : ℝ)..1, (Int.fract x - 1 / 2) :=
              intervalIntegral.integral_congr fun x _ => by
                rw [show (r : ℝ) = ((r : ℤ) : ℝ) by norm_cast, Int.fract_add_intCast]
            rw [heq, h01]
          rw [Nat.cast_succ,
            ← intervalIntegral.integral_add_adjacent_intervals hleft_int (hstep_int r),
            ih, hstep, add_zero]
      rw [hper j, mul_zero]
    have hint_ab : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
        IntervalIntegrable (fun t : ℝ =>
          (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) volume 0 1 := by
      intro a b _ _
      have hm : Measurable (fun t : ℝ =>
          (Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) :=
        ((measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const).mul
          ((measurable_fract.comp (measurable_const.mul measurable_id)).sub measurable_const)
      refine MeasureTheory.IntegrableOn.intervalIntegrable ?_
      refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := by simp))
        hm.aestronglyMeasurable ?_
      filter_upwards with t
      have h1 : |Int.fract ((a : ℝ) * t) - 1 / 2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [Int.fract_nonneg ((a : ℝ) * t), Int.fract_lt_one ((a : ℝ) * t)]
      have h2 : |Int.fract ((b : ℝ) * t) - 1 / 2| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [Int.fract_nonneg ((b : ℝ) * t), Int.fract_lt_one ((b : ℝ) * t)]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    -- Split the integral of `S(t)^2 + S(t) + 1/4`
    have hint_S : IntervalIntegrable (fun t : ℝ =>
        ∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) volume 0 1 :=
      intervalIntegrable_sum (Finset.Icc 1 N) _ 0 1 fun j hj =>
        ((hint_j j (Finset.mem_Icc.mp hj).1).1).const_mul _
    have hint_S2 : IntervalIntegrable (fun t : ℝ =>
        (∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) ^ 2)
        volume 0 1 := by
      have hexp : (fun t : ℝ =>
          (∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) ^ 2) =
          fun t => ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
            (mertens (N / a) * mertens (N / b)) *
              ((Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) := by
        ext t
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hexp]
      refine intervalIntegrable_sum (Finset.Icc 1 N) _ 0 1 fun a ha =>
        intervalIntegrable_sum (Finset.Icc 1 N) _ 0 1 fun b hb => ?_
      exact (hint_ab a b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1).const_mul _
    rw [intervalIntegral.integral_add (hint_S2.add hint_S) intervalIntegrable_const,
      intervalIntegral.integral_add hint_S2 hint_S]
    have hlin0 : (∫ t in (0 : ℝ)..1,
        ∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) = 0 := by
      rw [intervalIntegral_sum]
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [intervalIntegral.integral_const_mul, (hint_j j (Finset.mem_Icc.mp hj).1).2, mul_zero]
      · intro j hj; exact ((hint_j j (Finset.mem_Icc.mp hj).1).1).const_mul _
    have hconst_int : (∫ _t in (0 : ℝ)..1, (1 / 4 : ℝ)) = 1 / 4 := by simp
    rw [hlin0, add_zero, hconst_int]
    congr 1
    have hexp : (fun t : ℝ =>
        (∑ j ∈ Finset.Icc 1 N, mertens (N / j) * (Int.fract ((j : ℝ) * t) - 1 / 2)) ^ 2) =
        fun t => ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
          (mertens (N / a) * mertens (N / b)) *
            ((Int.fract ((a : ℝ) * t) - 1 / 2) * (Int.fract ((b : ℝ) * t) - 1 / 2)) := by
      ext t
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hexp, intervalIntegral_sum]
    · refine Finset.sum_congr rfl fun a ha => ?_
      rw [intervalIntegral_sum]
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [intervalIntegral.integral_const_mul,
          integral_fract_sub_half_mul a b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1]
      · intro b hb
        exact (hint_ab a b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1).const_mul _
    · intro a ha
      exact intervalIntegrable_sum (Finset.Icc 1 N) _ 0 1 fun b hb =>
        (hint_ab a b (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1).const_mul _
  -- Bound the double sum by `K^2 / 12 * S₂ * S₁^2 * N^(1 + 2ε')`
  have hdouble_le : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        mertens (N / a) * mertens (N / b) * ((Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ)))) ≤
      (K ^ 2 / 12 * S₂ * S₁ ^ 2) * (N : ℝ) ^ (1 + 2 * ε') := by
    -- First bound each term by absolute value, then replace `|M(N/a)| ≤ K * (N/a)^(1/2 + ε')`
    have hstep1 : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
          mertens (N / a) * mertens (N / b) * ((Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ)))) ≤
        (K ^ 2 / 12) * (N : ℝ) ^ (1 + 2 * ε') *
          ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
            (Nat.gcd a b : ℝ) ^ 2 * (a : ℝ) ^ (-(3 / 2 + ε')) * (b : ℝ) ^ (-(3 / 2 + ε')) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [Finset.mem_Icc] at ha hb
      have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
      have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have hNa1 : 1 ≤ N / a := Nat.div_pos ha.2 (by omega)
      have hNb1 : 1 ≤ N / b := Nat.div_pos hb.2 (by omega)
      have hMa : |mertens (N / a)| ≤ K * ((N : ℝ) / (a : ℝ)) ^ (1 / 2 + ε') :=
        (hM_all (N / a) hNa1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le (by positivity)) hK_pos.le)
      have hMb : |mertens (N / b)| ≤ K * ((N : ℝ) / (b : ℝ)) ^ (1 / 2 + ε') :=
        (hM_all (N / b) hNb1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le (by positivity)) hK_pos.le)
      have hprod : mertens (N / a) * mertens (N / b) ≤
          K ^ 2 * ((N : ℝ) / (a : ℝ)) ^ (1 / 2 + ε') * ((N : ℝ) / (b : ℝ)) ^ (1 / 2 + ε') := by
        calc mertens (N / a) * mertens (N / b)
            ≤ |mertens (N / a) * mertens (N / b)| := le_abs_self _
          _ = |mertens (N / a)| * |mertens (N / b)| := abs_mul _ _
          _ ≤ (K * ((N : ℝ) / (a : ℝ)) ^ (1 / 2 + ε')) * (K * ((N : ℝ) / (b : ℝ)) ^ (1 / 2 + ε')) :=
              mul_le_mul hMa hMb (abs_nonneg _) (by positivity)
          _ = K ^ 2 * ((N : ℝ) / (a : ℝ)) ^ (1 / 2 + ε') * ((N : ℝ) / (b : ℝ)) ^ (1 / 2 + ε') := by
              ring
      have hnonneg : 0 ≤ (Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ)) := by positivity
      calc mertens (N / a) * mertens (N / b) * ((Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ)))
          ≤ (K ^ 2 * ((N : ℝ) / (a : ℝ)) ^ (1 / 2 + ε') * ((N : ℝ) / (b : ℝ)) ^ (1 / 2 + ε')) *
              ((Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ))) :=
            mul_le_mul_of_nonneg_right hprod hnonneg
        _ = K ^ 2 / 12 * (N : ℝ) ^ (1 + 2 * ε') *
              ((Nat.gcd a b : ℝ) ^ 2 * (a : ℝ) ^ (-(3 / 2 + ε')) * (b : ℝ) ^ (-(3 / 2 + ε'))) := by
            rw [Real.div_rpow hNpos.le hapos.le, Real.div_rpow hNpos.le hbpos.le]
            have hN_pow : (N : ℝ) ^ (1 / 2 + ε') * (N : ℝ) ^ (1 / 2 + ε') =
                (N : ℝ) ^ (1 + 2 * ε') := by
              rw [← Real.rpow_add hNpos]; congr 1; ring
            have ha_pow : ((a : ℝ) ^ (1 / 2 + ε') * (a : ℝ))⁻¹ = (a : ℝ) ^ (-(3 / 2 + ε')) := by
              rw [Real.rpow_neg hapos.le]
              congr 1
              calc (a : ℝ) ^ (1 / 2 + ε') * (a : ℝ)
                  = (a : ℝ) ^ (1 / 2 + ε') * (a : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (a : ℝ) ^ (3 / 2 + ε') := by
                    rw [← Real.rpow_add hapos]; congr 1; ring
            have hb_pow : ((b : ℝ) ^ (1 / 2 + ε') * (b : ℝ))⁻¹ = (b : ℝ) ^ (-(3 / 2 + ε')) := by
              rw [Real.rpow_neg hbpos.le]
              congr 1
              calc (b : ℝ) ^ (1 / 2 + ε') * (b : ℝ)
                  = (b : ℝ) ^ (1 / 2 + ε') * (b : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
                _ = (b : ℝ) ^ (3 / 2 + ε') := by
                    rw [← Real.rpow_add hbpos]; congr 1; ring
            rw [← ha_pow, ← hb_pow, ← hN_pow]
            field_simp [hapos.ne', hbpos.ne', (Real.rpow_pos_of_pos hapos _).ne',
              (Real.rpow_pos_of_pos hbpos _).ne']
    -- Bound the `gcd` sum by `S₂ * S₁^2` via `g = gcd(a, b)`, `a = g * a'`, `b = g * b'`
    have hgcd_sum : (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
          (Nat.gcd a b : ℝ) ^ 2 * (a : ℝ) ^ (-(3 / 2 + ε')) * (b : ℝ) ^ (-(3 / 2 + ε'))) ≤
        S₂ * S₁ ^ 2 := by
      -- Map `(a, b) ↦ (gcd a b, a / gcd a b, b / gcd a b)` into `Icc 1 N × Icc 1 N × Icc 1 N`
      have hterm_eq : ∀ a ∈ Finset.Icc 1 N, ∀ b ∈ Finset.Icc 1 N,
          (Nat.gcd a b : ℝ) ^ 2 * (a : ℝ) ^ (-(3 / 2 + ε')) * (b : ℝ) ^ (-(3 / 2 + ε')) =
          (Nat.gcd a b : ℝ) ^ (-(1 + 2 * ε')) *
            ((a / Nat.gcd a b : ℕ) : ℝ) ^ (-(3 / 2 + ε')) *
            ((b / Nat.gcd a b : ℕ) : ℝ) ^ (-(3 / 2 + ε')) := by
        intro a ha b hb
        rw [Finset.mem_Icc] at ha hb
        have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
        have hgR : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast hgpos
        have ha' : (a : ℝ) = (Nat.gcd a b : ℝ) * ((a / Nat.gcd a b : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
        have hb' : (b : ℝ) = (Nat.gcd a b : ℝ) * ((b / Nat.gcd a b : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
        rw [ha', hb', Real.mul_rpow hgR.le (Nat.cast_nonneg _),
          Real.mul_rpow hgR.le (Nat.cast_nonneg _)]
        have hg_pow : (Nat.gcd a b : ℝ) ^ 2 * (Nat.gcd a b : ℝ) ^ (-(3 / 2 + ε')) *
            (Nat.gcd a b : ℝ) ^ (-(3 / 2 + ε')) = (Nat.gcd a b : ℝ) ^ (-(1 + 2 * ε')) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hgR, ← Real.rpow_add hgR]
          congr 1; push_cast; ring
        calc (Nat.gcd a b : ℝ) ^ 2 *
              ((Nat.gcd a b : ℝ) ^ (-(3 / 2 + ε')) *
                ((a / Nat.gcd a b : ℕ) : ℝ) ^ (-(3 / 2 + ε'))) *
              ((Nat.gcd a b : ℝ) ^ (-(3 / 2 + ε')) *
                ((b / Nat.gcd a b : ℕ) : ℝ) ^ (-(3 / 2 + ε')))
            = ((Nat.gcd a b : ℝ) ^ 2 * (Nat.gcd a b : ℝ) ^ (-(3 / 2 + ε')) *
                (Nat.gcd a b : ℝ) ^ (-(3 / 2 + ε'))) *
              ((a / Nat.gcd a b : ℕ) : ℝ) ^ (-(3 / 2 + ε')) *
              ((b / Nat.gcd a b : ℕ) : ℝ) ^ (-(3 / 2 + ε')) := by ring
          _ = _ := by rw [hg_pow]
      rw [← Finset.sum_product']
      have hrew : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            (Nat.gcd p.1 p.2 : ℝ) ^ 2 * (p.1 : ℝ) ^ (-(3 / 2 + ε')) * (p.2 : ℝ) ^ (-(3 / 2 + ε')) =
          ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            (Nat.gcd p.1 p.2 : ℝ) ^ (-(1 + 2 * ε')) *
              ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ^ (-(3 / 2 + ε')) *
              ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ^ (-(3 / 2 + ε')) :=
        Finset.sum_congr rfl fun p hp =>
          hterm_eq p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
      rw [hrew]
      let φ : ℕ × ℕ → ℕ × ℕ × ℕ :=
        fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
      have hφ_inj : Set.InjOn φ (↑(Finset.Icc 1 N ×ˢ Finset.Icc 1 N) : Set (ℕ × ℕ)) := by
        intro p₁ _ p₂ _ heq
        simp only [φ, Prod.mk.injEq] at heq
        have h1a := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
        have h2a := Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
        have h1b := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
        have h2b := Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        exact Prod.ext (by rw [← h1a, ← h2a, heq.2.1, heq.1])
          (by rw [← h1b, ← h2b, heq.2.2, heq.1])
      have hφ_sub : (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).image φ ⊆
          Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N) := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
        simp only [Finset.mem_product, Finset.mem_Icc] at hab ⊢
        have hgpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (by omega)
        exact ⟨⟨hgpos, (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)).trans hab.1.2⟩,
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)) hgpos,
            (Nat.div_le_self a _).trans hab.1.2⟩,
          ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a b)) hgpos,
            (Nat.div_le_self b _).trans hab.2.2⟩⟩
      let F : ℕ × ℕ × ℕ → ℝ := fun q =>
        (q.1 : ℝ) ^ (-(1 + 2 * ε')) * (q.2.1 : ℝ) ^ (-(3 / 2 + ε')) * (q.2.2 : ℝ) ^ (-(3 / 2 + ε'))
      have hsum_le_box : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, F (φ p) ≤
          ∑ q ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N), F q := by
        rw [← Finset.sum_image hφ_inj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun q _ _ => by
          dsimp only [F]; positivity
      have hbox_eq : ∑ q ∈ Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N), F q =
          (∑ g ∈ Finset.Icc 1 N, (g : ℝ) ^ (-(1 + 2 * ε'))) *
            (∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-(3 / 2 + ε'))) ^ 2 := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product, F]
        rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      have hle_S2 : ∑ g ∈ Finset.Icc 1 N, (g : ℝ) ^ (-(1 + 2 * ε')) ≤ S₂ :=
        hsum2.sum_le_tsum _ (fun g _ => Real.rpow_nonneg (Nat.cast_nonneg g) _)
      have hle_S1 : ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-(3 / 2 + ε')) ≤ S₁ :=
        hsum1.sum_le_tsum _ (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) _)
      calc ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, F (φ p)
          ≤ (∑ g ∈ Finset.Icc 1 N, (g : ℝ) ^ (-(1 + 2 * ε'))) *
              (∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-(3 / 2 + ε'))) ^ 2 :=
            hsum_le_box.trans_eq hbox_eq
        _ ≤ S₂ * S₁ ^ 2 := by
            have h1nn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, (a : ℝ) ^ (-(3 / 2 + ε')) :=
              Finset.sum_nonneg fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) _
            gcongr
    calc (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
            mertens (N / a) * mertens (N / b) * ((Nat.gcd a b : ℝ) ^ 2 / (12 * (a : ℝ) * (b : ℝ))))
        ≤ (K ^ 2 / 12) * (N : ℝ) ^ (1 + 2 * ε') * (S₂ * S₁ ^ 2) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hgcd_sum (by positivity))
      _ = (K ^ 2 / 12 * S₂ * S₁ ^ 2) * (N : ℝ) ^ (1 + 2 * ε') := by ring
  -- Combine `hdisc`, `hint_eval`, `hdouble_le`, and `hm_ge`
  have hS_eq : ∑ k : Fin L,
      ((((Farey.fareySeq N).get k : ℚ) : ℝ) - ((k : ℕ) : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ 2 =
      ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2 := by
    refine Finset.sum_bij (fun k _ => Fin.cast hL k) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact (Fin.cast_strictMono hL).injective h
    · intro k _; exact ⟨Fin.cast hL.symm k, Finset.mem_univ _, by simp⟩
    · intro k _
      dsimp only [x]
      have hmL : L - 1 = m := by omega
      simp [hmL]
  have hint_scale : (∫ t in (0 : ℝ)..1, (Nf t / (m : ℝ) - t) ^ 2) =
      (1 / (m : ℝ) ^ 2) * ∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    field_simp [hm_pos.ne']
  have hS_nonneg : 0 ≤ ∑ k : Fin L,
      ((((Farey.fareySeq N).get k : ℚ) : ℝ) - ((k : ℕ) : ℝ) / ((L - 1 : ℕ) : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg hS_nonneg, Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _), hS_eq]
  have h1leN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h1le_rpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 + 2 * ε') := Real.one_le_rpow h1leN (by positivity)
  have hdisc2 : ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2 ≤
      (2 / (m : ℝ)) * (∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2) + 1 / (m : ℝ) := by
    change (1 / (2 * (m : ℝ))) * ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, (Nf t / (m : ℝ) - t) ^ 2) + 1 / (2 * (m : ℝ) ^ 2) at hdisc
    rw [hint_scale] at hdisc
    have hmul := mul_le_mul_of_nonneg_left hdisc (show (0 : ℝ) ≤ 2 * (m : ℝ) by positivity)
    have hlhs : 2 * (m : ℝ) * ((1 / (2 * (m : ℝ))) *
        ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2) =
        ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2 := by
      field_simp [hm_pos.ne']
    have hrhs : 2 * (m : ℝ) * ((1 / (m : ℝ) ^ 2) * (∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2) +
        1 / (2 * (m : ℝ) ^ 2)) =
        (2 / (m : ℝ)) * (∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2) + 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    linarith [hmul, hlhs, hrhs]
  have hinv_m : 1 / (m : ℝ) ≤ 16 / (N : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hm_pos (by positivity)]
    linarith [hm_ge]
  have hint_bound : (∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2) ≤
      (K ^ 2 / 12 * S₂ * S₁ ^ 2 + 1 / 4) * (N : ℝ) ^ (1 + 2 * ε') := by
    rw [hint_eval]
    nlinarith [hdouble_le, h1le_rpow]
  have hpow_le : (N : ℝ) ^ (-1 + 2 * ε') ≤ (N : ℝ) ^ (-1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le h1leN (by linarith)
  have hN2_le : 1 / (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (-1 + ε) := by
    rw [show (1 : ℝ) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-2 : ℝ) by
      rw [Real.rpow_neg hNpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div]]
    exact Real.rpow_le_rpow_of_exponent_le h1leN (by linarith)
  have hratio_pow : (N : ℝ) ^ (1 + 2 * ε') / (N : ℝ) ^ 2 = (N : ℝ) ^ (-1 + 2 * ε') := by
    rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hNpos]
    congr 1; push_cast; ring
  calc ∑ k : Fin (m + 1), (x k - (k.1 : ℝ) / (m : ℝ)) ^ 2
      ≤ (2 / (m : ℝ)) * (∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2) + 1 / (m : ℝ) := hdisc2
    _ ≤ (2 * (16 / (N : ℝ) ^ 2)) * ((K ^ 2 / 12 * S₂ * S₁ ^ 2 + 1 / 4) * (N : ℝ) ^ (1 + 2 * ε')) +
          16 / (N : ℝ) ^ 2 := by
        have h2m : 2 / (m : ℝ) ≤ 2 * (16 / (N : ℝ) ^ 2) := by
          rw [show (2 : ℝ) / (m : ℝ) = 2 * (1 / (m : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_left hinv_m (by norm_num)
        have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (Nf t - (m : ℝ) * t) ^ 2 :=
          intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
        have hterm1 := mul_le_mul h2m hint_bound hint_nn (by positivity)
        linarith [hterm1, hinv_m]
    _ = 32 * (K ^ 2 / 12 * S₂ * S₁ ^ 2 + 1 / 4) * ((N : ℝ) ^ (1 + 2 * ε') / (N : ℝ) ^ 2) +
          16 * (1 / (N : ℝ) ^ 2) := by ring
    _ = 32 * (K ^ 2 / 12 * S₂ * S₁ ^ 2 + 1 / 4) * (N : ℝ) ^ (-1 + 2 * ε') +
          16 * (1 / (N : ℝ) ^ 2) := by rw [hratio_pow]
    _ ≤ 32 * (K ^ 2 / 12 * S₂ * S₁ ^ 2 + 1 / 4) * (N : ℝ) ^ (-1 + ε) +
          16 * (N : ℝ) ^ (-1 + ε) := by
        have hc_nn : 0 ≤ 32 * (K ^ 2 / 12 * S₂ * S₁ ^ 2 + 1 / 4) := by positivity
        linarith [mul_le_mul_of_nonneg_left hpow_le hc_nn,
          mul_le_mul_of_nonneg_left hN2_le (show (0 : ℝ) ≤ 16 by norm_num)]
    _ = (32 * (K ^ 2 / 12 * S₂ * S₁ ^ 2 + 1 / 4) + 16) * (N : ℝ) ^ (-1 + ε) := by ring

/-! ## Section D.1: Littlewood's reverse implication (`M(N) = O(N^{1/2 + ε}) → RH`) -/

/-- The Mellin integral `g(s) = s * ∫_1^∞ M(⌊x⌋) x^{-s - 1} dx` for `1/ζ(s)`. -/
private noncomputable def mertensMellin (s : ℂ) : ℂ :=
  s * ∫ x in Set.Ioi (1 : ℝ), (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)

/-- Global Mertens bound `|M(n)| ≤ K * n^(1/2 + ε)` for all `n ≥ 1` from asymptotic `BigO`. -/
private lemma mertens_global_bound
    (hM : ∀ ε : ℝ, 0 < ε → mertens =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → |mertens n| ≤ K * (n : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC⟩ := (hM ε hε).bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  refine ⟨max (max C 1) ((N₀ : ℝ) + 1), by positivity, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hge : N₀ ≤ n
  · have h := hN₀ n hge
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C 1).trans (le_max_left _ _)) (Real.rpow_nonneg hnpos.le _))
  · have htriv : |mertens n| ≤ (n : ℝ) := by
      unfold mertens
      calc |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)|
          ≤ ∑ k ∈ Finset.Icc 1 n, |(ArithmeticFunction.moebius k : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
        _ = (n : ℝ) := by simp
    have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
    have hnle : (n : ℝ) ≤ max (max C 1) ((N₀ : ℝ) + 1) := by
      have : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : n ≤ N₀)
      linarith [le_max_right (max C 1) ((N₀ : ℝ) + 1)]
    calc |mertens n| ≤ (n : ℝ) := htriv
      _ ≤ max (max C 1) ((N₀ : ℝ) + 1) * 1 := by linarith
      _ ≤ max (max C 1) ((N₀ : ℝ) + 1) * (n : ℝ) ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_left h1le (by positivity)

/-- `mertensMellin s = (riemannZeta s)⁻¹` on `{Re s > 2}` via Abel summation by parts. -/
private lemma mertensMellin_eq_inv_riemannZeta {s : ℂ} (hs : 2 < s.re) :
    mertensMellin s = (riemannZeta s)⁻¹ := by
  have hs1 : 1 < s.re := by linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  -- Step 1: On `[n, n+1]` (`n ≥ 1`), `s * ∫_n^{n+1} M(⌊x⌋) x^{-s-1} = M(n) (n^{-s} - (n+1)^{-s})`
  have hpiece : ∀ n : ℕ, 1 ≤ n →
      IntervalIntegrable (fun x : ℝ => (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) volume
        (n : ℝ) ((n + 1 : ℕ) : ℝ) ∧
      s * (∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) =
        (mertens n : ℂ) * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ) →
        (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1) = (mertens n : ℂ) * (x : ℂ) ^ (-s - 1) := by
      rw [Set.uIoc_of_le hle]
      have hnb : ∀ᵐ x ∂volume, x ≠ ((n + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
      filter_upwards [hnb] with x hxb hx
      have hfl : ⌊x⌋₊ = n := Nat.floor_eq_iff (hnpos.le.trans hx.1.le) |>.mpr
        ⟨hx.1.le, by exact_mod_cast lt_of_le_of_ne hx.2 hxb⟩
      rw [hfl]
    have hcont : IntervalIntegrable (fun x : ℝ => (mertens n : ℂ) * (x : ℂ) ^ (-s - 1)) volume
        (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul ?_
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hnpos hx.1
      exact (Complex.continuousAt_ofReal_cpow_const
        x (-s - 1) (Or.inr hxpos.ne')).continuousWithinAt
    have hint : IntervalIntegrable (fun x : ℝ => (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) volume
        (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
      hcont.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by filter_upwards [hae] with x hx hmem; exact (hx hmem).symm))
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
    have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => -(t : ℂ) ^ (-s) / s) ((x : ℂ) ^ (-s - 1)) x := by
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hnpos hx.1
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
        have hcomp := ((hasDerivAt_id (x : ℂ)).cpow_const (c := -s)
          (Or.inl (by simp [hxpos] : 0 < ((x : ℂ)).re))).comp_ofReal
        simpa using hcomp
      have h2 := h1.neg.div_const s
      convert h2 using 1
      field_simp [hs0]
    have hcont_pow : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) volume
        (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro x hx
      rw [Set.uIcc_of_le hle] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hnpos hx.1
      exact (Complex.continuousAt_ofReal_cpow_const
        x (-s - 1) (Or.inr hxpos.ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_pow]
    field_simp [hs0]
    push_cast
    ring
  -- Step 2: Abel summation up to `N + 1`
  have habel : ∀ N : ℕ, 1 ≤ N →
      s * (∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) =
        (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)) -
          (mertens N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      have hp := (hpiece 1 le_rfl).2
      simp only [Nat.cast_one] at hp
      rw [hp]
      simp [mertens]
    | succ k hk ih =>
      have hleft : IntervalIntegrable (fun x : ℝ => (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1)) volume
          (1 : ℝ) ((k + 1 : ℕ) : ℝ) := by
        clear ih
        induction k, hk using Nat.le_induction with
        | base => simpa using (hpiece 1 le_rfl).1
        | succ j hj ihj => exact ihj.trans (hpiece (j + 1) (by omega)).1
      rw [← intervalIntegral.integral_add_adjacent_intervals hleft (hpiece (k + 1) (by omega)).1,
        mul_add, ih, (hpiece (k + 1) (by omega)).2, Finset.sum_Icc_succ_top (by omega)]
      have hM_succ : (mertens (k + 1) : ℂ) =
          (mertens k : ℂ) + (ArithmeticFunction.moebius (k + 1) : ℂ) := by
        unfold mertens
        rw [Finset.sum_Icc_succ_top (by omega)]
        push_cast; rfl
      rw [hM_succ]
      ring
  -- Step 3: Integrability on `Ioi 1` and passing to `N → ∞`
  have hM_triv : ∀ n : ℕ, |mertens n| ≤ (n : ℝ) := fun n => by
    unfold mertens
    calc |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)|
        ≤ ∑ k ∈ Finset.Icc 1 n, |(ArithmeticFunction.moebius k : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      _ = (n : ℝ) := by simp
  have hint_Ioi : IntegrableOn (fun x : ℝ => (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) volume := by
    have hm1 : Measurable (fun x : ℝ => (mertens ⌊x⌋₊ : ℂ)) :=
      (measurable_from_top (f := fun n : ℕ => (mertens n : ℂ))).comp Nat.measurable_floor
    have hm2 : Measurable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    refine Integrable.mono'
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one)
      (hm1.mul hm2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    calc |mertens ⌊x⌋₊| * x ^ (-s.re - 1)
        ≤ (⌊x⌋₊ : ℝ) * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hM_triv ⌊x⌋₊) (Real.rpow_nonneg hxpos.le _)
      _ ≤ x * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hxpos.le) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ (-s.re) := by
          have h1 : x ^ (1 : ℝ) * x ^ (-s.re - 1) = x ^ (-s.re) := by
            rw [← Real.rpow_add hxpos]; congr 1; ring
          simpa [Real.rpow_one] using h1
  have hlim_lhs : Tendsto (fun N : ℕ =>
      s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1))
      atTop (𝓝 (mertensMellin s)) := by
    unfold mertensMellin
    refine (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hint_Ioi
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul s
  have hlim_tail : Tendsto (fun N : ℕ => (mertens N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - s.re)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show ((N + 1 : ℕ) : ℂ) = (((N + 1 : ℕ) : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hN1pos, Complex.neg_re]
      calc |mertens N| * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
          ≤ ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) := by
            have hle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
            exact mul_le_mul_of_nonneg_right ((hM_triv N).trans hle) (Real.rpow_nonneg hN1pos.le _)
        _ = ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
            have h1 : ((N + 1 : ℕ) : ℝ) ^ (1 : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-s.re) =
                ((N + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
              rw [← Real.rpow_add hN1pos, sub_eq_add_neg]
            simpa [Real.rpow_one] using h1
    · have hexp : -(s.re - 1) = 1 - s.re := by ring
      rw [← hexp]
      exact (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hLsum : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs1
  have hLval : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
    have hprod := LSeries_one_mul_Lseries_moebius hs1
    rw [LSeries_one_eq_riemannZeta hs1] at hprod
    have hzne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs1
    exact eq_inv_of_mul_eq_one_right hprod
  have hlim_sum : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)⁻¹) := by
    rw [← hLval]
    have hhas := hLsum.LSeriesHasSum.tendsto_sum_nat
    have hshift := hhas.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ']
    simp only [LSeries.term_zero, add_zero]
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; omega
    · intro n hn; simp only [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k), div_eq_mul_inv,
        ← Complex.cpow_neg]
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-s)) -
        (mertens N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)⁻¹) := by
    simpa using hlim_sum.sub hlim_tail
  have hlim_eq : Tendsto (fun N : ℕ =>
      s * ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1))
      atTop (𝓝 (riemannZeta s)⁻¹) :=
    hlim_rhs.congr' (by filter_upwards [eventually_ge_atTop 1] with N hN; exact (habel N hN).symm)
  exact tendsto_nhds_unique hlim_lhs hlim_eq

/-- **Littlewood's reverse direction (1912)**: If `M(N) = O(N^{1/2 + ε})` for every `ε > 0`,
then the Riemann hypothesis holds. -/
private lemma riemannHypothesis_of_mertens_isBigO
    (hM : ∀ ε : ℝ, 0 < ε → mertens =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε))) :
    RiemannHypothesis := by
  -- Step 1: `mertensMellin` is differentiable on `{s : ℂ | 1 / 2 < s.re}`
  have hdiff_mellin : DifferentiableOn ℂ mertensMellin {s : ℂ | 1 / 2 < s.re} := by
    intro s₀ hs₀
    set δ := (s₀.re - 1 / 2) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith [Set.mem_ofPred_eq.mp hs₀]
    obtain ⟨K, hK_pos, hK⟩ := mertens_global_bound hM (ε := δ / 2) (by positivity)
    -- Bound `(x : ℝ) ^ (1/2 + δ/2) * |log x| * x ^ (-(s₀.re - δ) - 1) ≤ K' * x ^ (-1 - δ)`
    set bound : ℝ → ℝ := fun x =>
      K * (2 / δ) * x ^ (-1 - δ)
    have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ < -1) zero_lt_one).const_mul _
    have hderiv_int : HasDerivAt
        (fun s : ℂ => ∫ x in Set.Ioi (1 : ℝ), (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1))
        (∫ x in Set.Ioi (1 : ℝ),
          -((mertens ⌊x⌋₊ : ℂ) * (Real.log x : ℂ) * (x : ℂ) ^ (-s₀ - 1))) s₀ := by
      have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Set.Ioi (1 : ℝ)))
        (F := fun s x => (mertens ⌊x⌋₊ : ℂ) * (x : ℂ) ^ (-s - 1))
        (F' := fun s x => -((mertens ⌊x⌋₊ : ℂ) * (Real.log x : ℂ) * (x : ℂ) ^ (-s - 1)))
        (bound := bound) (x₀ := s₀) (s := Metric.ball s₀ δ)
        (Metric.ball_mem_nhds s₀ hδ) ?_ ?_ ?_ ?_ hbound_int ?_
      · exact hmain.2
      · refine Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun s _ => ?_
        have hm1 : Measurable (fun x : ℝ => (mertens ⌊x⌋₊ : ℂ)) :=
          (measurable_from_top (f := fun n : ℕ => (mertens n : ℂ))).comp Nat.measurable_floor
        have hm2 : Measurable (fun x : ℝ => (x : ℂ) ^ (-s - 1)) :=
          Complex.measurable_ofReal.pow_const (-s - 1)
        exact (hm1.mul hm2).aestronglyMeasurable
      · -- Integrable at `s₀`
        have hm1 : Measurable (fun x : ℝ => (mertens ⌊x⌋₊ : ℂ)) :=
          (measurable_from_top (f := fun n : ℕ => (mertens n : ℂ))).comp Nat.measurable_floor
        have hm2 : Measurable (fun x : ℝ => (x : ℂ) ^ (-s₀ - 1)) :=
          Complex.measurable_ofReal.pow_const (-s₀ - 1)
        refine Integrable.mono'
          ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ < -1) zero_lt_one).const_mul K)
          (hm1.mul hm2).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : (1 : ℝ) < x := hx
        have hxpos : 0 < x := zero_lt_one.trans hx1
        have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1.le)
        have hM_x : ‖(mertens ⌊x⌋₊ : ℂ)‖ ≤ K * x ^ (1 / 2 + δ / 2) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (hK ⌊x⌋₊ hfl1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hxpos.le) (by positivity))
            hK_pos.le)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
        calc ‖(mertens ⌊x⌋₊ : ℂ)‖ * x ^ (-s₀.re - 1)
            ≤ (K * x ^ (1 / 2 + δ / 2)) * x ^ (-s₀.re - 1) :=
              mul_le_mul_of_nonneg_right hM_x (Real.rpow_nonneg hxpos.le _)
          _ = K * x ^ (1 / 2 + δ / 2 - s₀.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
          _ ≤ K * x ^ (-1 - δ) := by
              refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
              exact Real.rpow_le_rpow_of_exponent_le hx1.le
                (by dsimp only [δ]; linarith [Set.mem_ofPred_eq.mp hs₀])
      · have hm1 : Measurable (fun x : ℝ => (mertens ⌊x⌋₊ : ℂ)) :=
          (measurable_from_top (f := fun n : ℕ => (mertens n : ℂ))).comp Nat.measurable_floor
        have hm2 : Measurable (fun x : ℝ => (Real.log x : ℂ)) :=
          Complex.measurable_ofReal.comp Real.measurable_log
        have hm3 : Measurable (fun x : ℝ => (x : ℂ) ^ (-s₀ - 1)) :=
          Complex.measurable_ofReal.pow_const (-s₀ - 1)
        exact ((hm1.mul hm2).mul hm3).neg.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs_ball
        have hx1 : (1 : ℝ) < x := hx
        have hxpos : 0 < x := zero_lt_one.trans hx1
        have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1.le)
        have hs_re : s₀.re - δ ≤ s.re := by
          have hdist : ‖s - s₀‖ < δ := dist_eq_norm s s₀ ▸ Metric.mem_ball.mp hs_ball
          have := (abs_le.mp ((Complex.abs_re_le_norm (s - s₀)).trans hdist.le)).1
          simp only [Complex.sub_re] at this
          linarith
        have hM_x : ‖(mertens ⌊x⌋₊ : ℂ)‖ ≤ K * x ^ (1 / 2 + δ / 2) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (hK ⌊x⌋₊ hfl1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hxpos.le) (by positivity))
            hK_pos.le)
        have hlog_le : Real.log x ≤ (2 / δ) * x ^ (δ / 2) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (δ / 2))
          rw [Real.log_rpow hxpos] at h1
          have h2 : (δ / 2) * Real.log x ≤ x ^ (δ / 2) := by linarith
          have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 / δ by positivity)
          have hcancel : (2 / δ) * ((δ / 2) * Real.log x) = Real.log x := by
            field_simp [hδ.ne']
          linarith [h3, hcancel]
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_real (Real.log x),
          Real.norm_of_nonneg (Real.log_nonneg hx1.le),
          Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
        calc ‖(mertens ⌊x⌋₊ : ℂ)‖ * Real.log x * x ^ (-s.re - 1)
            ≤ (K * x ^ (1 / 2 + δ / 2)) * ((2 / δ) * x ^ (δ / 2)) * x ^ (-s.re - 1) := by
              gcongr
              exact Real.log_nonneg hx1.le
          _ = K * (2 / δ) * x ^ (1 / 2 + δ - s.re - 1) := by
              have hpow : x ^ (1 / 2 + δ / 2) * x ^ (δ / 2) * x ^ (-s.re - 1) =
                  x ^ (1 / 2 + δ - s.re - 1) := by
                rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
              calc K * x ^ (1 / 2 + δ / 2) * (2 / δ * x ^ (δ / 2)) * x ^ (-s.re - 1)
                  = K * (2 / δ) * (x ^ (1 / 2 + δ / 2) * x ^ (δ / 2) * x ^ (-s.re - 1)) := by ring
                _ = _ := by rw [hpow]
          _ ≤ K * (2 / δ) * x ^ (-1 - δ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Real.rpow_le_rpow_of_exponent_le hx1.le (by dsimp only [δ] at hs_re ⊢; linarith)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
        have hxpos : 0 < x := zero_lt_one.trans hx
        have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
        have h1 : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (-z - 1))
            ((x : ℂ) ^ (-s - 1) * Complex.log (x : ℂ) * (-1)) s := by
          have hlin : HasDerivAt (fun z : ℂ => -z - 1) (-1) s :=
            (hasDerivAt_id s).neg.sub_const 1
          exact hlin.const_cpow (Or.inl hx0)
        have h2 := h1.const_mul (mertens ⌊x⌋₊ : ℂ)
        convert h2 using 1
        rw [Complex.ofReal_log hxpos.le]
        ring
    have hmul := (hasDerivAt_id s₀).mul hderiv_int
    exact hmul.differentiableAt.differentiableWithinAt
  -- Step 2: `riemannZeta s * mertensMellin s = 1` on `{Re s > 1/2} \ {1}` by identity theorem
  set U : Set ℂ := {s : ℂ | 1 / 2 < s.re} \ {1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hU_conn : IsPreconnected U := by
    set U1 : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}
    set U2 : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s.im < 0}
    set U3 : Set ℂ := {s : ℂ | 1 < s.re}
    set U4 : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s.re < 1}
    have hUeq : U = ((U1 ∪ U3) ∪ U2) ∪ U4 := by
      ext s
      simp only [U, U1, U2, U3, U4, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_union]
      constructor
      · rintro ⟨hre, hs1⟩
        rcases lt_trichotomy s.re 1 with hlt | heq | hgt
        · exact Or.inr ⟨hre, hlt⟩
        · have him : s.im ≠ 0 := fun h0 => hs1 (Complex.ext heq h0)
          rcases lt_or_gt_of_ne him with hneg | hpos
          · exact Or.inl (Or.inr ⟨hre, hneg⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hre, hpos⟩))
        · exact Or.inl (Or.inl (Or.inr hgt))
      · rintro (((⟨hre, hpos⟩ | hgt) | ⟨hre, hneg⟩) | ⟨hre, hlt⟩)
        · exact ⟨hre, fun h => by rw [h] at hpos; simp at hpos⟩
        · exact ⟨by linarith, fun h => by rw [h] at hgt; simp at hgt⟩
        · exact ⟨hre, fun h => by rw [h] at hneg; simp at hneg⟩
        · exact ⟨hre, fun h => by rw [h] at hlt; simp at hlt⟩
    have hc1 : IsPreconnected U1 :=
      ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hc2 : IsPreconnected U2 :=
      ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hc3 : IsPreconnected U3 := (convex_halfSpace_re_gt 1).isPreconnected
    have hc4 : IsPreconnected U4 :=
      ((convex_halfSpace_re_gt (1 / 2)).inter (convex_halfSpace_re_lt 1)).isPreconnected
    rw [hUeq]
    have h13 : IsPreconnected (U1 ∪ U3) :=
      hc1.union ((2 : ℂ) + Complex.I) (by simp [U1]; norm_num) (by simp [U3]) hc3
    have h132 : IsPreconnected ((U1 ∪ U3) ∪ U2) :=
      h13.union ((2 : ℂ) - Complex.I) (Or.inr (by simp [U3])) (by simp [U2]; norm_num) hc2
    exact h132.union ((3 / 4 : ℂ) + Complex.I) (Or.inl (Or.inl (by simp [U1]; norm_num)))
      (by simp [U4]; norm_num) hc4
  have hprod_ana : AnalyticOnNhd ℂ (fun s : ℂ => riemannZeta s * mertensMellin s) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    intro s hs
    have hs1 : s ≠ 1 := hs.2
    exact (differentiableAt_riemannZeta hs1).differentiableWithinAt.mul
      (hdiff_mellin s hs.1 |>.mono Set.sdiff_subset)
  have hev : (fun s : ℂ => riemannZeta s * mertensMellin s) =ᶠ[𝓝 (3 : ℂ)] (fun _ => (1 : ℂ)) := by
    have hopen : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (2 : ℝ) < (3 : ℂ).re)] with s hs
    rw [mertensMellin_eq_inv_riemannZeta hs,
      mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_lt_re (by linarith))]
  have hprod_eq : Set.EqOn (fun s : ℂ => riemannZeta s * mertensMellin s) (fun _ => (1 : ℂ)) U :=
    hprod_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hU_conn
      (by simp [U]; norm_num) hev
  have hzeta_ne_right : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hre hs1 h0
    have h1 := hprod_eq ⟨hre, hs1⟩
    dsimp only at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  -- Step 3: Deduce `RiemannHypothesis` via the functional equation
  intro s hzs htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `s.re < 1/2`: check `s ≠ -n` for all `n : ℕ`, then apply `riemannZeta_one_sub`
    have hs_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := by
      intro n hsn
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp only [add_zero] at hk; subst hk
          rw [hsn, Nat.cast_zero, neg_zero, riemannZeta_zero] at hzs
          norm_num at hzs
        · apply htriv
          refine ⟨k - 1, ?_⟩
          rw [hsn, hk]
          have : k + k = 2 * ((k - 1) + 1) := by omega
          rw [this]; push_cast; ring
      · -- Odd negative integer `s = -(2k + 1)`: `ζ(-(2k+1)) = -B_{2k+2}/(2k+2) ≠ 0`
        have hval := riemannZeta_neg_nat_eq_bernoulli (2 * k + 1)
        rw [← hk] at hval
        rw [hsn, hval] at hzs
        have h2k2 : (2 * k + 1 + 1 : ℕ) = 2 * (k + 1) := by omega
        have hB_ne : bernoulli (2 * (k + 1)) ≠ 0 := by
          intro hB0
          have hz2 := riemannZeta_two_mul_nat (Nat.succ_ne_zero k)
          rw [hB0, Rat.cast_zero, mul_zero, zero_div] at hz2
          have hne0 := riemannZeta_ne_zero_of_one_lt_re
            (show (1 : ℝ) < ((2 * (k + 1) : ℕ) : ℂ).re by
              simp; linarith [Nat.cast_nonneg (α := ℝ) k])
          exact hne0 (by simpa using hz2)
        have hB_neC : (bernoulli (2 * k + 1 + 1) : ℂ) ≠ 0 := by
          rw [h2k2]; exact Rat.cast_ne_zero.mpr hB_ne
        have hden : ((2 * k + 1 + 1 : ℕ) : ℂ) ≠ 0 := by
          exact_mod_cast Nat.succ_ne_zero (2 * k + 1)
        rw [hk] at hzs
        have : -((bernoulli (2 * k + 1 + 1) : ℂ)) / ((2 * k + 1 + 1 : ℕ) : ℂ) ≠ 0 :=
          div_ne_zero (neg_ne_zero.mpr hB_neC) hden
        exact this (by simpa [Nat.cast_add, Nat.cast_mul] using hzs)
    have hfe := riemannZeta_one_sub hs_neg hs1
    rw [hzs, mul_zero] at hfe
    have h1s_re : 1 / 2 < (1 - s).re := by simp; linarith
    have h1s_ne1 : 1 - s ≠ 1 := fun h => by
      have hs0 : s = 0 := by linear_combination -h
      exact hs_neg 0 (by simpa using hs0)
    exact hzeta_ne_right (1 - s) h1s_re h1s_ne1 hfe
  · exact hzeta_ne_right s hgt hs1 hzs

/-! ## Section D.2: Littlewood's forward implication (`RH → M(N) = O(N^{1/2 + ε})`) -/

/-- Under the Riemann hypothesis, `invRiemannZeta` is holomorphic on the entire half-plane
`{s : ℂ | 1 / 2 < s.re}`. -/
private lemma differentiableOn_invRiemannZeta_of_RH (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invRiemannZeta {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  by_cases hs1 : s = 1
  · subst hs1
    exact hasDerivAt_invRiemannZeta_one.differentiableAt.differentiableWithinAt
  · have hzne : riemannZeta s ≠ 0 := by
      intro h0
      have hnottriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have hre : s.re = -2 * ((n : ℝ) + 1) := by rw [hn]; simp
        have : (1 / 2 : ℝ) < s.re := hs
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have hre := hRH s h0 hnottriv hs1
      have : (1 / 2 : ℝ) < s.re := hs
      linarith
    have hloc : invRiemannZeta =ᶠ[𝓝 s] fun w => (riemannZeta w)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      simp [invRiemannZeta, hw]
    exact (((differentiableAt_riemannZeta hs1).inv hzne).congr_of_eventuallyEq
      hloc).differentiableWithinAt

/-- Norm of a complex power with a real exponent: `‖w ^ (r : ℂ)‖ = ‖w‖ ^ r` for `w ≠ 0`. -/
private lemma norm_cpow_ofReal_exp {w : ℂ} (hw : w ≠ 0) (r : ℝ) :
    ‖w ^ (r : ℂ)‖ = ‖w‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp,
    show (Complex.log w * (r : ℂ)).re = Real.log ‖w‖ * r by simp [Complex.log_re],
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]

/-- Under the Riemann hypothesis, `‖invRiemannZeta (σ + it)‖ ≤ M * |t|^ε` holds uniformly on
the strip `σ ∈ [σ₀, 2]`, `|t| ≥ t₁` (combining `inv_zeta_le_rpow_uniform_of_riemannHypothesis`
on `[σ₀, 1]` with Phragmén–Lindelöf on `[1, 2]`). -/
private lemma invRiemannZeta_uniform_bound_of_RH (hRH : RiemannHypothesis)
    {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) (hσ₀1 : σ₀ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ M t₁ : ℝ, 0 < M ∧ 4 ≤ t₁ ∧ ∀ σ t : ℝ, σ₀ ≤ σ → σ ≤ 2 → t₁ ≤ |t| →
      ‖invRiemannZeta (σ + t * Complex.I)‖ ≤ M * |t| ^ ε := by
  obtain ⟨t₁, ht₁4, ht₁_left⟩ := inv_zeta_le_rpow_uniform_of_riemannHypothesis hRH hσ₀ hε
  -- Bound on `Re w = 2`: `‖invRiemannZeta w‖ ≤ ∑' n, (n : ℝ) ^ (-2)`
  have hsum2 : Summable (fun n : ℕ => ((n : ℝ) ^ (-2 : ℝ))) := by
    have h := Real.summable_nat_rpow_inv (p := 2) |>.mpr (by norm_num)
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  set C₂ : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ)
  have hC₂_nonneg : 0 ≤ C₂ := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hright_bound : ∀ t : ℝ, ‖invRiemannZeta ((2 : ℂ) + t * Complex.I)‖ ≤ C₂ := by
    intro t
    set w : ℂ := (2 : ℂ) + t * Complex.I
    have hw_re : 1 < w.re := by simp [w]
    have hw1 : w ≠ 1 := fun h => by have := congr_arg Complex.re h; simp [w] at this
    have hLsum : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) w :=
      ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hw_re
    have hLval : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) w = (riemannZeta w)⁻¹ := by
      have hprod := LSeries_one_mul_Lseries_moebius hw_re
      rw [LSeries_one_eq_riemannZeta hw_re] at hprod
      exact eq_inv_of_mul_eq_one_right hprod
    rw [invRiemannZeta, ite_eq_right hw1, ← hLval, LSeries]
    calc ‖∑' n : ℕ, LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) w n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) w n‖ :=
          norm_tsum_le_tsum_norm hLsum.norm
      _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-2 : ℝ) := by
          refine Summable.tsum_le_tsum (fun n => ?_) hLsum.norm hsum2
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
          · rw [LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_natCast_cpow_of_pos hn,
              show w.re = 2 by simp [w]]
            have hmu : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_intCast]
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
            have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) :=
              Real.rpow_pos_of_pos (by exact_mod_cast hn) 2
            calc ‖(ArithmeticFunction.moebius n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ)
                ≤ 1 / (n : ℝ) ^ (2 : ℝ) := div_le_div_of_nonneg_right hmu hpow_pos.le
              _ = (n : ℝ) ^ (-2 : ℝ) := by rw [one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  -- Polynomial growth on `[1, 2] × {|Im w| ≥ 2}` from `exists_norm_inv_riemannZeta_le_rpow`
  obtain ⟨C_poly, A_poly, hC_poly, hA_poly, hpoly⟩ := exists_norm_inv_riemannZeta_le_rpow 2
  -- Define `f w = invRiemannZeta w * w ^ (-ε : ℂ)` and bound it on `[1, 2] × {|Im w| ≥ t₁}`
  let f : ℂ → ℂ := fun w => invRiemannZeta w * w ^ (-(ε : ℂ))
  have hf_cont_on : ContinuousOn f {w : ℂ | 1 / 2 < w.re} := by
    refine (differentiableOn_invRiemannZeta_of_RH hRH).continuousOn.mul ?_
    intro w hw
    have hw_slit : w ∈ Complex.slitPlane := Or.inl (by linarith [Set.mem_ofPred_eq.mp hw])
    exact ((continuousAt_id (x := w)).cpow continuousAt_const hw_slit).continuousWithinAt
  have hf_diff_on : DifferentiableOn ℂ f {w : ℂ | 1 / 2 < w.re} := by
    refine (differentiableOn_invRiemannZeta_of_RH hRH).mul ?_
    intro w hw
    have hw_slit : w ∈ Complex.slitPlane := Or.inl (by linarith [Set.mem_ofPred_eq.mp hw])
    exact ((hasDerivAt_id w).cpow_const hw_slit).differentiableAt.differentiableWithinAt
  -- Compactness bound on horizontal segments `[1, 2] × {±t₁}`
  have hcomp_top : IsCompact ((fun σ : ℝ => (σ : ℂ) + t₁ * Complex.I) '' Set.Icc (1 : ℝ) 2) :=
    isCompact_Icc.image (by fun_prop)
  have hcomp_bot : IsCompact ((fun σ : ℝ => (σ : ℂ) + (-t₁) * Complex.I) '' Set.Icc (1 : ℝ) 2) :=
    isCompact_Icc.image (by fun_prop)
  have htop_sub : (fun σ : ℝ => (σ : ℂ) + t₁ * Complex.I) '' Set.Icc (1 : ℝ) 2 ⊆
      {w : ℂ | 1 / 2 < w.re} := by
    rintro _ ⟨σ, hσ, rfl⟩; simp; linarith [hσ.1]
  have hbot_sub : (fun σ : ℝ => (σ : ℂ) + (-t₁) * Complex.I) '' Set.Icc (1 : ℝ) 2 ⊆
      {w : ℂ | 1 / 2 < w.re} := by
    rintro _ ⟨σ, hσ, rfl⟩; simp; linarith [hσ.1]
  obtain ⟨M_top, hM_top⟩ := hcomp_top.exists_bound_of_continuousOn (hf_cont_on.mono htop_sub)
  obtain ⟨M_bot, hM_bot⟩ := hcomp_bot.exists_bound_of_continuousOn (hf_cont_on.mono hbot_sub)
  set M₀ := max (max 1 C₂) (max (max M_top M_bot) 1)
  have hM₀_pos : 0 < M₀ := by positivity
  -- Left and right vertical edge bounds for `f`
  have hf_left : ∀ w : ℂ, w.re = 1 → t₁ ≤ |w.im| → ‖f w‖ ≤ M₀ := by
    intro w hre him
    have hw_ne0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
    have hw1 : w ≠ 1 := fun h => by rw [h] at him; simp at him; linarith
    have hw_eq : w = (1 : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have hinv_le : ‖invRiemannZeta w‖ ≤ |w.im| ^ ε := by
      rw [invRiemannZeta, ite_eq_right hw1, hw_eq]
      simpa using ht₁_left 1 w.im hσ₀1 le_rfl him
    have hpow_le : ‖w ^ (-(ε : ℂ))‖ ≤ |w.im| ^ (-ε) := by
      rw [show -(ε : ℂ) = ((-ε : ℝ) : ℂ) by push_cast; rfl, norm_cpow_ofReal_exp hw_ne0,
        Real.rpow_neg (norm_nonneg w), Real.rpow_neg (abs_nonneg w.im)]
      have him_pos : 0 < |w.im| := by linarith
      exact inv_anti₀ (Real.rpow_pos_of_pos him_pos ε)
        (Real.rpow_le_rpow him_pos.le (Complex.abs_im_le_norm w) hε.le)
    calc ‖f w‖ = ‖invRiemannZeta w‖ * ‖w ^ (-(ε : ℂ))‖ := norm_mul _ _
      _ ≤ |w.im| ^ ε * |w.im| ^ (-ε) := mul_le_mul hinv_le hpow_le (norm_nonneg _) (by positivity)
      _ = 1 := by rw [← Real.rpow_add (by linarith : 0 < |w.im|), add_neg_cancel, Real.rpow_zero]
      _ ≤ M₀ := (le_max_left 1 C₂).trans (le_max_left _ _)
  have hf_right : ∀ w : ℂ, w.re = 2 → t₁ ≤ |w.im| → ‖f w‖ ≤ M₀ := by
    intro w hre him
    have hw_ne0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre
    have hw_eq : w = (2 : ℂ) + (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have hinv_le : ‖invRiemannZeta w‖ ≤ C₂ := by
      rw [hw_eq]; exact hright_bound w.im
    have hpow_le : ‖w ^ (-(ε : ℂ))‖ ≤ 1 := by
      rw [show -(ε : ℂ) = ((-ε : ℝ) : ℂ) by push_cast; rfl, norm_cpow_ofReal_exp hw_ne0,
        Real.rpow_neg (norm_nonneg w)]
      have h1w : 1 ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w
        rw [hre] at this; linarith [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1w hε.le)
    calc ‖f w‖ = ‖invRiemannZeta w‖ * ‖w ^ (-(ε : ℂ))‖ := norm_mul _ _
      _ ≤ C₂ * 1 := mul_le_mul hinv_le hpow_le (norm_nonneg _) hC₂_nonneg
      _ = C₂ := mul_one _
      _ ≤ M₀ := (le_max_right 1 C₂).trans (le_max_left _ _)
  -- Growth bound for Phragmén–Lindelöf: polynomial `≤ exp(exp(|Im w|))`
  have hpoly_exp : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 2 → 4 ≤ |w.im| →
      ‖f w‖ ≤ C_poly * Real.exp (A_poly * Real.exp |w.im|) := by
    intro w h1 h2 him
    have hw_ne0 : w ≠ 0 := fun h => by rw [h] at h1; simp at h1; linarith
    have hw1 : w ≠ 1 := fun h => by rw [h] at him; simp at him; linarith
    have hinv : ‖invRiemannZeta w‖ ≤ C_poly * |w.im| ^ A_poly := by
      rw [invRiemannZeta, ite_eq_right hw1]
      exact hpoly w h1 h2 (by linarith)
    have hpow1 : ‖w ^ (-(ε : ℂ))‖ ≤ 1 := by
      rw [show -(ε : ℂ) = ((-ε : ℝ) : ℂ) by push_cast; rfl, norm_cpow_ofReal_exp hw_ne0,
        Real.rpow_neg (norm_nonneg w)]
      have h1w : 1 ≤ ‖w‖ := h1.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1w hε.le)
    have hle_exp : |w.im| ^ A_poly ≤ Real.exp (A_poly * Real.exp |w.im|) := by
      have him_pos : 0 < |w.im| := by linarith
      rw [Real.rpow_def_of_pos him_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlog : Real.log |w.im| ≤ Real.exp |w.im| :=
        (Real.log_le_sub_one_of_pos him_pos).trans (by linarith [Real.add_one_le_exp |w.im|])
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlog hA_poly
    calc ‖f w‖ = ‖invRiemannZeta w‖ * ‖w ^ (-(ε : ℂ))‖ := norm_mul _ _
      _ ≤ (C_poly * |w.im| ^ A_poly) * 1 := mul_le_mul hinv hpow1 (norm_nonneg _) (by positivity)
      _ = C_poly * |w.im| ^ A_poly := mul_one _
      _ ≤ C_poly * Real.exp (A_poly * Real.exp |w.im|) := mul_le_mul_of_nonneg_left hle_exp hC_poly
  -- Upper half-strip `[1, 2] × [t₁, ∞)`
  have hupper : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 2 → t₁ ≤ w.im → ‖f w‖ ≤ M₀ := by
    refine PhragmenLindelof.upper_vertical_half_strip (a := 1) (b := 2) (T := t₁) (M := M₀)
      ?_ ?_ ?_ ?_ ?_
    · refine ⟨hf_diff_on.mono ?_, hf_cont_on.mono ?_⟩
      · intro w hw; exact lt_trans (by norm_num) hw.1.1
      · intro w hw
        rw [Complex.closure_reProdIm, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2), closure_Ioi] at hw
        exact lt_of_lt_of_le (by norm_num) hw.1.1
    · refine ⟨1, by rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]; linarith [Real.pi_gt_three],
        A_poly, ?_⟩
      rw [Asymptotics.isBigO_iff]
      refine ⟨C_poly, ?_⟩
      rw [Filter.eventually_inf_principal]
      filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (4 : ℝ))]
        with w hw4 hstrip
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa [one_mul] using hpoly_exp w hstrip.1.1.le hstrip.1.2.le hw4
    · intro w hre him
      exact hf_left w hre (by rw [abs_of_nonneg (by linarith)]; exact him)
    · intro w hre him
      exact hf_right w hre (by rw [abs_of_nonneg (by linarith)]; exact him)
    · intro w him h1 h2
      have hw_mem : w ∈ (fun σ : ℝ => (σ : ℂ) + t₁ * Complex.I) '' Set.Icc (1 : ℝ) 2 :=
        ⟨w.re, ⟨h1, h2⟩, Complex.ext (by simp) (by simp [him])⟩
      exact (hM_top w hw_mem).trans ((le_max_left M_top M_bot).trans
        ((le_max_left _ 1).trans (le_max_right _ _)))
  -- Lower half-strip `[1, 2] × (-∞, -t₁]`
  have hlower : ∀ w : ℂ, 1 ≤ w.re → w.re ≤ 2 → w.im ≤ -t₁ → ‖f w‖ ≤ M₀ := by
    refine PhragmenLindelof.lower_vertical_half_strip (a := 1) (b := 2) (T := -t₁) (M := M₀)
      ?_ ?_ ?_ ?_ ?_
    · refine ⟨hf_diff_on.mono ?_, hf_cont_on.mono ?_⟩
      · intro w hw; exact lt_trans (by norm_num) hw.1.1
      · intro w hw
        rw [Complex.closure_reProdIm, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2), closure_Iio] at hw
        exact lt_of_lt_of_le (by norm_num) hw.1.1
    · refine ⟨1, by rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]; linarith [Real.pi_gt_three],
        A_poly, ?_⟩
      rw [Asymptotics.isBigO_iff]
      refine ⟨C_poly, ?_⟩
      rw [Filter.eventually_inf_principal]
      filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (4 : ℝ))]
        with w hw4 hstrip
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      simpa [one_mul] using hpoly_exp w hstrip.1.1.le hstrip.1.2.le hw4
    · intro w hre him
      exact hf_left w hre (by rw [abs_of_nonpos (by linarith)]; linarith)
    · intro w hre him
      exact hf_right w hre (by rw [abs_of_nonpos (by linarith)]; linarith)
    · intro w him h1 h2
      have hw_mem : w ∈ (fun σ : ℝ => (σ : ℂ) + (-t₁) * Complex.I) '' Set.Icc (1 : ℝ) 2 :=
        ⟨w.re, ⟨h1, h2⟩, Complex.ext (by simp) (by simp [him])⟩
      exact (hM_bot w hw_mem).trans ((le_max_right M_top M_bot).trans
        ((le_max_left _ 1).trans (le_max_right _ _)))
  -- Combine `[σ₀, 1]` and `[1, 2]`
  refine ⟨M₀ * 2 ^ ε + 1, t₁, by positivity, ht₁4, fun σ t hσ1 hσ2 ht => ?_⟩
  set w : ℂ := (σ : ℂ) + t * Complex.I
  have hw_re : w.re = σ := by simp [w]
  have hw_im : w.im = t := by simp [w]
  have hw_ne0 : w ≠ 0 := fun h => by rw [h] at hw_re; simp at hw_re; linarith
  have hw1 : w ≠ 1 := fun h => by
    have ht0 : t = 0 := by rw [← hw_im, h]; simp
    rw [ht0, abs_zero] at ht; linarith
  by_cases hσ_le1 : σ ≤ 1
  · rw [invRiemannZeta, ite_eq_right hw1]
    have h1 := ht₁_left σ t hσ1 hσ_le1 ht
    calc ‖(riemannZeta w)⁻¹‖ ≤ |t| ^ ε := h1
      _ = 1 * |t| ^ ε := (one_mul _).symm
      _ ≤ (M₀ * 2 ^ ε + 1) * |t| ^ ε :=
          mul_le_mul_of_nonneg_right
            (by linarith [mul_nonneg hM₀_pos.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ε)])
            (Real.rpow_nonneg (abs_nonneg t) ε)
  · push Not at hσ_le1
    have hfw : ‖f w‖ ≤ M₀ := by
      rcases le_or_gt 0 t with ht0 | ht0
      · exact hupper w (by rw [hw_re]; exact hσ_le1.le) (by rw [hw_re]; exact hσ2)
          (by rw [hw_im]; rwa [abs_of_nonneg ht0] at ht)
      · exact hlower w (by rw [hw_re]; exact hσ_le1.le) (by rw [hw_re]; exact hσ2)
          (by rw [hw_im]; rw [abs_of_neg ht0] at ht; linarith)
    have hnorm_w : ‖w‖ ≤ 2 * |t| := by
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ = |σ| + |t| := by rw [hw_re, hw_im]
        _ ≤ 2 + |t| := by rw [abs_of_pos (by linarith)]; linarith
        _ ≤ 2 * |t| := by linarith
    have hinv_eq : invRiemannZeta w = f w * w ^ (ε : ℂ) := by
      dsimp only [f]
      rw [mul_assoc, ← Complex.cpow_add _ _ hw_ne0, neg_add_cancel, Complex.cpow_zero, mul_one]
    rw [hinv_eq, norm_mul, norm_cpow_ofReal_exp hw_ne0]
    calc ‖f w‖ * ‖w‖ ^ ε
        ≤ M₀ * (2 * |t|) ^ ε :=
          mul_le_mul hfw (Real.rpow_le_rpow (norm_nonneg w) hnorm_w hε.le)
            (Real.rpow_nonneg (norm_nonneg w) ε) hM₀_pos.le
      _ = (M₀ * 2 ^ ε) * |t| ^ ε := by rw [Real.mul_rpow (by norm_num) (abs_nonneg t), mul_assoc]
      _ ≤ (M₀ * 2 ^ ε + 1) * |t| ^ ε :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg t) ε)

set_option maxHeartbeats 800000 in
-- Perron truncation, Cauchy rectangle shift, and split vertical tail bounds in one lemma
/-- **Littlewood's forward direction (1912)**: Under the Riemann hypothesis, `M(N) = O(N^{1/2 + ε})`
for every `ε > 0`, proved via Perron's formula (`PerronKernel.perron_bound`), Cauchy's rectangular
integral theorem, and the uniform reciprocal Lindelöf bound on `[1/2 + ε₁, 2]`. -/
private lemma mertens_isBigO_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → mertens =O[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 2 + ε)) := by
  intro ε hε
  set ε₁ : ℝ := min (ε / 4) (1 / 8)
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le : 2 * ε₁ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 8)]
  have hε₁_small : ε₁ ≤ 1 / 8 := min_le_right _ _
  set σ₀ : ℝ := 1 / 2 + ε₁
  set c : ℝ := 1 + ε₁
  have hσ₀_gt : 1 / 2 < σ₀ := by dsimp only [σ₀]; linarith
  have hσ₀_le1 : σ₀ ≤ 1 := by dsimp only [σ₀]; linarith
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith
  have hc_le2 : c ≤ 2 := by dsimp only [c]; linarith
  have hσ₀_lt_c : σ₀ < c := by dsimp only [σ₀, c]; linarith
  obtain ⟨M, t₁, hM_pos, ht₁4, hM_unif⟩ :=
    invRiemannZeta_uniform_bound_of_RH hRH hσ₀_gt hσ₀_le1 hε₁
  -- Compactness bound for `invRiemannZeta (σ₀ + it)` on `|t| ≤ t₁`
  have hcomp_mid : IsCompact ((fun t : ℝ => (σ₀ : ℂ) + t * Complex.I) '' Set.Icc (-t₁) t₁) :=
    isCompact_Icc.image (by fun_prop)
  have hmid_sub : (fun t : ℝ => (σ₀ : ℂ) + t * Complex.I) '' Set.Icc (-t₁) t₁ ⊆
      {s : ℂ | 1 / 2 < s.re} := by
    rintro _ ⟨t, _, rfl⟩
    change 1 / 2 < ((σ₀ : ℂ) + t * Complex.I).re
    simpa using hσ₀_gt
  obtain ⟨M_mid, hM_mid⟩ := hcomp_mid.exists_bound_of_continuousOn
    ((differentiableOn_invRiemannZeta_of_RH hRH).continuousOn.mono hmid_sub)
  set M_mid' : ℝ := max M_mid 1
  have hM_mid'_pos : 0 < M_mid' := by positivity
  -- Convergent `∑' n, n^{-c}`
  have hsum_c : Summable (fun n : ℕ => ((n : ℝ) ^ (-c))) := by
    have h := Real.summable_nat_rpow_inv (p := c) |>.mpr hc_gt1
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  set Zc : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-c)
  have hZc_nonneg : 0 ≤ Zc := tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  -- Master constant for `|mertens N| ≤ C_tot * N^(1/2 + ε)` for `N ≥ max (⌈t₁⌉₊ + 1) 4`
  set C_perron : ℝ := Zc / (Real.pi * Real.log 2) + 8 * 2 ^ c * (1 + 1 / ε₁) / Real.pi
  set C_horiz : ℝ := (c - σ₀) * M / Real.pi
  set C_left : ℝ := (2 * t₁ * M_mid' / σ₀ + 2 * M / ε₁) / (2 * Real.pi)
  set C_tot : ℝ := (C_perron + C_horiz + C_left) * 2 ^ (1 / 2 + ε)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, Filter.eventually_atTop.mpr ⟨max (Nat.ceil t₁ + 1) 4, fun N hN => ?_⟩⟩
  have hN4 : 4 ≤ N := le_of_max_le_right hN
  have hN_t1 : t₁ < (N : ℝ) := by
    have h1 : Nat.ceil t₁ + 1 ≤ N := le_of_max_le_left hN
    have h2 : t₁ ≤ (Nat.ceil t₁ : ℝ) := Nat.le_ceil t₁
    have h3 : (Nat.ceil t₁ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  set x : ℝ := (N : ℝ) + 1 / 2
  have hx_pos : 0 < x := by positivity
  have hx_ge4 : 4 ≤ x := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    dsimp only [x]; linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_gt_t1 : t₁ < x := by dsimp only [x]; linarith
  have hx_le_2N : x ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    dsimp only [x]; linarith
  have hx_ne : x ≠ 0 := hx_pos.ne'
  let T : ℝ := x
  have hT_pos : 0 < T := hx_pos
  have hmoebius_norm : ∀ n : ℕ, ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    intro n
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  -- Step 1: Perron truncation identity on the vertical line `Re s = c`
  set I_right : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ t in (-T)..T,
      invRiemannZeta ((c : ℂ) + t * Complex.I) * (x : ℂ) ^ ((c : ℂ) + t * Complex.I) /
        ((c : ℂ) + t * Complex.I)
  have hperron_diff : ‖(mertens N : ℂ) - I_right‖ ≤ C_perron * x ^ (2 * ε₁) := by
    -- Express `I_right = ∑' n, (moebius n : ℂ) * perronKernel (x / n) c T`
    let F : ℕ → ℝ → ℂ := fun n t =>
      (ArithmeticFunction.moebius n : ℂ) *
        (if n = 0 then (0 : ℂ) else ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) /
          ((c : ℂ) + t * Complex.I))
    have hterm_eq : ∀ t : ℝ,
        invRiemannZeta ((c : ℂ) + t * Complex.I) * (x : ℂ) ^ ((c : ℂ) + t * Complex.I) /
          ((c : ℂ) + t * Complex.I) = ∑' n : ℕ, F n t := by
      intro t
      set s : ℂ := (c : ℂ) + t * Complex.I
      have hs_re : 1 < s.re := by simp [s, hc_gt1]
      have hs1 : s ≠ 1 := fun h => by
        have := congr_arg Complex.re h; simp [s] at this; linarith
      have hLval : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s =
          (riemannZeta s)⁻¹ := by
        have hprod := LSeries_one_mul_Lseries_moebius hs_re
        rw [LSeries_one_eq_riemannZeta hs_re] at hprod
        exact eq_inv_of_mul_eq_one_right hprod
      rw [invRiemannZeta, ite_eq_right hs1, ← hLval, LSeries, ← tsum_mul_right, ← tsum_div_const]
      refine tsum_congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [F]
      · dsimp only [F]
        rw [LSeries.term_of_ne_zero hn.ne', ite_eq_right hn.ne']
        have hdiv_pow : ((x / (n : ℝ) : ℝ) : ℂ) ^ s = (x : ℂ) ^ s / (n : ℂ) ^ s := by
          have hnR : (0 : ℝ) < n := by exact_mod_cast hn
          have hxn : (0 : ℝ) < x / (n : ℝ) := div_pos hx_pos hnR
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hxn.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
              Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
              ← Complex.exp_sub, ← Complex.ofReal_log hxn.le, ← Complex.ofReal_log hx_pos.le,
              show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_log hnR.le, Real.log_div hx_pos.ne' hnR.ne']
          push_cast; ring_nf
        rw [hdiv_pow]; ring
    have hF_bound : ∀ n : ℕ, ∀ t : ℝ, ‖F n t‖ ≤ (x ^ c / c) * (n : ℝ) ^ (-c) := by
      intro n t
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [F, ↓reduceIte, mul_zero, norm_zero, Nat.cast_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
      · dsimp only [F]
        rw [ite_eq_right hn.ne', norm_mul, norm_div]
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hxn : (0 : ℝ) < x / (n : ℝ) := div_pos hx_pos hnR
        have hnum : ‖((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I)‖ =
            x ^ c * (n : ℝ) ^ (-c) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hxn]
          have hre : ((c : ℂ) + t * Complex.I).re = c := by simp
          rw [hre, Real.div_rpow hx_pos.le hnR.le, Real.rpow_neg hnR.le, div_eq_mul_inv]
        have hden : c ≤ ‖(c : ℂ) + t * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((c : ℂ) + t * Complex.I)
          simpa [abs_of_pos (by linarith : 0 < c)] using this
        rw [hnum]
        calc ‖(ArithmeticFunction.moebius n : ℂ)‖ *
              (x ^ c * (n : ℝ) ^ (-c) / ‖(c : ℂ) + t * Complex.I‖)
            ≤ 1 * (x ^ c * (n : ℝ) ^ (-c) / c) := by
              refine mul_le_mul (hmoebius_norm n) ?_ (by positivity) (by norm_num)
              exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden
          _ = (x ^ c / c) * (n : ℝ) ^ (-c) := by ring
    have hF_cont : ∀ n : ℕ, Continuous (F n) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [F, ↓reduceIte, mul_zero]
        exact continuous_const
      · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 := PerronKernel.continuous_perronKernel_integrand
          (div_pos hx_pos hnR) (by linarith : c ≠ 0)
        have h2 : F n = fun t : ℝ => (ArithmeticFunction.moebius n : ℂ) *
            (((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + t * Complex.I) / ((c : ℂ) + t * Complex.I)) := by
          funext t; simp [F, hn.ne']
        rw [h2]
        exact continuous_const.mul h1
    have hI_eq_tsum : I_right = ∑' n : ℕ,
        (ArithmeticFunction.moebius n : ℂ) * PerronKernel.perronKernel (x / (n : ℝ)) c T := by
      have hint_tsum : ∫ t in (-T)..T, ∑' n : ℕ, F n t = ∑' n : ℕ, ∫ t in (-T)..T, F n t := by
        rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
        have hconv : (∑' n : ℕ, ∫ t in Set.Ioc (-T) T, F n t) =
            ∑' n : ℕ, ∫ t in (-T)..T, F n t :=
          tsum_congr fun n => (intervalIntegral.integral_of_le (by linarith : -T ≤ T)).symm
        rw [← hconv]
        refine MeasureTheory.integral_tsum (fun n => (hF_cont n).aestronglyMeasurable) ?_
        have hle_enn : ∀ n : ℕ,
            ∫⁻ t in Set.Ioc (-T) T, ‖F n t‖ₑ ≤
              ENNReal.ofReal ((2 * T) * (x ^ c / c) * (n : ℝ) ^ (-c)) := by
          intro n
          have h1 : ∫⁻ t in Set.Ioc (-T) T, ‖F n t‖ₑ ≤
              ∫⁻ _ in Set.Ioc (-T) T, ENNReal.ofReal ((x ^ c / c) * (n : ℝ) ^ (-c)) := by
            refine MeasureTheory.lintegral_mono fun t => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hF_bound n t)
          refine h1.trans ?_
          rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc,
            show T - -T = 2 * T by ring, ← ENNReal.ofReal_mul (by positivity)]
          exact le_of_eq (congr_arg ENNReal.ofReal (by ring))
        refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle_enn) ?_)
        have hsum_scaled : Summable (fun n : ℕ => (2 * T) * (x ^ c / c) * (n : ℝ) ^ (-c)) :=
          hsum_c.mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_scaled]
        exact ENNReal.ofReal_lt_top
      dsimp only [I_right]
      simp_rw [hterm_eq]
      rw [hint_tsum, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [F]
      · dsimp only [F, PerronKernel.perronKernel]
        simp_rw [ite_eq_right hn.ne']
        rw [intervalIntegral.integral_const_mul]
        ring
    -- Express `(mertens N : ℂ)` as a `tsum` matching Perron's step function
    have hmertens_eq_tsum : (mertens N : ℂ) = ∑' n : ℕ,
        (ArithmeticFunction.moebius n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0) := by
      have hsupp : ∀ n : ℕ, n ∉ Finset.Icc 1 N →
          (ArithmeticFunction.moebius n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0) = 0 := by
        intro n hn
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · have hgt : N < n := by
            simp only [Finset.mem_Icc, not_and, not_le] at hn
            exact hn hn_pos
          have hN1 : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
          have hle1 : ¬ (1 < x / (n : ℝ)) := by
            rw [not_lt, div_le_one (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
            dsimp only [x]; linarith
          rw [ite_eq_right hle1, mul_zero]
      rw [tsum_eq_sum hsupp]
      unfold mertens
      push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hgt1 : 1 < x / (n : ℝ) := by
        rw [one_lt_div hnR]
        have : (n : ℝ) ≤ N := by exact_mod_cast hnN
        dsimp only [x]; linarith
      rw [ite_eq_left hgt1, mul_one]
    -- Termwise Perron bound for `n : ℕ`
    let g_err : ℕ → ℝ := fun n =>
      if n = 0 then 0 else (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| / T / Real.pi
    have hdiff_term : ∀ n : ℕ,
        ‖(ArithmeticFunction.moebius n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0) -
          (ArithmeticFunction.moebius n : ℂ) * PerronKernel.perronKernel (x / (n : ℝ)) c T‖ ≤
          g_err n := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [g_err]
      · dsimp only [g_err]
        rw [ite_eq_right hn.ne', ← mul_sub, norm_mul, norm_sub_rev]
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        have hxn_pos : 0 < x / (n : ℝ) := div_pos hx_pos hnR
        have hxn_ne1 : x / (n : ℝ) ≠ 1 := by
          intro h
          have h1 : x = (n : ℝ) := (div_eq_one_iff_eq hnR.ne').mp h
          have h2 : (2 * N + 1 : ℝ) = (2 * n : ℝ) := by dsimp only [x] at h1; linarith
          have h3 : 2 * N + 1 = 2 * n := by exact_mod_cast h2
          omega
        have hpb := PerronKernel.perron_bound hxn_pos hxn_ne1 (by linarith : 0 < c) hT_pos
        rw [← Real.rpow_def_of_pos hxn_pos] at hpb
        calc ‖(ArithmeticFunction.moebius n : ℂ)‖ *
              ‖PerronKernel.perronKernel (x / (n : ℝ)) c T -
                (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)‖
            ≤ 1 * ((x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| / T / Real.pi) :=
              mul_le_mul (hmoebius_norm n) hpb (norm_nonneg _) (by norm_num)
          _ = (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| / T / Real.pi := one_mul _
    -- Split `g_err` into middle window `S_mid = Ioc (N / 2) (2 * N)` and outer region
    set S_mid : Finset ℕ := Finset.Ioc (N / 2) (2 * N)
    have houter_le : ∀ n : ℕ, n ∉ S_mid →
        g_err n ≤ (x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c) := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [g_err, ↓reduceIte, Nat.cast_zero]
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
      · dsimp only [g_err]
        rw [ite_eq_right hn_pos.ne']
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
        have hlog2 : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
          simp only [S_mid, Finset.mem_Ioc, not_and, not_le] at hn
          by_cases hle : n ≤ N / 2
          · have h2n : 2 * (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * n ≤ N)
            have hge2 : 2 ≤ x / (n : ℝ) := by
              rw [le_div_iff₀ hnR]; dsimp only [x]; linarith
            rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
            exact Real.log_le_log (by norm_num) hge2
          · push Not at hle
            have hgt2N : 2 * N < n := hn hle
            have h2x : 2 * x ≤ (n : ℝ) := by
              have : (2 * N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt2N
              dsimp only [x]; linarith
            have hle_half : x / (n : ℝ) ≤ 1 / 2 := by
              rw [div_le_iff₀ hnR]; linarith
            have hneg : Real.log (x / (n : ℝ)) ≤ -Real.log 2 := by
              have h1 := Real.log_le_log (div_pos hx_pos hnR) hle_half
              rw [one_div, Real.log_inv] at h1; exact h1
            rw [abs_of_nonpos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]
            linarith
        have hpow_eq : (x / (n : ℝ)) ^ c / T = x ^ ε₁ * (n : ℝ) ^ (-c) := by
          rw [Real.div_rpow hx_pos.le hnR.le, Real.rpow_neg hnR.le]
          have hxc : x ^ c / T = x ^ ε₁ := by
            dsimp only [c, T]
            rw [Real.rpow_add hx_pos, Real.rpow_one, mul_div_cancel_left₀ _ hx_pos.ne']
          rw [div_div, mul_comm ((n : ℝ) ^ c) T, ← div_div, hxc, div_eq_mul_inv]
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| / T / Real.pi
            = ((x / (n : ℝ)) ^ c / T) / (Real.pi * |Real.log (x / (n : ℝ))|) := by ring
          _ ≤ (x ^ ε₁ * (n : ℝ) ^ (-c)) / (Real.pi * Real.log 2) := by
              rw [hpow_eq]
              exact div_le_div_of_nonneg_left (by positivity)
                (mul_pos Real.pi_pos hlog2_pos)
                (mul_le_mul_of_nonneg_left hlog2 Real.pi_pos.le)
          _ = (x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c) := by ring
    have hg_err_summable : Summable g_err := by
      have hdom : Summable (fun n : ℕ => (x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c)) :=
        hsum_c.mul_left _
      refine Summable.of_nonneg_of_le (fun n => by dsimp only [g_err]; split_ifs <;> positivity)
        (fun n => ?_) (hdom.add (summable_of_ne_finset_zero (s := S_mid)
          (f := fun n => if n ∈ S_mid then g_err n else 0) (fun n hn => by rw [ite_eq_right hn])))
      by_cases hn : n ∈ S_mid
      · rw [ite_eq_left hn]
        have hnn : 0 ≤ (x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c) := by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
        linarith
      · rw [ite_eq_right hn, add_zero]; exact houter_le n hn
    -- Summability of the difference series and norm bound
    have hstep_summable : Summable (fun n : ℕ =>
        (ArithmeticFunction.moebius n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0)) := by
      refine summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · simp only [Finset.mem_Icc, not_and, not_le] at hn
        have hgt : N < n := hn hn_pos
        have hN1 : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
        have hle1 : ¬ (1 < x / (n : ℝ)) := by
          rw [not_lt, div_le_one (by exact_mod_cast hn_pos : (0 : ℝ) < n)]
          dsimp only [x]; linarith
        rw [ite_eq_right hle1, mul_zero]
    have hdiff_summable : Summable (fun n : ℕ =>
        (ArithmeticFunction.moebius n : ℂ) * (if 1 < x / (n : ℝ) then (1 : ℂ) else 0) -
          (ArithmeticFunction.moebius n : ℂ) * PerronKernel.perronKernel (x / (n : ℝ)) c T) :=
      Summable.of_norm_bounded hg_err_summable hdiff_term
    have hperron_summable : Summable (fun n : ℕ =>
        (ArithmeticFunction.moebius n : ℂ) * PerronKernel.perronKernel (x / (n : ℝ)) c T) := by
      simpa using hstep_summable.sub hdiff_summable
    have hnorm_le_tsum : ‖(mertens N : ℂ) - I_right‖ ≤ ∑' n : ℕ, g_err n := by
      rw [hmertens_eq_tsum, hI_eq_tsum, ← hstep_summable.tsum_sub hperron_summable]
      exact (norm_tsum_le_tsum_norm hdiff_summable.norm).trans
        (hdiff_summable.norm.tsum_le_tsum hdiff_term hg_err_summable)
    -- Bound the middle window `∑ n ∈ S_mid, g_err n`
    have hmid_sum_le : ∑ n ∈ S_mid, g_err n ≤
        (8 * 2 ^ c * (1 + 1 / ε₁) / Real.pi) * x ^ ε₁ := by
      -- For `n ∈ S_mid`, `g_err n ≤ (2 * 2^c / π) / |x - n|`
      have hmid_pt : ∀ n ∈ S_mid, g_err n ≤ (2 * 2 ^ c / Real.pi) / |x - (n : ℝ)| := by
        intro n hn
        have hn_lo : N / 2 < n := (Finset.mem_Ioc.mp hn).1
        have hn_hi : n ≤ 2 * N := (Finset.mem_Ioc.mp hn).2
        have hn_pos : 0 < n := by omega
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
        dsimp only [g_err]
        rw [ite_eq_right hn_pos.ne']
        have hxn_le2 : x / (n : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hnR]
          have : (N : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ 2 * n)
          dsimp only [x]; linarith
        have hpow_le : (x / (n : ℝ)) ^ c ≤ 2 ^ c :=
          Real.rpow_le_rpow (div_pos hx_pos hnR).le hxn_le2 (by linarith)
        have hlog_ge : |x - (n : ℝ)| / (2 * x) ≤ |Real.log (x / (n : ℝ))| := by
          by_cases hle : n ≤ N
          · have hxn_gt1 : 1 < x / (n : ℝ) := by
              rw [one_lt_div hnR]
              have : (n : ℝ) ≤ N := by exact_mod_cast hle
              dsimp only [x]; linarith
            have h1 := Real.log_le_sub_one_of_pos (div_pos hnR hx_pos)
            have hlog_inv : Real.log ((n : ℝ) / x) = -Real.log (x / (n : ℝ)) := by
              rw [← Real.log_inv, inv_div]
            rw [hlog_inv] at h1
            have hpos_diff : 0 < x - (n : ℝ) := by
              have : (n : ℝ) ≤ N := by exact_mod_cast hle
              dsimp only [x]; linarith
            rw [abs_of_pos (Real.log_pos hxn_gt1), abs_of_pos hpos_diff]
            have h2 : (x - (n : ℝ)) / x ≤ Real.log (x / (n : ℝ)) := by
              have hsub : 1 - (n : ℝ) / x = (x - (n : ℝ)) / x := by
                rw [sub_div, div_self hx_ne]
              linarith
            have h3 : (x - (n : ℝ)) / (2 * x) ≤ (x - (n : ℝ)) / x :=
              div_le_div_of_nonneg_left hpos_diff.le hx_pos (by linarith)
            linarith
          · push Not at hle
            have hxn_lt1 : x / (n : ℝ) < 1 := by
              rw [div_lt_one hnR]
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
              dsimp only [x]; linarith
            have h1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hnR)
            have hneg_diff : x - (n : ℝ) < 0 := by
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hle
              dsimp only [x]; linarith
            rw [abs_of_neg (Real.log_neg (div_pos hx_pos hnR) hxn_lt1), abs_of_neg hneg_diff]
            have h2 : ((n : ℝ) - x) / (n : ℝ) ≤ -Real.log (x / (n : ℝ)) := by
              have hsub : 1 - x / (n : ℝ) = ((n : ℝ) - x) / (n : ℝ) := by
                rw [sub_div, div_self hnR.ne']
              linarith
            have hn_le2x : (n : ℝ) ≤ 2 * x := by
              have : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hn_hi
              dsimp only [x]; linarith
            have h3 : ((n : ℝ) - x) / (2 * x) ≤ ((n : ℝ) - x) / (n : ℝ) :=
              div_le_div_of_nonneg_left (by linarith) hnR hn_le2x
            have h4 : -(x - (n : ℝ)) / (2 * x) = ((n : ℝ) - x) / (2 * x) := by ring
            linarith
        have habs_pos : 0 < |x - (n : ℝ)| := by
          rw [abs_pos]
          intro h
          have h1 : (2 * N + 1 : ℝ) = (2 * n : ℝ) := by dsimp only [x] at h; linarith
          have h2 : 2 * N + 1 = 2 * n := by exact_mod_cast h1
          omega
        calc (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))| / T / Real.pi
            ≤ 2 ^ c / (|x - (n : ℝ)| / (2 * x)) / x / Real.pi := by
              refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hx_pos.le)
                Real.pi_pos.le
              exact div_le_div₀ (by positivity) hpow_le (by positivity) hlog_ge
          _ = (2 * 2 ^ c / Real.pi) / |x - (n : ℝ)| := by
              have hx0 : x ≠ 0 := hx_pos.ne'
              field_simp [hx0, habs_pos.ne', Real.pi_ne_zero]
      -- Bound `∑ n ∈ S_mid, 1 / |x - n| ≤ 4 * (1 + Real.log N)`
      have hharm_log : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
          have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
          have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
              Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
            rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
            have h2 : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
              push_cast; field_simp; ring
            linarith
          linarith
      have hrecip_sum : ∑ n ∈ S_mid, (1 : ℝ) / |x - (n : ℝ)| ≤ 4 * (1 + Real.log (N : ℝ)) := by
        have hsub : S_mid ⊆ Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) := by
          intro n hn
          simp only [S_mid, Finset.mem_Ioc, Finset.mem_union, Finset.mem_Icc] at hn ⊢
          omega
        have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_Icc] at h1 h2; omega
        have hle_union : ∑ n ∈ S_mid, (1 : ℝ) / |x - (n : ℝ)| ≤
            (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)|) +
              (∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / |x - (n : ℝ)|) := by
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have hleft_sum : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / |x - (n : ℝ)| ≤
            2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]
          have hbij : ∑ k ∈ Finset.Icc 1 N, 2 * ((1 : ℝ) / (k : ℝ)) =
              ∑ n ∈ Finset.Icc 1 N, 2 * ((1 : ℝ) / ((N + 1 - n : ℕ) : ℝ)) := by
            refine Finset.sum_nbij (fun k => N + 1 - k) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
            · intro a ha b hb h
              simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
            · intro n hn
              refine ⟨N + 1 - n, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega
              · simp only [Finset.mem_coe, Finset.mem_Icc] at hn; dsimp only; omega
            · intro k hk
              simp only [Finset.mem_Icc] at hk
              congr 3; omega
          rw [hbij]
          refine Finset.sum_le_sum fun n hn => ?_
          have hnN := (Finset.mem_Icc.mp hn).2
          have hnN_R : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
          have hpos : 0 < x - (n : ℝ) := by dsimp only [x]; linarith
          rw [abs_of_pos hpos, mul_one_div]
          have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
            have hle : n ≤ N + 1 := by omega
            rw [Nat.cast_sub hle]; push_cast; ring
          rw [hcast, div_le_div_iff₀ hpos (by linarith)]
          dsimp only [x]; linarith
        have hright_sum : ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / |x - (n : ℝ)| ≤
            2 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]
          have hbij : ∑ k ∈ Finset.Icc 1 N, 2 * ((1 : ℝ) / (k : ℝ)) =
              ∑ n ∈ Finset.Icc (N + 1) (2 * N), 2 * ((1 : ℝ) / ((n - N : ℕ) : ℝ)) := by
            refine Finset.sum_nbij (fun k => N + k) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
            · intro a _ b _ h; dsimp only at h; omega
            · intro n hn
              refine ⟨n - N, ?_, ?_⟩
              · simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega
              · simp only [Finset.mem_coe, Finset.mem_Icc] at hn; dsimp only; omega
            · intro k _; simp
          rw [hbij]
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 := (Finset.mem_Icc.mp hn).1
          have hn1_R : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
          have hneg : x - (n : ℝ) < 0 := by dsimp only [x]; linarith
          rw [abs_of_neg hneg, mul_one_div]
          have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := by
            rw [Nat.cast_sub (by omega : N ≤ n)]
          rw [hcast, div_le_div_iff₀ (by linarith) (by linarith)]
          dsimp only [x]; linarith
        have hlog := hharm_log N (by omega)
        linarith
      have hlog_x : 1 + Real.log (N : ℝ) ≤ (1 + 1 / ε₁) * x ^ ε₁ := by
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hlog_le : Real.log (N : ℝ) ≤ Real.log x :=
          Real.log_le_log hN_pos (by dsimp only [x]; linarith)
        have hlog_pow : Real.log x ≤ (1 / ε₁) * x ^ ε₁ := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ε₁)
          rw [Real.log_rpow hx_pos] at h1
          have h2 : ε₁ * Real.log x ≤ x ^ ε₁ := by linarith
          rw [one_div_mul_eq_div, le_div_iff₀ hε₁]; linarith
        have h1_le : (1 : ℝ) ≤ x ^ ε₁ := Real.one_le_rpow hx_ge1 hε₁.le
        nlinarith
      calc ∑ n ∈ S_mid, g_err n
          ≤ ∑ n ∈ S_mid, (2 * 2 ^ c / Real.pi) / |x - (n : ℝ)| := Finset.sum_le_sum hmid_pt
        _ = (2 * 2 ^ c / Real.pi) * ∑ n ∈ S_mid, (1 : ℝ) / |x - (n : ℝ)| := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        _ ≤ (2 * 2 ^ c / Real.pi) * (4 * (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hrecip_sum (by positivity)
        _ ≤ (2 * 2 ^ c / Real.pi) * (4 * ((1 + 1 / ε₁) * x ^ ε₁)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith
        _ = (8 * 2 ^ c * (1 + 1 / ε₁) / Real.pi) * x ^ ε₁ := by ring
    -- Combine outer `tsum` and middle `S_mid` sum
    have htsum_split : ∑' n : ℕ, g_err n ≤
        (Zc / (Real.pi * Real.log 2)) * x ^ ε₁ + ∑ n ∈ S_mid, g_err n := by
      have hdom : ∀ n : ℕ, g_err n ≤
          (x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c) +
            (if n ∈ S_mid then g_err n else 0) := by
        intro n
        by_cases hn : n ∈ S_mid
        · rw [ite_eq_left hn]
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          linarith [show 0 ≤ (x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c) by positivity]
        · rw [ite_eq_right hn, add_zero]; exact houter_le n hn
      have hsum1 : Summable (fun n : ℕ => (x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c)) :=
        hsum_c.mul_left _
      have hsum2 : Summable (fun n : ℕ => if n ∈ S_mid then g_err n else 0) :=
        summable_of_ne_finset_zero (s := S_mid) fun n hn => by rw [ite_eq_right hn]
      calc ∑' n : ℕ, g_err n
          ≤ ∑' n : ℕ, ((x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c) +
              (if n ∈ S_mid then g_err n else 0)) :=
            hg_err_summable.tsum_le_tsum hdom (hsum1.add hsum2)
        _ = (∑' n : ℕ, (x ^ ε₁ / (Real.pi * Real.log 2)) * (n : ℝ) ^ (-c)) +
              (∑' n : ℕ, if n ∈ S_mid then g_err n else 0) := hsum1.tsum_add hsum2
        _ = (Zc / (Real.pi * Real.log 2)) * x ^ ε₁ + ∑ n ∈ S_mid, g_err n := by
            have hS : (∑' n : ℕ, if n ∈ S_mid then g_err n else 0) = ∑ n ∈ S_mid, g_err n := by
              rw [tsum_eq_sum (s := S_mid) (fun n hn => ite_eq_right hn)]
              exact Finset.sum_congr rfl fun n hn => ite_eq_left hn
            rw [tsum_mul_left, hS]; dsimp only [Zc]; ring
    have hx_eps_le : x ^ ε₁ ≤ x ^ (2 * ε₁) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    calc ‖(mertens N : ℂ) - I_right‖
        ≤ ∑' n : ℕ, g_err n := hnorm_le_tsum
      _ ≤ (Zc / (Real.pi * Real.log 2)) * x ^ ε₁ +
            (8 * 2 ^ c * (1 + 1 / ε₁) / Real.pi) * x ^ ε₁ := by linarith
      _ = C_perron * x ^ ε₁ := by dsimp only [C_perron]; ring
      _ ≤ C_perron * x ^ (2 * ε₁) := by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          exact mul_le_mul_of_nonneg_left hx_eps_le (by dsimp only [C_perron]; positivity)
  -- Step 2: Cauchy rectangle shift on `[σ₀, c] × [-T, T]`
  let g : ℂ → ℂ := fun s => invRiemannZeta s * (x : ℂ) ^ s / s
  have hg_diff : DifferentiableOn ℂ g {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have h1 := (differentiableOn_invRiemannZeta_of_RH hRH) s hs
    have h2 : DifferentiableWithinAt ℂ (fun z : ℂ => (x : ℂ) ^ z) {s : ℂ | 1 / 2 < s.re} s :=
      (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hx0)).differentiableWithinAt
    exact (h1.mul h2).div differentiableWithinAt_id hs0
  have hrect_sub : Set.uIcc σ₀ c ×ℂ Set.uIcc (-T) T ⊆ {s : ℂ | 1 / 2 < s.re} := by
    intro s hs
    have h1 : s.re ∈ Set.uIcc σ₀ c := hs.1
    rw [Set.uIcc_of_le hσ₀_lt_c.le] at h1
    exact lt_of_lt_of_le hσ₀_gt h1.1
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((σ₀ : ℂ) + (-T : ℝ) * Complex.I) ((c : ℂ) + (T : ℝ) * Complex.I)
    (by
      refine hg_diff.mono ?_
      intro s hs
      have hre : ((σ₀ : ℂ) + (-T : ℝ) * Complex.I).re = σ₀ := by simp
      have hre2 : ((c : ℂ) + (T : ℝ) * Complex.I).re = c := by simp
      have him1 : ((σ₀ : ℂ) + (-T : ℝ) * Complex.I).im = -T := by simp
      have him2 : ((c : ℂ) + (T : ℝ) * Complex.I).im = T := by simp
      rw [hre, hre2, him1, him2] at hs
      exact hrect_sub hs)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add] at hcauchy
  set I_bot : ℂ := (1 / (2 * Real.pi * Complex.I)) *
      ∫ u in σ₀..c, g ((u : ℂ) + (-T : ℝ) * Complex.I)
  set I_top : ℂ := (1 / (2 * Real.pi * Complex.I)) *
      ∫ u in σ₀..c, g ((u : ℂ) + (T : ℝ) * Complex.I)
  set I_left : ℂ := (1 / (2 * Real.pi : ℂ)) *
      ∫ t in (-T)..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)
  have hshift : I_right = I_left + I_top - I_bot := by
    simp only [smul_eq_mul] at hcauchy
    have h1 := congr_arg (fun z => (1 / (2 * (Real.pi : ℂ) * Complex.I)) * z) hcauchy
    simp only [mul_zero, mul_sub, mul_add] at h1
    have hI : (1 / (2 * (Real.pi : ℂ) * Complex.I)) * Complex.I = 1 / (2 * (Real.pi : ℂ)) := by
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
    rw [← mul_assoc, hI, ← mul_assoc, hI] at h1
    change I_bot - I_top + I_right - I_left = 0 at h1
    linear_combination h1
  -- Step 3: Bound horizontal sides `I_top` and `I_bot`
  have hhoriz_pt : ∀ s_sign : ℝ, |s_sign| = T → ∀ u ∈ Set.uIoc σ₀ c,
      ‖g ((u : ℂ) + (s_sign : ℂ) * Complex.I)‖ ≤ M * x ^ (2 * ε₁) := by
    intro s_sign hs_abs u hu
    rw [Set.uIoc_of_le hσ₀_lt_c.le] at hu
    have hinv : ‖invRiemannZeta ((u : ℂ) + (s_sign : ℂ) * Complex.I)‖ ≤ M * T ^ ε₁ := by
      simpa [hs_abs] using hM_unif u s_sign hu.1.le (hu.2.trans hc_le2)
        (by rw [hs_abs]; exact hx_gt_t1.le)
    have hpow : ‖(x : ℂ) ^ ((u : ℂ) + (s_sign : ℂ) * Complex.I)‖ ≤ x ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simpa using Real.rpow_le_rpow_of_exponent_le hx_ge1 hu.2
    have hden : T ≤ ‖(u : ℂ) + (s_sign : ℂ) * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((u : ℂ) + (s_sign : ℂ) * Complex.I)
      simpa [hs_abs] using this
    dsimp only [g]
    rw [norm_div, norm_mul]
    calc ‖invRiemannZeta ((u : ℂ) + (s_sign : ℂ) * Complex.I)‖ *
          ‖(x : ℂ) ^ ((u : ℂ) + (s_sign : ℂ) * Complex.I)‖ /
          ‖(u : ℂ) + (s_sign : ℂ) * Complex.I‖
        ≤ (M * T ^ ε₁) * x ^ c / T := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul hinv hpow (norm_nonneg _) (by positivity)) hT_pos hden
      _ = M * x ^ (2 * ε₁) := by
          have hxc : x ^ c = x * x ^ ε₁ := by
            dsimp only [c]; rw [Real.rpow_add hx_pos, Real.rpow_one]
          have hx2 : x ^ (2 * ε₁) = x ^ ε₁ * x ^ ε₁ := by
            rw [show 2 * ε₁ = ε₁ + ε₁ by ring, Real.rpow_add hx_pos]
          rw [show T = x from rfl, hxc, hx2]
          have hx0 : x ≠ 0 := hx_pos.ne'
          field_simp [hx0]
  have hI_top_le : ‖I_top‖ ≤ ((c - σ₀) * M / (2 * Real.pi)) * x ^ (2 * ε₁) := by
    dsimp only [I_top]
    rw [norm_mul, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhoriz_pt T (abs_of_pos hT_pos))
    rw [abs_of_pos (sub_pos.mpr hσ₀_lt_c)] at hint
    calc (2 * Real.pi)⁻¹ * ‖∫ u in σ₀..c, g ((u : ℂ) + (T : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * (M * x ^ (2 * ε₁) * (c - σ₀)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = ((c - σ₀) * M / (2 * Real.pi)) * x ^ (2 * ε₁) := by ring
  have hI_bot_le : ‖I_bot‖ ≤ ((c - σ₀) * M / (2 * Real.pi)) * x ^ (2 * ε₁) := by
    dsimp only [I_bot]
    rw [norm_mul, one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (hhoriz_pt (-T) (by rw [abs_neg, abs_of_pos hT_pos]))
    rw [abs_of_pos (sub_pos.mpr hσ₀_lt_c)] at hint
    calc (2 * Real.pi)⁻¹ * ‖∫ u in σ₀..c, g ((u : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)‖
        ≤ (2 * Real.pi)⁻¹ * (M * x ^ (2 * ε₁) * (c - σ₀)) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
      _ = ((c - σ₀) * M / (2 * Real.pi)) * x ^ (2 * ε₁) := by ring
  -- Step 4: Bound left vertical side `I_left` on `Re s = σ₀`
  have hg_left_cont : Continuous (fun t : ℝ => g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) := by
    have hpath : Continuous (fun t : ℝ => (σ₀ : ℂ) + (t : ℝ) * Complex.I) := by fun_prop
    refine hg_diff.continuousOn.comp_continuous hpath fun t => ?_
    change 1 / 2 < ((σ₀ : ℂ) + (t : ℝ) * Complex.I).re
    simpa using hσ₀_gt
  have hI_left_le : ‖I_left‖ ≤ C_left * x ^ (1 / 2 + 2 * ε₁) := by
    have ht1_pos : 0 < t₁ := by linarith
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := -T) (b := -t₁) (c := t₁)
      (hg_left_cont.intervalIntegrable _ _) (hg_left_cont.intervalIntegrable _ _)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := -T) (b := t₁) (c := T)
      (hg_left_cont.intervalIntegrable _ _) (hg_left_cont.intervalIntegrable _ _)
    have htotal : ∫ t in (-T)..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I) =
        (∫ t in (-T)..(-t₁), g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) +
        (∫ t in (-t₁)..t₁, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) +
        (∫ t in t₁..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) := by
      rw [← hsplit2, ← hsplit1]
    -- Middle segment `[-t₁, t₁]`
    have hmid_seg : ‖∫ t in (-t₁)..t₁, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ ≤
        (2 * t₁ * M_mid' / σ₀) * x ^ σ₀ := by
      have hpt : ∀ t ∈ Set.uIoc (-t₁) t₁,
          ‖g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ ≤ M_mid' * x ^ σ₀ / σ₀ := by
        intro t ht
        rw [Set.uIoc_of_le (by linarith : -t₁ ≤ t₁)] at ht
        have hmem : (σ₀ : ℂ) + (t : ℝ) * Complex.I ∈
            (fun u : ℝ => (σ₀ : ℂ) + u * Complex.I) '' Set.Icc (-t₁) t₁ :=
          ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
        have hinv : ‖invRiemannZeta ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ ≤ M_mid' :=
          (hM_mid _ hmem).trans (le_max_left _ _)
        have hpow : ‖(x : ℂ) ^ ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ = x ^ σ₀ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
        have hden : σ₀ ≤ ‖(σ₀ : ℂ) + (t : ℝ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((σ₀ : ℂ) + (t : ℝ) * Complex.I)
          simpa [abs_of_pos (by linarith : 0 < σ₀)] using this
        dsimp only [g]
        rw [norm_div, norm_mul, hpow]
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hinv (by positivity))
          (by linarith) hden
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [show t₁ - -t₁ = 2 * t₁ by ring, abs_of_pos (by linarith : 0 < 2 * t₁)] at hint
      exact hint.trans_eq (by ring)
    -- Upper tail `[t₁, T]`
    have htail_upper : ‖∫ t in t₁..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ ≤
        (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by
      have hdom : ∀ t ∈ Set.Ioc t₁ T,
          ‖g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ ≤ M * x ^ σ₀ * t ^ (ε₁ - 1) := by
        intro t ht
        have ht_pos : 0 < t := lt_trans ht1_pos ht.1
        have hinv : ‖invRiemannZeta ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ ≤ M * t ^ ε₁ := by
          simpa [abs_of_pos ht_pos] using hM_unif σ₀ t le_rfl (hσ₀_le1.trans (by norm_num))
            (by rw [abs_of_pos ht_pos]; exact ht.1.le)
        have hpow : ‖(x : ℂ) ^ ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ = x ^ σ₀ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
        have hden : t ≤ ‖(σ₀ : ℂ) + (t : ℝ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((σ₀ : ℂ) + (t : ℝ) * Complex.I)
          simpa [abs_of_pos ht_pos] using this
        dsimp only [g]
        rw [norm_div, norm_mul, hpow]
        calc ‖invRiemannZeta ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ * x ^ σ₀ /
              ‖(σ₀ : ℂ) + (t : ℝ) * Complex.I‖
            ≤ (M * t ^ ε₁) * x ^ σ₀ / t :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hinv (by positivity))
                ht_pos hden
          _ = M * x ^ σ₀ * t ^ (ε₁ - 1) := by
              rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring
      have hint_rpow : IntervalIntegrable (fun t : ℝ => M * x ^ σ₀ * t ^ (ε₁ - 1))
          MeasureTheory.volume t₁ T := by
        refine (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε₁ - 1)).const_mul _
      have hint_val : ∫ t in t₁..T, t ^ (ε₁ - 1) = (T ^ ε₁ - t₁ ^ ε₁) / ε₁ := by
        have h := integral_rpow (a := t₁) (b := T) (r := ε₁ - 1)
          (Or.inl (by linarith : -1 < ε₁ - 1))
        simpa [sub_add_cancel] using h
      calc ‖∫ t in t₁..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖
          ≤ ∫ t in t₁..T, M * x ^ σ₀ * t ^ (ε₁ - 1) :=
            intervalIntegral.norm_integral_le_of_norm_le hx_gt_t1.le
              (Filter.Eventually.of_forall hdom) hint_rpow
        _ = M * x ^ σ₀ * ((T ^ ε₁ - t₁ ^ ε₁) / ε₁) := by
            rw [intervalIntegral.integral_const_mul, hint_val]
        _ ≤ M * x ^ σ₀ * (T ^ ε₁ / ε₁) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg ht1_pos.le ε₁]) hε₁.le
        _ = (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by
            have hexp : x ^ σ₀ * x ^ ε₁ = x ^ (1 / 2 + 2 * ε₁) := by
              rw [← Real.rpow_add hx_pos]; congr 1; dsimp only [σ₀]; ring
            calc M * x ^ σ₀ * (T ^ ε₁ / ε₁) = (M / ε₁) * (x ^ σ₀ * x ^ ε₁) := by ring
              _ = (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by rw [hexp]
    -- Lower tail `[-T, -t₁]` via `t ↦ -t`
    have htail_lower : ‖∫ t in (-T)..(-t₁), g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ ≤
        (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by
      have hsub_neg : ∫ t in (-T)..(-t₁), g ((σ₀ : ℂ) + (t : ℝ) * Complex.I) =
          ∫ t in t₁..T, g ((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
        simpa using (intervalIntegral.integral_comp_neg
          (f := fun t : ℝ => g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) (a := t₁) (b := T)).symm
      rw [hsub_neg]
      have hdom : ∀ t ∈ Set.Ioc t₁ T,
          ‖g ((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ ≤ M * x ^ σ₀ * t ^ (ε₁ - 1) := by
        intro t ht
        have ht_pos : 0 < t := lt_trans ht1_pos ht.1
        have hinv : ‖invRiemannZeta ((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ ≤ M * t ^ ε₁ := by
          simpa [abs_neg, abs_of_pos ht_pos] using hM_unif σ₀ (-t) le_rfl
            (hσ₀_le1.trans (by norm_num)) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht.1.le)
        have hpow : ‖(x : ℂ) ^ ((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ = x ^ σ₀ := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
        have hden : t ≤ ‖(σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)
          simpa [abs_neg, abs_of_pos ht_pos] using this
        dsimp only [g]
        rw [norm_div, norm_mul, hpow]
        calc ‖invRiemannZeta ((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖ * x ^ σ₀ /
              ‖(σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I‖
            ≤ (M * t ^ ε₁) * x ^ σ₀ / t :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hinv (by positivity))
                ht_pos hden
          _ = M * x ^ σ₀ * t ^ (ε₁ - 1) := by
              rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring
      have hint_rpow : IntervalIntegrable (fun t : ℝ => M * x ^ σ₀ * t ^ (ε₁ - 1))
          MeasureTheory.volume t₁ T :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < ε₁ - 1)).const_mul _
      have hint_val : ∫ t in t₁..T, t ^ (ε₁ - 1) = (T ^ ε₁ - t₁ ^ ε₁) / ε₁ := by
        have h := integral_rpow (a := t₁) (b := T) (r := ε₁ - 1)
          (Or.inl (by linarith : -1 < ε₁ - 1))
        simpa [sub_add_cancel] using h
      calc ‖∫ t in t₁..T, g ((σ₀ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)‖
          ≤ ∫ t in t₁..T, M * x ^ σ₀ * t ^ (ε₁ - 1) :=
            intervalIntegral.norm_integral_le_of_norm_le hx_gt_t1.le
              (Filter.Eventually.of_forall hdom) hint_rpow
        _ = M * x ^ σ₀ * ((T ^ ε₁ - t₁ ^ ε₁) / ε₁) := by
            rw [intervalIntegral.integral_const_mul, hint_val]
        _ ≤ M * x ^ σ₀ * (T ^ ε₁ / ε₁) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg ht1_pos.le ε₁]) hε₁.le
        _ = (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by
            have hexp : x ^ σ₀ * x ^ ε₁ = x ^ (1 / 2 + 2 * ε₁) := by
              rw [← Real.rpow_add hx_pos]; congr 1; dsimp only [σ₀]; ring
            calc M * x ^ σ₀ * (T ^ ε₁ / ε₁) = (M / ε₁) * (x ^ σ₀ * x ^ ε₁) := by ring
              _ = (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by rw [hexp]
    have hx_sig_le : x ^ σ₀ ≤ x ^ (1 / 2 + 2 * ε₁) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by dsimp only [σ₀]; linarith)
    dsimp only [I_left]
    rw [norm_mul, one_div, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, htotal]
    have htri : ‖(∫ t in (-T)..(-t₁), g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) +
        (∫ t in (-t₁)..t₁, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) +
        (∫ t in t₁..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I))‖ ≤
        (2 * t₁ * M_mid' / σ₀ + 2 * M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by
      calc ‖(∫ t in (-T)..(-t₁), g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) +
            (∫ t in (-t₁)..t₁, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) +
            (∫ t in t₁..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I))‖
          ≤ ‖∫ t in (-T)..(-t₁), g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ +
            ‖∫ t in (-t₁)..t₁, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ +
            ‖∫ t in t₁..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)‖ := by
            linarith [norm_add_le
              ((∫ t in (-T)..(-t₁), g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)) +
                (∫ t in (-t₁)..t₁, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)))
              (∫ t in t₁..T, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I)),
              norm_add_le
                (∫ t in (-T)..(-t₁), g ((σ₀ : ℂ) + (t : ℝ) * Complex.I))
                (∫ t in (-t₁)..t₁, g ((σ₀ : ℂ) + (t : ℝ) * Complex.I))]
        _ ≤ (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) + (2 * t₁ * M_mid' / σ₀) * x ^ σ₀ +
            (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by linarith
        _ ≤ (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) + (2 * t₁ * M_mid' / σ₀) * x ^ (1 / 2 + 2 * ε₁) +
            (M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by
            have : (2 * t₁ * M_mid' / σ₀) * x ^ σ₀ ≤
                (2 * t₁ * M_mid' / σ₀) * x ^ (1 / 2 + 2 * ε₁) :=
              mul_le_mul_of_nonneg_left hx_sig_le (by positivity)
            linarith
        _ = (2 * t₁ * M_mid' / σ₀ + 2 * M / ε₁) * x ^ (1 / 2 + 2 * ε₁) := by ring
    calc (2 * Real.pi)⁻¹ * _
        ≤ (2 * Real.pi)⁻¹ * ((2 * t₁ * M_mid' / σ₀ + 2 * M / ε₁) * x ^ (1 / 2 + 2 * ε₁)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = C_left * x ^ (1 / 2 + 2 * ε₁) := by dsimp only [C_left]; ring
  -- Step 5: Combine Perron error + horizontal sides + left vertical side
  have hnorm_mertens : ‖mertens N‖ = ‖(mertens N : ℂ)‖ := by rw [Complex.norm_real]
  have hx_2eps_le : x ^ (2 * ε₁) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hx_half_le : x ^ (1 / 2 + 2 * ε₁) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hx_pow_N : x ^ (1 / 2 + ε) ≤ 2 ^ (1 / 2 + ε) * (N : ℝ) ^ (1 / 2 + ε) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg N)]
    exact Real.rpow_le_rpow hx_pos.le hx_le_2N (by positivity)
  have hC_perron_nonneg : 0 ≤ C_perron := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [C_perron]; positivity
  have hC_horiz_nonneg : 0 ≤ C_horiz := by dsimp only [C_horiz]; positivity
  have hC_left_nonneg : 0 ≤ C_left := by dsimp only [C_left]; positivity
  rw [hnorm_mertens, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
  have htri_all : ‖(mertens N : ℂ)‖ ≤
      ‖(mertens N : ℂ) - I_right‖ + ‖I_left‖ + ‖I_top‖ + ‖I_bot‖ := by
    have h1 : (mertens N : ℂ) = ((mertens N : ℂ) - I_right) + I_left + I_top - I_bot := by
      rw [hshift]; ring
    conv_lhs => rw [h1]
    linarith [norm_sub_le (((mertens N : ℂ) - I_right) + I_left + I_top) I_bot,
      norm_add_le (((mertens N : ℂ) - I_right) + I_left) I_top,
      norm_add_le ((mertens N : ℂ) - I_right) I_left]
  have hhoriz_sum : ‖I_top‖ + ‖I_bot‖ ≤ C_horiz * x ^ (2 * ε₁) := by
    have : ((c - σ₀) * M / (2 * Real.pi)) * x ^ (2 * ε₁) +
        ((c - σ₀) * M / (2 * Real.pi)) * x ^ (2 * ε₁) = C_horiz * x ^ (2 * ε₁) := by
      dsimp only [C_horiz]; ring
    linarith
  calc ‖(mertens N : ℂ)‖
      ≤ C_perron * x ^ (2 * ε₁) + C_left * x ^ (1 / 2 + 2 * ε₁) + C_horiz * x ^ (2 * ε₁) := by
        linarith
    _ ≤ C_perron * x ^ (1 / 2 + ε) + C_left * x ^ (1 / 2 + ε) + C_horiz * x ^ (1 / 2 + ε) := by
        have h1 := mul_le_mul_of_nonneg_left hx_2eps_le hC_perron_nonneg
        have h2 := mul_le_mul_of_nonneg_left hx_half_le hC_left_nonneg
        have h3 := mul_le_mul_of_nonneg_left hx_2eps_le hC_horiz_nonneg
        linarith
    _ = (C_perron + C_horiz + C_left) * x ^ (1 / 2 + ε) := by ring
    _ ≤ (C_perron + C_horiz + C_left) * (2 ^ (1 / 2 + ε) * (N : ℝ) ^ (1 / 2 + ε)) :=
        mul_le_mul_of_nonneg_left hx_pow_N (by positivity)
    _ = C_tot * (N : ℝ) ^ (1 / 2 + ε) := by dsimp only [C_tot]; ring

/-- **Franel–Landau theorem.** For a natural number $N$, let
$F_N(0) < F_N(1) < \dots < F_N(L_N - 1)$ be the terms of the Farey sequence of order $N$, and for
$k < L_N$ let $\delta_{N,k} = F_N(k) - k/(L_N - 1)$. The Riemann hypothesis holds if and only if
for every real $\varepsilon > 0$,
$\sum_{k=0}^{L_N - 1} \delta_{N,k}^2 = O(N^{-1+\varepsilon})$ as $N \to \infty$.

As of 7 December 2026, this equivalence is not proved here. Its left side, Mathlib's
`RiemannHypothesis`, has a Lean proof outside this library (the theorem `riemannHypothesis` of
Levent Alpöge's Lean library of 20 November 2026, mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026), with Lean 4.33.1 and Mathlib
commit 0df444a360eaa60ab8c11dca51a86af692955474; its source archive `lean.tar.gz` has sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, as A. Sutherland's verification
record (https://math.mit.edu/~drew/grh/, last updated 27 November 2026) gives it; its statement is
certified in the joint statement of the Lean FRO and the Mathlib Initiative of 21 November 2026,
`posts/riemann_hypothesis.md` of https://github.com/leanprover-community/blog at commit
d01066fd27759b7abae93e1b137090f3b5996a0f, where `comparator` and `con-leche --compare` both confirm
"that the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann
Hypothesis"; these checks are reported by those sources and were not run here).

Source: https://en.wikipedia.org/wiki/Farey_sequence; L. Alpöge, Lean library of 20 November 2026,
`src/Main.lean`, theorem `riemannHypothesis`, as mirrored on branch `original` of
https://github.com/leanprover-community/riemann-hypothesis at commit
40e56bab026552e089d7afcfeff08d2defb9c005 (read on 7 December 2026); A. Sutherland (MIT), RH Lean
proof: verification files, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026),
Source archive row; Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis,
joint statement, 21 November 2026 (byline as revised on 23 November 2026),
https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
-/
theorem franel_landau :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun N : ℕ => ∑ k : Fin (Farey.fareySeq N).length,
          ((((Farey.fareySeq N).get k : ℚ) : ℝ) -
            ((k : ℕ) : ℝ) / (((Farey.fareySeq N).length - 1 : ℕ) : ℝ)) ^ 2)
            =O[Filter.atTop]
        (fun N : ℕ => (N : ℝ) ^ (-1 + ε)) :=
  ⟨fun hRH => farey_discrepancy_isBigO_of_mertens (mertens_isBigO_of_riemannHypothesis hRH),
    fun hF => riemannHypothesis_of_mertens_isBigO (mertens_isBigO_of_farey_discrepancy hF)⟩

end

end MetaMathlibExt
