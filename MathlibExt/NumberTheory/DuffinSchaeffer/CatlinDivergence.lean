/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/NumberTheory/DuffinSchaefferConjecture.lean` (leanprover/lean-eval),
problem `annals_duffin_schaeffer_conjecture` at commit 38361be884302c7edce1908c4aef8296eb2cb27e.
Copyright 2026 Lean FRO, LLC.
Authors: Katerina Hristova, Kevin Buzzard
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The statement of Theorem 2(b) in `theorem_2_b_of_theorem1` is adapted from this source.
The proof is new.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Basic

/-!
# The divergent case of Catlin's conjecture from Koukoulopoulos–Maynard Theorem 1

Koukoulopoulos and Maynard deduce Theorem 2(b), Catlin's conjecture in the divergent case, from
their Theorem 1, following P. A. Catlin (D. Koukoulopoulos and J. Maynard, *On the
Duffin–Schaeffer conjecture*, Ann. of Math. 192 (2020), 251–307, Section 2). If
$\psi(q) \ge 1/2$ for infinitely many $q$, then $\mathcal{K}(\psi) = [0, 1]$. Otherwise
$\psi(n)/n \to 0$, so for each $q$ the supremum of $\psi(n)/n$ over the multiples $n$ of $q$ is
attained, at $n = m(q)$ say, and Theorem 1 applies to $\xi(q) = q\psi(m(q))/m(q)$, whose series
$\sum_q \xi(q)\varphi(q)/q$ is $\sum_q \psi^*(q)$. Each solution $|\alpha - b/d| \le \xi(d)/d$
with $\gcd(b, d) = 1$ and $b \le d$ gives the solution $(b\,m(d)/d,\ m(d))$ for $\psi$, distinct
reduced fractions giving distinct pairs, and only finitely many solutions have $b > d$; so
$\mathcal{A}(\xi) \subseteq \mathcal{K}(\psi)$.

## Main results

* `measurableSet_𝒦`: $\mathcal{K}(\psi)$ is a Borel set.
* `theorem_2_b_of_theorem1`: `Theorem1Statement` implies Theorem 2(b).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture

open NNReal ENNReal MeasureTheory Set
open scoped Nat

/-- **$\mathcal{K}(\psi)$ is a Borel set.** For every function $\psi$ from the positive integers
to the nonnegative reals, the set $\mathcal{K}(\psi)$ of real numbers $\alpha \in [0, 1]$ for
which $|\alpha - a/q| \le \psi(q)/q$ has infinitely many solutions $(a, q)$ with $a$ a natural
number, $q$ a positive integer and $a \le q$ is measurable. -/
theorem measurableSet_𝒦 (ψ : ℕ+ → ℝ≥0) : MeasurableSet (𝒦 ψ) := by
  classical
  let ball (p : ℕ × ℕ+) := Metric.closedBall (p.1 / (p.2 : ℝ)) (ψ p.2 / (p.2 : ℝ))
  have h : 𝒦 ψ = Icc 0 1 ∩ ⋂ F : Finset (ℕ × ℕ+),
      ⋃ p : {p : ℕ × ℕ+ // p ∉ F ∧ p.1 ≤ p.2}, ball p := by
    ext x
    simp only [𝒦, mem_ofPred, mem_inter_iff, mem_iInter, mem_iUnion, and_congr_right_iff]
    intro _
    constructor
    · intro hx F
      obtain ⟨⟨a, q⟩, ⟨ha, hax⟩, hF⟩ := hx.exists_notMem_finset F
      exact ⟨⟨(a, q), hF, ha⟩, hax⟩
    · intro hx hfin
      obtain ⟨p, hp⟩ := hx hfin.toFinset
      exact p.2.1 (hfin.mem_toFinset.mpr ⟨p.2.2, hp⟩)
  rw [h]
  exact measurableSet_Icc.inter <| .iInter fun _ ↦
    .iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet

-- If `ψ q ≥ 1/2` infinitely often, every point of `[0, 1]` is within `1/(2q)` of some `a/q`.
private theorem Icc_subset_𝒦 {ψ : ℕ+ → ℝ≥0} (hA : {q : ℕ+ | 1 / 2 ≤ ψ q}.Infinite) :
    Icc 0 1 ⊆ 𝒦 ψ := by
  intro α hα
  refine ⟨hα, fun hfin ↦ hA ((hfin.image Prod.snd).subset fun q hq ↦ ?_)⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast q.pos
  have hψq : (1 / 2 : ℝ) ≤ ψ q := by exact_mod_cast hq
  have h0 : 0 ≤ α * q + 1 / 2 := by nlinarith [hα.1]
  have h1 : (⌊α * q + 1 / 2⌋₊ : ℝ) ≤ α * q + 1 / 2 := Nat.floor_le h0
  have h2 : α * q + 1 / 2 < ⌊α * q + 1 / 2⌋₊ + 1 := Nat.lt_floor_add_one _
  have haq : ⌊α * q + 1 / 2⌋₊ ≤ (q : ℕ) := by
    have : (⌊α * q + 1 / 2⌋₊ : ℝ) < (q : ℕ) + 1 := by nlinarith [hα.2]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  refine ⟨(⌊α * q + 1 / 2⌋₊, q), ⟨haq, ?_⟩, rfl⟩
  change |α - _ / _| ≤ _ / _
  rw [show α - (⌊α * q + 1 / 2⌋₊ : ℝ) / q = (α * q - ⌊α * q + 1 / 2⌋₊) / q by field_simp,
    abs_div, abs_of_pos hq0]
  gcongr
  exact abs_le.mpr ⟨by linarith, by linarith⟩

-- A function whose superlevel sets are finite attains its supremum on the multiples of `d`.
private theorem exists_max_of_finite {f : ℕ+ → ℝ≥0}
    (hf : ∀ ε : ℝ≥0, 0 < ε → {n | ε ≤ f n}.Finite) (d : ℕ+) :
    ∃ m : ℕ+, d ∣ m ∧ ∀ n, d ∣ n → f n ≤ f m := by
  by_cases h0 : ∀ n, d ∣ n → f n = 0
  · exact ⟨d, dvd_refl d, fun n hn ↦ by simp [h0 n hn]⟩
  push Not at h0
  obtain ⟨n₁, hn₁, hpos⟩ := h0
  have hfin : {n | d ∣ n ∧ f n₁ ≤ f n}.Finite :=
    (hf (f n₁) (pos_iff_ne_zero.mpr hpos)).subset fun n hn ↦ hn.2
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ f hfin ⟨n₁, hn₁, le_rfl⟩
  refine ⟨m, hm.1, fun n hn ↦ ?_⟩
  by_cases h : f n₁ ≤ f n
  · exact hmax n ⟨hn, h⟩
  · exact (not_le.mp h).le.trans (hmax n₁ ⟨hn₁, le_rfl⟩)

-- Reduced fractions with equal values have equal numerators and denominators.
private theorem eq_of_div_eq {b b' : ℕ} {d d' : ℕ+} (h : Nat.Coprime b d)
    (h' : Nat.Coprime b' d') (he : (b : ℝ) / d = b' / d') : b = b' ∧ d = d' := by
  have hd : (0 : ℝ) < d := by exact_mod_cast d.pos
  have hd' : (0 : ℝ) < d' := by exact_mod_cast d'.pos
  rw [div_eq_div_iff hd.ne' hd'.ne'] at he
  have hn : b * (d' : ℕ) = b' * d := by exact_mod_cast he
  have h1 : (d : ℕ) ∣ d' :=
    h.symm.dvd_of_dvd_mul_left ⟨b', by linarith [hn]⟩
  have h2 : (d' : ℕ) ∣ d :=
    h'.symm.dvd_of_dvd_mul_left ⟨b, by linarith [hn]⟩
  have hdd : d = d' := PNat.coe_injective (Nat.dvd_antisymm h1 h2)
  subst hdd
  exact ⟨Nat.eq_of_mul_eq_mul_right d.pos hn, rfl⟩

-- Catlin's reduction when `ψ q < 1/2` for all large `q`.
private theorem exists_𝒜_subset_𝒦 {ψ : ℕ+ → ℝ≥0} (hB : {q : ℕ+ | 1 / 2 ≤ ψ q}.Finite) :
    ∃ ξ : ℕ+ → ℝ≥0, (∀ q, ((ξ q * φ q / q : ℝ≥0) : ℝ≥0∞) = ψ_star ψ q) ∧ 𝒜 ξ ⊆ 𝒦 ψ := by
  obtain ⟨M, hM⟩ := hB.bddAbove
  have hsmall : ∀ q : ℕ+, M < q → ψ q < 1 / 2 := fun q hq ↦ by
    by_contra h
    exact absurd (hM (not_lt.mp h)) (not_le.mpr hq)
  have hf : ∀ ε : ℝ≥0, 0 < ε → {n : ℕ+ | ε ≤ ψ n / n}.Finite := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / 2 / ε)
    refine ((Set.finite_Iic (max (M : ℕ) N)).preimage PNat.coe_injective.injOn).subset
      fun n hn ↦ ?_
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic] at hn ⊢
    by_contra hlt
    push Not at hlt
    have h1 : M < n := (lt_of_le_of_lt (le_max_left (M : ℕ) N) hlt :)
    have h2 : (N : ℝ≥0) < n := by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hlt
    have hn0 : (0 : ℝ≥0) < n := by exact_mod_cast n.pos
    rw [le_div_iff₀ hn0] at hn
    rw [div_lt_iff₀ hε] at hN
    have : 1 / 2 < ε * n := by
      calc 1 / 2 < N * ε := hN
        _ ≤ n * ε := by gcongr
        _ = ε * n := mul_comm _ _
    exact absurd (hn.trans_lt (hsmall n h1)) (not_lt.mpr this.le)
  choose m hm hmax using fun d ↦ exists_max_of_finite hf d
  have hdm : ∀ d, d ≤ m d := fun d ↦ PNat.le_of_dvd (hm d)
  set ξ : ℕ+ → ℝ≥0 := fun d ↦ d * (ψ (m d) / m d) with hξ
  have hξψ : ∀ d, ξ d ≤ ψ (m d) := by
    intro d
    have hm0 : (m d : ℝ≥0) ≠ 0 := by exact_mod_cast (m d).ne_zero
    calc ξ d ≤ (m d : ℝ≥0) * (ψ (m d) / m d) := by
          simp only [hξ]
          gcongr
          exact_mod_cast hdm d
      _ = ψ (m d) := by field_simp
  refine ⟨ξ, fun q ↦ ?_, ?_⟩
  · have hsup : sSup {r : ℝ≥0∞ | ∃ n : ℕ+, q ∣ n ∧ r = ψ n / n} =
        ((ψ (m q) / m q : ℝ≥0) : ℝ≥0∞) := by
      apply IsGreatest.csSup_eq
      refine ⟨⟨m q, hm q, ?_⟩, ?_⟩
      · rw [ENNReal.coe_div (by exact_mod_cast (m q).ne_zero)]
        simp
      · rintro r ⟨n, hn, rfl⟩
        rw [show ((ψ n : ℝ≥0∞) / n) = ((ψ n / n : ℝ≥0) : ℝ≥0∞) by
          rw [ENNReal.coe_div (by exact_mod_cast n.ne_zero)]; simp]
        exact_mod_cast hmax q n hn
    rw [ψ_star, hsup, ← ENNReal.coe_natCast, ← ENNReal.coe_mul]
    congr 1
    have hq0 : (q : ℝ≥0) ≠ 0 := by exact_mod_cast q.ne_zero
    simp only [hξ]
    field_simp
  rintro α ⟨hα, hinf⟩
  refine ⟨hα, ?_⟩
  let P := {(b, d) : ℕ × ℕ+ | Nat.Coprime b d ∧ inequality_1_7 ξ α b d}
  let bad : Set (ℕ × ℕ+) :=
    ⋃ d ∈ {d : ℕ+ | d ≤ M}, {p | p.2 = d ∧ p.1 ≤ ⌊(d : ℝ) + ξ d⌋₊}
  have hD : {d : ℕ+ | d ≤ M}.Finite :=
    ((Set.finite_Iic (M : ℕ)).preimage PNat.coe_injective.injOn).subset fun _ hd ↦ hd
  have hbad : bad.Finite := hD.biUnion fun d _ ↦
    ((finite_Iic ⌊(d : ℝ) + ξ d⌋₊).prod (finite_singleton d)).subset fun p hp ↦ ⟨hp.2, hp.1⟩
  have hb : ∀ b d, (b, d) ∈ P → (b : ℝ) ≤ d + ξ d := by
    rintro b d ⟨-, hineq⟩
    have hd0 : (0 : ℝ) < d := by exact_mod_cast d.pos
    have h1 : (b : ℝ) / d ≤ 1 + ξ d / d := by
      have := neg_abs_le (α - b / d)
      unfold inequality_1_7 at hineq
      linarith [hα.2]
    calc (b : ℝ) = (b / d) * d := by field_simp
      _ ≤ (1 + ξ d / d) * d := by gcongr
      _ = d + ξ d := by field_simp
  have hgood : ∀ b d, (b, d) ∈ P \ bad → b ≤ (d : ℕ) := by
    rintro b d ⟨hp, hnot⟩
    have hMd : M < d := by
      by_contra hle
      push Not at hle
      exact hnot (mem_iUnion₂.mpr ⟨d, hle, rfl, Nat.le_floor (hb b d hp)⟩)
    have hξd : (ξ d : ℝ) < 1 := by
      have h1 := (hξψ d).trans_lt (hsmall _ (hMd.trans_le (hdm d)))
      have h2 : ξ d < 1 := h1.trans (by norm_num)
      exact_mod_cast h2
    have : (b : ℝ) < (d : ℕ) + 1 := by linarith [hb b d hp]
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hfrac : ∀ (b : ℕ) (d : ℕ+),
      ((b * ((m d : ℕ) / d) : ℕ) : ℝ) / (m d : ℕ) = b / d := by
    intro b d
    have hk := Nat.mul_div_cancel' (PNat.dvd_iff.mp (hm d))
    have hkpos : 0 < (m d : ℕ) / d := Nat.div_pos (hdm d) d.pos
    set k := (m d : ℕ) / d
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
    rw [← hk]
    push_cast
    field_simp
  refine Set.infinite_of_injOn_mapsTo
    (f := fun p : ℕ × ℕ+ ↦ (p.1 * ((m p.2 : ℕ) / p.2), m p.2)) ?_ ?_ (hinf.sdiff hbad)
  · rintro ⟨b, d⟩ ⟨⟨hcop, -⟩, -⟩ ⟨b', d'⟩ ⟨⟨hcop', -⟩, -⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    obtain ⟨rfl, rfl⟩ := eq_of_div_eq hcop hcop' (by rw [← hfrac b d, ← hfrac b' d', h1, h2])
    rfl
  · rintro ⟨b, d⟩ hp
    have hbd := hgood b d hp
    obtain ⟨⟨-, hineq⟩, -⟩ := hp
    refine ⟨?_, ?_⟩
    · calc b * ((m d : ℕ) / d) ≤ d * ((m d : ℕ) / d) := Nat.mul_le_mul_right _ hbd
        _ = m d := Nat.mul_div_cancel' (PNat.dvd_iff.mp (hm d))
    · change |α - ((b * ((m d : ℕ) / d) : ℕ) : ℝ) / (m d : ℕ)| ≤ ψ (m d) / (m d : ℕ)
      rw [hfrac]
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast d.ne_zero
      have hm0 : ((m d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (m d).ne_zero
      have : (ξ d : ℝ) / d = ψ (m d) / (m d : ℕ) := by
        simp only [hξ]
        push_cast
        field_simp
      unfold inequality_1_7 at hineq
      rwa [this] at hineq

/-- **Koukoulopoulos–Maynard Theorem 2(b) (Catlin's conjecture, divergent case) from Theorem 1.**
Assume `Theorem1Statement`: for every function $\psi$ from the positive integers to the
nonnegative reals such that $\sum_{q \ge 1} \psi(q)\varphi(q)/q$ diverges, the set
$\mathcal{A}(\psi)$ is a Borel set of Lebesgue measure $1$. Let $\psi$ be a function from the
positive integers to the nonnegative reals and
$\psi^*(q) = \varphi(q) \cdot \sup \{\psi(n)/n : n \text{ a positive integer with } q \mid n\}$,
the supremum taken in $[0, \infty]$. If $\sum_{q \ge 1} \psi^*(q) = \infty$, then the set
$\mathcal{K}(\psi)$ of real numbers $\alpha \in [0, 1]$ for which $|\alpha - a/q| \le \psi(q)/q$
has infinitely many solutions with $a$ a natural number and $q$ a positive integer such that
$a \le q$ is a Borel set of Lebesgue measure $1$.

Source: D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192
(2020), 251–307, Section 2, after P. A. Catlin. -/
theorem theorem_2_b_of_theorem1 (h : Theorem1Statement) (ψ : ℕ+ → ℝ≥0)
    (hψ : ∑' q, ψ_star ψ q = ∞) : MeasurableSet (𝒦 ψ) ∧ volume (𝒦 ψ) = 1 := by
  refine ⟨measurableSet_𝒦 ψ, le_antisymm ?_ ?_⟩
  · calc volume (𝒦 ψ) ≤ volume (Icc (0 : ℝ) 1) := measure_mono fun x hx ↦ hx.1
      _ = 1 := by simp
  by_cases hA : {q : ℕ+ | 1 / 2 ≤ ψ q}.Infinite
  · calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp
      _ ≤ volume (𝒦 ψ) := measure_mono (Icc_subset_𝒦 hA)
  · obtain ⟨ξ, hξ, hsub⟩ := exists_𝒜_subset_𝒦 (Set.not_infinite.mp hA)
    have hdiv : ¬ Summable fun q ↦ (ξ q * φ q) / q := by
      intro hs
      have := ENNReal.tsum_coe_ne_top_iff_summable.mpr hs
      simp only [hξ] at this
      exact this hψ
    rw [← (h ξ hdiv).2]
    exact measure_mono hsub

end MathlibExt.NumberTheory.DuffinSchaefferConjectureWanted.DuffinSchaefferConjecture
