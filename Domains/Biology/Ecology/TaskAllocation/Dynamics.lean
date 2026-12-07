/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.TaskAllocation.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Basic dynamics of the response threshold colony model

For positive parameters, `s > 1` and mortalities `μ₁ ≤ μ i ≤ μₘ`, let `N₁⁻ < N₁⁺` and
`Nₘ⁻ < Nₘ⁺` be the positive roots of `f(·, μ₁)` and `f(·, μₘ)`, where
`f(N, μ) = μ (b + N^s) - r N^(s-1)` (`ResponseThresholdColony.exists_alleeRoots`). Kang and
Theraulaz show that a colony larger than `Nₘ⁻` stays in the state space, stays bounded, and ends up
with between `Nₘ⁺` and `N₁⁺` workers and with each demand `D i` at least `γ i / α i`, while a colony
smaller than `N₁⁻` dies out; at an equilibrium with workers, `D i = γ i / (α i x i)` and the
recruitment balances the allocation-weighted mortality.

## Main results

* `ResponseThresholdColony.basic_dynamics`: the theorem.

## Implementation notes

Solutions are main's forward solutions, `MathlibExt.Analysis.ODE.IsForwardSolution`, of
`ResponseThresholdColony.colonyField` on `ℝ × (ι → ℝ) × (ι → ℝ)`, started in the state space
(`stateSpace`: `N ≥ 0`, `x` in the simplex, `D ≥ 0`) with not all demands
`0`, where the field is defined. The proof follows the source, with complete arguments where the
source's are not.

* **Invariance.** `N`, the demands and the proportions keep their signs by first-exit arguments:
  each of them satisfies `y' = g y + h` with `h ≥ 0` and `g` bounded on compact intervals, and the
  sum of the proportions satisfies `(∑ x - 1)' = -c (∑ x - 1)`.
* **Colony size.** Since `μ₁ ≤ ∑ μ j x j ≤ μₘ`, `N' ≤ -N f(N, μ₁) / (b + N^s)` and
  `N' ≥ -N f(N, μₘ) / (b + N^s)`: `N` decreases above `N₁⁺` and increases between `Nₘ⁻` and
  `Nₘ⁺`, at a rate bounded away from `0` on compact ranges, which gives the bounds on its lower and
  upper limits and its decay to `0` below `N₁⁻`. (The source's `N' ≤ N (r N^(s-1) / (b + N^s) - μₘ)`
  has the inequality the wrong way round; the bound with `μ₁` is the one that holds.)
* **Demands.** `D i' ≥ N (γ i - α i D i)` gives the lower limit. For boundedness, which the source
  derives from a lower bound that tends to `0`, write `p i = (D i / θ i) / Σ` for the relative
  stimulus; once `N` is in a compact range of `(0, ∞)`,
  `x i' ≥ φ₀ p i - K x i` and `L i = D i (1 - c x i)` satisfies `L i' ≤ N₁ γ i - c φ₀ p i D i` for a
  small `c > 0`. At a largest `L i / θ i`, `p i ≥ (1 - c) / m`, so the largest `L i / θ i` cannot
  cross a high enough level.

`ResponseThresholdColony.Positive` (all parameters positive) and `stateSpace` are undocumented
parts of the statement. Supporting public lemmas: `ResponseThresholdColony.sum_colonyField_x` and
`ResponseThresholdColony.equilibrium_relations`.

## References

* Y. Kang and G. Theraulaz, *Dynamical models of task organization in social insect colonies*,
  Bull. Math. Biol. 78 (2016) 879–915, <https://doi.org/10.1007/s11538-016-0165-1>; numbering of
  arXiv:1511.04769v1 (the version read): Section 3, Theorem 3.1 and Lemma 3.2.
-/

@[expose] public section

open Set Filter Topology Real MathlibExt.Analysis.ODE

namespace Domains.Biology.Ecology.TaskAllocation

/-! ### Comparison lemmas -/

namespace Comparison

-- A function with nonnegative derivative on the interior of `[a, b]`, continuous on `[a, b]`,
-- does not decrease there.
private theorem le_of_deriv_nonneg {y y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t) (h : ∀ t ∈ Ioo a b, 0 ≤ y' t) : y a ≤ y b :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
      exact h t ht) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

-- `y' = g y + h` with `h ≥ 0` and `g` bounded above where `y < 0`: `y` stays nonnegative.
private theorem nonneg_of_hasDerivAt {y g h : ℝ → ℝ} {a T K : ℝ} (haT : a ≤ T)
    (hd : ∀ t ∈ Icc a T, HasDerivAt y (g t * y t + h t) t)
    (hh : ∀ t ∈ Icc a T, y t < 0 → 0 ≤ h t) (hg : ∀ t ∈ Icc a T, y t < 0 → g t ≤ K)
    (hy0 : 0 ≤ y a) : 0 ≤ y T := by
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn y (Icc a T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  set S := {t ∈ Icc a T | 0 ≤ y t}
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, haT⟩, hy0⟩
  have hSbdd : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
  set σ := sSup S
  have hσS : σ ∈ S := hSc.csSup_mem hSne hSbdd
  have hσT : σ < T := lt_of_le_of_ne hσS.1.2 (fun h => by rw [← h] at hneg; linarith [hσS.2])
  have hneg' : ∀ t ∈ Ioc σ T, y t < 0 := fun t ht => by
    by_contra h
    push Not at h
    exact absurd (le_csSup hSbdd ⟨⟨hσS.1.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  -- `w = y e^{-K t}` does not decrease on `[σ, T]`
  have hw := le_of_deriv_nonneg (y := fun t => y t * exp (-(K * t)))
    (y' := fun t => (g t * y t + h t) * exp (-(K * t)) + y t * (exp (-(K * t)) * (-K)))
    hσT.le (fun t ht => by
      have hd' := hd t ⟨hσS.1.1.trans ht.1, ht.2⟩
      have he : HasDerivAt (fun t => exp (-(K * t))) (exp (-(K * t)) * (-K)) t := by
        have := ((hasDerivAt_id t).const_mul K).neg.exp
        simpa using this
      exact hd'.mul he)
    (fun t ht => by
      have hy := hneg' t ⟨ht.1, ht.2.le⟩
      have ht' : t ∈ Icc a T := ⟨hσS.1.1.trans ht.1.le, ht.2.le⟩
      have h1 := hh t ht' hy
      have h2 := hg t ht' hy
      have he := exp_pos (-(K * t))
      have : 0 ≤ (g t - K) * y t + h t := by nlinarith
      nlinarith)
  have := hσS.2
  have h1 : 0 ≤ y σ * exp (-(K * σ)) := mul_nonneg this (exp_pos _).le
  have h2 : y T * exp (-(K * T)) < 0 := mul_neg_of_neg_of_pos hneg (exp_pos _)
  linarith

-- `y' = g y + h` with `h ≥ 0` and `g` bounded below where `y > 0`: `y` stays positive.
private theorem pos_of_hasDerivAt {y g h : ℝ → ℝ} {a T K : ℝ} (haT : a ≤ T)
    (hd : ∀ t ∈ Icc a T, HasDerivAt y (g t * y t + h t) t)
    (hh : ∀ t ∈ Icc a T, 0 < y t → 0 ≤ h t) (hg : ∀ t ∈ Icc a T, 0 < y t → -K ≤ g t)
    (hy0 : 0 < y a) : 0 < y T := by
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn y (Icc a T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  set S := {t ∈ Icc a T | y t ≤ 0}
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨T, ⟨haT, le_rfl⟩, hneg⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set τ := sInf S
  have hτS : τ ∈ S := hSc.csInf_mem hSne hSbdd
  have haτ : a < τ := lt_of_le_of_ne hτS.1.1 (fun h => by rw [← h] at hτS; linarith [hτS.2])
  have hpos : ∀ t ∈ Ico a τ, 0 < y t := fun t ht => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hτS.1.2⟩, h⟩) (not_le.2 ht.2)
  have hw := le_of_deriv_nonneg (y := fun t => y t * exp (K * t))
    (y' := fun t => (g t * y t + h t) * exp (K * t) + y t * (exp (K * t) * K))
    haτ.le (fun t ht => by
      have hd' := hd t ⟨ht.1, ht.2.trans hτS.1.2⟩
      have he : HasDerivAt (fun t => exp (K * t)) (exp (K * t) * K) t := by
        have := ((hasDerivAt_id t).const_mul K).exp
        simpa using this
      exact hd'.mul he)
    (fun t ht => by
      have hy := hpos t ⟨ht.1.le, ht.2⟩
      have ht' : t ∈ Icc a T := ⟨ht.1.le, ht.2.le.trans hτS.1.2⟩
      have h1 := hh t ht' hy
      have h2 := hg t ht' hy
      have he := exp_pos (K * t)
      have : 0 ≤ (g t + K) * y t + h t := by nlinarith
      nlinarith)
  have h1 : 0 < y a * exp (K * a) := mul_pos hy0 (exp_pos _)
  have h2 : y τ * exp (K * τ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hτS.2 (exp_pos _).le
  linarith

-- `u' = -c u` with `c` bounded below: `u` stays `0` once it is `0`.
private theorem eq_zero_of_hasDerivAt {u c : ℝ → ℝ} {a T K : ℝ} (haT : a ≤ T)
    (hd : ∀ t ∈ Icc a T, HasDerivAt u (-(c t * u t)) t) (hc : ∀ t ∈ Icc a T, -K ≤ c t)
    (hu0 : u a = 0) : u T = 0 := by
  have hw := le_of_deriv_nonneg (y := fun t => -(u t * u t * exp (-(2 * K * t))))
    (y' := fun t => -((-(c t * u t) * u t + u t * -(c t * u t)) * exp (-(2 * K * t)) +
      u t * u t * (exp (-(2 * K * t)) * (-(2 * K)))))
    haT (fun t ht => by
      have hd' := hd t ht
      have he : HasDerivAt (fun t => exp (-(2 * K * t))) (exp (-(2 * K * t)) * (-(2 * K))) t := by
        have := ((hasDerivAt_id t).const_mul (2 * K)).neg.exp
        simpa using this
      exact ((hd'.mul hd').mul he).neg)
    (fun t ht => by
      have h1 := hc t (Ioo_subset_Icc_self ht)
      have he := exp_pos (-(2 * K * t))
      have : 0 ≤ (c t + K) * (u t * u t) := mul_nonneg (by linarith) (mul_self_nonneg _)
      nlinarith)
  rw [hu0] at hw
  have hsq : u T * u T * exp (-(2 * K * T)) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_left hsq (exp_pos _)
  exact mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _))

-- A barrier from below: if `y' > 0` wherever `a < y < m` on `[t₀, T]`, and `y t₀ ≥ m > a`,
-- then `y T ≥ m`.
private theorem ge_of_deriv_pos {y y' : ℝ → ℝ} {t₀ T a m : ℝ} (hT : t₀ ≤ T) (ham : a < m)
    (hd : ∀ t ∈ Icc t₀ T, HasDerivAt y (y' t) t)
    (hpos : ∀ t ∈ Icc t₀ T, a < y t → y t < m → 0 < y' t) (hy0 : m ≤ y t₀) : m ≤ y T := by
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn y (Icc t₀ T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  set S := {t ∈ Icc t₀ T | m ≤ y t}
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t₀, ⟨le_rfl, hT⟩, hy0⟩
  have hSbdd : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
  set σ := sSup S
  have hσS : σ ∈ S := hSc.csSup_mem hSne hSbdd
  have hσT : σ < T := lt_of_le_of_ne hσS.1.2 (fun h => by rw [← h] at hlt; linarith [hσS.2])
  have hbelow : ∀ t ∈ Ioc σ T, y t < m := fun t ht => by
    by_contra h
    push Not at h
    exact absurd (le_csSup hSbdd ⟨⟨hσS.1.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  -- near `σ`, `y > a`
  have hcσ : ContinuousAt y σ := (hd σ hσS.1).continuousAt
  have hev : ∀ᶠ t in 𝓝 σ, a < y t := hcσ.eventually (lt_mem_nhds (ham.trans_le hσS.2))
  obtain ⟨η, hη, hηball⟩ := Metric.eventually_nhds_iff.1 hev
  set t₁ := min (σ + η / 2) T
  have hσt₁ : σ < t₁ := lt_min (by linarith) hσT
  have ht₁T : t₁ ≤ T := min_le_right _ _
  have hmono := le_of_deriv_nonneg (y := y) (y' := y') hσt₁.le
    (fun t ht => hd t ⟨hσS.1.1.trans ht.1, ht.2.trans ht₁T⟩)
    (fun t ht => by
      have hya : a < y t := hηball (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2, min_le_left (σ + η / 2) T])
      exact (hpos t ⟨hσS.1.1.trans ht.1.le, ht.2.le.trans ht₁T⟩ hya
        (hbelow t ⟨ht.1, ht.2.le.trans ht₁T⟩)).le)
  linarith [hbelow t₁ ⟨hσt₁, ht₁T⟩, hσS.2]

-- A barrier from above: if `y' < 0` wherever `M < y < A` on `[t₀, T]`, and `y t₀ ≤ M < A`,
-- then `y T ≤ M`.
private theorem le_of_deriv_neg {y y' : ℝ → ℝ} {t₀ T M A : ℝ} (hT : t₀ ≤ T) (hMA : M < A)
    (hd : ∀ t ∈ Icc t₀ T, HasDerivAt y (y' t) t)
    (hneg : ∀ t ∈ Icc t₀ T, M < y t → y t < A → y' t < 0) (hy0 : y t₀ ≤ M) : y T ≤ M := by
  have := ge_of_deriv_pos (y := fun t => -y t) (y' := fun t => -y' t) (a := -A) (m := -M) hT
    (by linarith) (fun t ht => (hd t ht).neg)
    (fun t ht h1 h2 => by have := hneg t ht (by linarith) (by linarith); linarith) (by linarith)
  linarith

-- At the first time `τ > t₀` that `y` reaches `v` from below, `y' τ ≥ 0`.
private theorem deriv_nonneg_of_first {y : ℝ → ℝ} {d t₀ τ v : ℝ} (hτ : t₀ < τ)
    (hd : HasDerivAt y d τ)
    (hbelow : ∀ t ∈ Ico t₀ τ, y t < v) (hτv : y τ = v) : 0 ≤ d := by
  have hslope := hd.tendsto_slope_zero_left
  refine ge_of_tendsto hslope ?_
  have : ∀ᶠ h in 𝓝[<] (0 : ℝ), t₀ - τ < h := by
    have := (Ioo_mem_nhdsLT (show t₀ - τ < 0 by linarith))
    filter_upwards [this] with h hh using hh.1
  filter_upwards [this, self_mem_nhdsWithin] with h h1 h2
  have h2' : h < 0 := h2
  have hy : y (τ + h) < v := hbelow _ ⟨by linarith, by linarith⟩
  have : 0 ≤ h⁻¹ * (y (τ + h) - y τ) := by
    rw [hτv]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 h2'.le) (by linarith)
  simpa [smul_eq_mul] using this

-- If `y' ≥ δ > 0` wherever `y < ℓ` after `t₀`, then `y` reaches `ℓ`.
private theorem exists_ge_of_deriv_ge {y y' : ℝ → ℝ} {t₀ ℓ δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ t, t₀ ≤ t → HasDerivAt y (y' t) t) (h : ∀ t, t₀ ≤ t → y t < ℓ → δ ≤ y' t) :
    ∃ T, t₀ ≤ T ∧ ℓ ≤ y T := by
  by_contra hall
  push Not at hall
  set T := t₀ + |ℓ - y t₀| / δ + 1
  have hT : t₀ ≤ T := by
    have := div_nonneg (abs_nonneg (ℓ - y t₀)) hδ.le
    linarith
  have hmono := le_of_deriv_nonneg (y := fun t => y t - δ * t) (y' := fun t => y' t - δ * 1) hT
    (fun t ht => (hd t ht.1).sub ((hasDerivAt_id' t).const_mul δ))
    (fun t ht => by have := h t ht.1.le (hall t ht.1.le); linarith)
  have hδT : δ * T = δ * t₀ + |ℓ - y t₀| + δ := by
    simp only [T]
    field_simp
  have h2 := le_abs_self (ℓ - y t₀)
  have := hall T hT
  linarith

-- If `y' ≤ -δ < 0` wherever `y > ℓ` after `t₀`, then `y` comes down to `ℓ`.
private theorem exists_le_of_deriv_le {y y' : ℝ → ℝ} {t₀ ℓ δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ t, t₀ ≤ t → HasDerivAt y (y' t) t) (h : ∀ t, t₀ ≤ t → ℓ < y t → y' t ≤ -δ) :
    ∃ T, t₀ ≤ T ∧ y T ≤ ℓ := by
  obtain ⟨T, hT, hle⟩ := exists_ge_of_deriv_ge (y := fun t => -y t) (y' := fun t => -y' t)
    (ℓ := -ℓ) hδ (fun t ht => (hd t ht).neg)
    (fun t ht hlt => by have := h t ht (by linarith); linarith)
  exact ⟨T, hT, by linarith⟩

-- A positive function continuous on `[a, b]` has a positive lower bound there.
private theorem exists_pos_le {φ : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn φ (Icc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < φ x) : ∃ δ, 0 < δ ∧ ∀ x ∈ Icc a b, δ ≤ φ x := by
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx => by simp [h] at hx⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn h hc
  exact ⟨φ x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

-- Finitely many functions that start below `v`, and decrease wherever the largest of them
-- reaches `v`, stay below `v`.
private theorem forall_lt_of_deriv_neg {ι : Type*} [Finite ι] {F F' : ι → ℝ → ℝ} {T₀ v : ℝ}
    (hd : ∀ i, ∀ t, T₀ ≤ t → HasDerivAt (F i) (F' i t) t) (h0 : ∀ i, F i T₀ < v)
    (hneg : ∀ i, ∀ t, T₀ ≤ t → F i t = v → (∀ k, F k t ≤ v) → F' i t < 0) :
    ∀ t, T₀ ≤ t → ∀ i, F i t < v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, i₁, hi₁⟩ := hcon
  have hFc : ∀ i, ContinuousOn (F i) (Icc T₀ t₁) := fun i t ht =>
    (hd i t ht.1).continuousAt.continuousWithinAt
  set S := {t ∈ Icc T₀ t₁ | ∃ i, v ≤ F i t}
  have hSeq : S = ⋃ i, {t ∈ Icc T₀ t₁ | v ≤ F i t} :=
    Set.ext fun t => ⟨fun ⟨ht, i, hi⟩ => Set.mem_iUnion.2 ⟨i, ht, hi⟩, fun h => by
      obtain ⟨i, ht, hi⟩ := Set.mem_iUnion.1 h
      exact ⟨ht, i, hi⟩⟩
  have hSc : IsClosed S := by
    rw [hSeq]
    exact isClosed_iUnion_of_finite fun i =>
      (hFc i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, i₁, hi₁⟩
  have hSbdd : BddBelow S := ⟨T₀, fun t ht => ht.1.1⟩
  have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  obtain ⟨⟨hτ1, hτ2⟩, i₂, hi₂⟩ := hτS
  have hbefore : ∀ t ∈ Ico T₀ (sInf S), ∀ i, F i t < v := fun t ht i => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hτ2⟩, i, h⟩) (not_le.2 ht.2)
  have hT₀τ : T₀ < sInf S := by
    rcases eq_or_lt_of_le hτ1 with h | h
    · rw [← h] at hi₂
      exact absurd (h0 i₂) (not_lt.2 hi₂)
    · exact h
  have hat : ∀ i, F i (sInf S) ≤ v := fun i => by
    have hc' : ContinuousWithinAt (F i) (Iio (sInf S)) (sInf S) :=
      (hd i _ hτ1).continuousAt.continuousWithinAt
    refine le_of_tendsto hc' ?_
    filter_upwards [Ioo_mem_nhdsLT hT₀τ] with t ht using (hbefore t ⟨ht.1.le, ht.2⟩ i).le
  have heq : F i₂ (sInf S) = v := le_antisymm (hat i₂) hi₂
  have hd' := deriv_nonneg_of_first hT₀τ (hd i₂ _ hτ1) (fun t ht => hbefore t ht i₂) heq
  exact absurd (hneg i₂ _ hτ1 heq hat) (not_lt.2 hd')

end Comparison

namespace ResponseThresholdColony

open Comparison

variable {ι : Type*} [Fintype ι] {P : ResponseThresholdColony ι}
  {z : ℝ → ℝ × (ι → ℝ) × (ι → ℝ)}

/-! ### Derivatives of the coordinates -/

private theorem hasDerivAt_N (hz : IsForwardSolution P.colonyField z) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => (z t).1)
      ((z t).1 * (P.recruitment (z t).1 - ∑ j, P.μ j * (z t).2.1 j)) t :=
  (ContinuousLinearMap.fst ℝ ℝ ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t (hz t ht)

private theorem hasDerivAt_x (hz : IsForwardSolution P.colonyField z) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    HasDerivAt (fun t => (z t).2.1 i) ((P.colonyField (z t)).2.1 i) t := by
  have h1 := (ContinuousLinearMap.snd ℝ ℝ ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t
    (hz t ht)
  have h2 := (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h1
  exact hasDerivAt_pi.1 h2 i

private theorem hasDerivAt_D (hz : IsForwardSolution P.colonyField z) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    HasDerivAt (fun t => (z t).2.2 i)
      ((z t).1 * (P.γ i - P.α i * (z t).2.1 i * (z t).2.2 i)) t := by
  have h1 := (ContinuousLinearMap.snd ℝ ℝ ((ι → ℝ) × (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t
    (hz t ht)
  have h2 := (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t h1
  exact hasDerivAt_pi.1 h2 i

private theorem continuousOn_N (hz : IsForwardSolution P.colonyField z) {T : ℝ} :
    ContinuousOn (fun t => (z t).1) (Icc 0 T) :=
  fun _ ht => (hasDerivAt_N hz ht.1).continuousAt.continuousWithinAt

private theorem continuousOn_x (hz : IsForwardSolution P.colonyField z) {T : ℝ} (i : ι) :
    ContinuousOn (fun t => (z t).2.1 i) (Icc 0 T) :=
  fun _ ht => (hasDerivAt_x hz ht.1 i).continuousAt.continuousWithinAt

private theorem continuousOn_D (hz : IsForwardSolution P.colonyField z) {T : ℝ} (i : ι) :
    ContinuousOn (fun t => (z t).2.2 i) (Icc 0 T) :=
  fun _ ht => (hasDerivAt_D hz ht.1 i).continuousAt.continuousWithinAt

-- A function continuous on `[0, T]` is bounded there.
private theorem exists_bound {f : ℝ → ℝ} {T : ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ K, ∀ t ∈ Icc 0 T, |f t| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact ⟨K, fun t ht => by simpa [Real.norm_eq_abs] using hK t ht⟩

/-! ### Invariance of the state space -/

-- The sum of the proportions satisfies `(∑ x - 1)' = -c (∑ x - 1)` while `Σ ≠ 0`.
theorem sum_colonyField_x {N : ℝ} {x D : ι → ℝ} (hW : P.totalStimulus D ≠ 0) :
    ∑ i, (P.colonyField (N, x, D)).2.1 i =
      -((P.recruitment N + (∑ j, x j * (D j / P.θ j)) / P.totalStimulus D -
        ∑ j, P.μ j * x j) * (∑ i, x i - 1)) := by
  have h1 : ∑ i, D i / P.θ i / P.totalStimulus D = 1 := by
    rw [← Finset.sum_div]
    exact div_self hW
  set W := P.totalStimulus D
  set Q := ∑ j, x j * (D j / P.θ j)
  set μbar := ∑ j, P.μ j * x j
  set Φ := P.recruitment N
  have hsum : ∑ i, (P.colonyField (N, x, D)).2.1 i =
      Φ * (∑ i, D i / P.θ i / W - ∑ i, x i) + (Q - (∑ i, x i) * Q) / W - μbar +
        (∑ i, x i) * μbar := by
    simp only [colonyField, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.sum_mul, mul_sub, Q, μbar]
    rfl
  rw [hsum, h1]
  field_simp
  ring

-- The state space is invariant, the colony stays positive and the demands not all `0`.
private theorem invariant_aux (hP : P.Positive) (hz : IsForwardSolution P.colonyField z)
    (h0 : z 0 ∈ stateSpace ι) (hN0 : 0 < (z 0).1) (hW0 : 0 < P.totalStimulus (z 0).2.2)
    {T : ℝ} (hT : 0 ≤ T) :
    z T ∈ stateSpace ι ∧ 0 < (z T).1 ∧ 0 < P.totalStimulus (z T).2.2 := by
  obtain ⟨hr, hb, hs0, hμ, hθ, hγ, hα⟩ := hP
  obtain ⟨-, hx0, hsum0, hD0⟩ := h0
  -- the colony stays positive
  obtain ⟨Kμ, hKμ⟩ := exists_bound (T := T) (f := fun t => ∑ j, P.μ j * (z t).2.1 j)
    (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_x hz j))
  have hN : ∀ t ∈ Icc 0 T, 0 < (z t).1 := fun t ht =>
    pos_of_hasDerivAt (y := fun t => (z t).1)
      (g := fun t => P.recruitment (z t).1 - ∑ j, P.μ j * (z t).2.1 j) (h := fun _ => 0)
      (K := Kμ) ht.1 (fun u hu => by
        have := hasDerivAt_N hz hu.1
        convert this using 1
        ring)
      (fun _ _ _ => le_rfl)
      (fun u hu hpos => by
        have h1 := recruitment_pos ⟨hr, hb, hs0, hμ, hθ, hγ, hα⟩ hpos
        have h2 := (abs_le.1 (hKμ u ⟨hu.1, hu.2.trans ht.2⟩)).2
        linarith) hN0
  -- the demands stay nonnegative
  have hDbound : ∀ i, ∃ K, ∀ t ∈ Icc 0 T, |(z t).1 * P.α i * (z t).2.1 i| ≤ K := fun i =>
    exists_bound ((continuousOn_N hz).mul continuousOn_const |>.mul (continuousOn_x hz i))
  have hDderiv : ∀ i, ∀ t ∈ Icc 0 T, HasDerivAt (fun t => (z t).2.2 i)
      ((fun t => -((z t).1 * P.α i * (z t).2.1 i)) t * (z t).2.2 i +
        (fun t => (z t).1 * P.γ i) t) t := fun i t ht => by
    have := hasDerivAt_D hz ht.1 i
    convert this using 1
    ring
  have hD : ∀ i, ∀ t ∈ Icc 0 T, 0 ≤ (z t).2.2 i := fun i t ht => by
    obtain ⟨K, hK⟩ := hDbound i
    exact nonneg_of_hasDerivAt (K := K) ht.1
      (fun u hu => hDderiv i u ⟨hu.1, hu.2.trans ht.2⟩)
      (fun u hu _ => (mul_pos (hN u ⟨hu.1, hu.2.trans ht.2⟩) (hγ i)).le)
      (fun u hu _ => by
        have := (abs_le.1 (hK u ⟨hu.1, hu.2.trans ht.2⟩)).1
        linarith) (hD0 i)
  -- some demand stays positive, so the total stimulus does
  obtain ⟨k, hk⟩ : ∃ k, 0 < (z 0).2.2 k := by
    by_contra hall
    push Not at hall
    have : P.totalStimulus (z 0).2.2 ≤ 0 :=
      Finset.sum_nonpos fun k _ => div_nonpos_of_nonpos_of_nonneg (hall k) (hθ k).le
    linarith
  have hDk : ∀ t ∈ Icc 0 T, 0 < (z t).2.2 k := fun t ht => by
    obtain ⟨K, hK⟩ := hDbound k
    exact pos_of_hasDerivAt (K := K) ht.1
      (fun u hu => hDderiv k u ⟨hu.1, hu.2.trans ht.2⟩)
      (fun u hu _ => (mul_pos (hN u ⟨hu.1, hu.2.trans ht.2⟩) (hγ k)).le)
      (fun u hu _ => by
        have := (abs_le.1 (hK u ⟨hu.1, hu.2.trans ht.2⟩)).2
        linarith) hk
  have hW : ∀ t ∈ Icc 0 T, 0 < P.totalStimulus (z t).2.2 := fun t ht => by
    unfold totalStimulus
    calc 0 < (z t).2.2 k / P.θ k := div_pos (hDk t ht) (hθ k)
      _ ≤ ∑ j, (z t).2.2 j / P.θ j :=
        Finset.single_le_sum (f := fun j => (z t).2.2 j / P.θ j)
          (fun j _ => div_nonneg (hD j t ht) (hθ j).le) (Finset.mem_univ k)
  -- continuity of the pieces of the field on `[0, T]`
  have hΦc : ContinuousOn (fun t => P.recruitment (z t).1) (Icc 0 T) := fun t ht =>
    (continuousAt_recruitment ⟨hr, hb, hs0, hμ, hθ, hγ, hα⟩ (hN t ht)).comp_continuousWithinAt
      (f := fun t => (z t).1) (continuousOn_N hz t ht)
  have hwc : ∀ i, ContinuousOn (fun t => (z t).2.2 i / P.θ i) (Icc 0 T) := fun i =>
    (continuousOn_D hz i).div_const _
  have hWc : ContinuousOn (fun t => P.totalStimulus (z t).2.2) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => hwc j
  have hQc : ContinuousOn (fun t => ∑ j, (z t).2.1 j * ((z t).2.2 j / P.θ j)) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => (continuousOn_x hz j).mul (hwc j)
  have hμc : ContinuousOn (fun t => ∑ j, P.μ j * (z t).2.1 j) (Icc 0 T) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_x hz j)
  -- the proportions stay nonnegative
  have hx : ∀ i, 0 ≤ (z T).2.1 i := fun i => by
    set g : ℝ → ℝ := fun t => -P.recruitment (z t).1 +
      ((z t).2.2 i / P.θ i - ∑ j, (z t).2.1 j * ((z t).2.2 j / P.θ j)) /
        P.totalStimulus (z t).2.2 - P.μ i + ∑ j, P.μ j * (z t).2.1 j
    have hgc : ContinuousOn g (Icc 0 T) :=
      ((hΦc.neg.add (((hwc i).sub hQc).div hWc fun t ht => (hW t ht).ne')).sub
        continuousOn_const).add hμc
    obtain ⟨K, hK⟩ := exists_bound hgc
    refine nonneg_of_hasDerivAt (y := fun t => (z t).2.1 i) (g := g)
      (h := fun t => P.recruitment (z t).1 * ((z t).2.2 i / P.θ i / P.totalStimulus (z t).2.2))
      (K := K) hT (fun u hu => ?_) (fun u hu _ => ?_) (fun u hu _ => (abs_le.1 (hK u hu)).2)
      (hx0 i)
    · have := hasDerivAt_x hz hu.1 i
      convert this using 1
      simp only [colonyField, g]
      ring
    · exact mul_nonneg (recruitment_pos ⟨hr, hb, hs0, hμ, hθ, hγ, hα⟩ (hN u hu)).le
        (div_nonneg (div_nonneg (hD i u hu) (hθ i).le) (hW u hu).le)
  -- the proportions keep summing to `1`
  have hsumT : ∑ i, (z T).2.1 i = 1 := by
    set c : ℝ → ℝ := fun t => P.recruitment (z t).1 +
      (∑ j, (z t).2.1 j * ((z t).2.2 j / P.θ j)) / P.totalStimulus (z t).2.2 -
        ∑ j, P.μ j * (z t).2.1 j
    have hcc : ContinuousOn c (Icc 0 T) :=
      (hΦc.add (hQc.div hWc fun t ht => (hW t ht).ne')).sub hμc
    obtain ⟨K, hK⟩ := exists_bound hcc
    have := eq_zero_of_hasDerivAt (u := fun t => ∑ i, (z t).2.1 i - 1) (c := c) (K := K) hT
      (fun u hu => by
        have hs := (HasDerivAt.sum (u := Finset.univ) (A := fun i t => (z t).2.1 i)
          fun i _ => hasDerivAt_x hz hu.1 i).sub_const 1
        have he := sum_colonyField_x (P := P) (N := (z u).1) (x := (z u).2.1) (hW u hu).ne'
        convert hs using 1
        · funext t
          simp only [Finset.sum_apply]
        · rw [← he])
      (fun u hu => by have := (abs_le.1 (hK u hu)).1; linarith) (by simp only [hsum0, sub_self])
    linarith
  exact ⟨⟨(hN T ⟨hT, le_rfl⟩).le, hx, hsumT, fun i => hD i T ⟨hT, le_rfl⟩⟩,
    hN T ⟨hT, le_rfl⟩, hW T ⟨hT, le_rfl⟩⟩

/-! ### Colony size -/

private theorem nonempty_of_mem {w : ℝ × (ι → ℝ) × (ι → ℝ)} (hw : w ∈ stateSpace ι) :
    Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := hw.2.2.1
  simp at this

-- The allocation-weighted mortality lies between the smallest and the largest mortality.
private theorem mubar_mem {μ₁ μₘ : ℝ} (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ)
    {w : ℝ × (ι → ℝ) × (ι → ℝ)} (hw : w ∈ stateSpace ι) :
    μ₁ ≤ ∑ j, P.μ j * w.2.1 j ∧ ∑ j, P.μ j * w.2.1 j ≤ μₘ := by
  obtain ⟨-, hx, hsum, -⟩ := hw
  constructor
  · calc μ₁ = ∑ j, μ₁ * w.2.1 j := by rw [← Finset.mul_sum, hsum, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlo j) (hx j)
  · calc ∑ j, P.μ j * w.2.1 j ≤ ∑ j, μₘ * w.2.1 j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hhi j) (hx j)
      _ = μₘ := by rw [← Finset.mul_sum, hsum, mul_one]

-- The hypotheses on a solution: forward solution, started in the state space with a positive
-- colony and demands not all `0`.
private def Admissible (P : ResponseThresholdColony ι) (z : ℝ → ℝ × (ι → ℝ) × (ι → ℝ)) : Prop :=
  IsForwardSolution P.colonyField z ∧ z 0 ∈ stateSpace ι ∧ 0 < (z 0).1 ∧
    0 < P.totalStimulus (z 0).2.2

private theorem Admissible.inv (hP : P.Positive) (hz : Admissible P z) {t : ℝ} (ht : 0 ≤ t) :
    z t ∈ stateSpace ι ∧ 0 < (z t).1 ∧ 0 < P.totalStimulus (z t).2.2 :=
  invariant_aux hP hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 ht

-- The roots of `f(·, μ₁)` and `f(·, μₘ)`.
private def Roots (P : ResponseThresholdColony ι) (μ Nm Np : ℝ) : Prop :=
  0 < Nm ∧ Nm < Np ∧ P.alleeGap μ Nm = 0 ∧ P.alleeGap μ Np = 0

-- The colony shrinks above `N₁⁺`.
private theorem deriv_N_neg (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ N₁m N₁p : ℝ} (hμ₁ : 0 < μ₁)
    (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (h₁ : Roots P μ₁ N₁m N₁p)
    (hz : Admissible P z) {t : ℝ} (ht : 0 ≤ t) (hN : N₁p < (z t).1) :
    (z t).1 * (P.recruitment (z t).1 - ∑ j, P.μ j * (z t).2.1 j) < 0 := by
  have hinv := hz.inv hP ht
  have h1 := recruitment_lt_of_gt hP hs hμ₁ h₁.1.le h₁.2.1 h₁.2.2.1 h₁.2.2.2 hN
  have h2 := (mubar_mem hlo hhi hinv.1).1
  exact mul_neg_of_pos_of_neg hinv.2.1 (by linarith)

-- The colony grows between `Nₘ⁻` and `Nₘ⁺`.
private theorem deriv_N_pos (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ Nmm Nmp : ℝ}
    (hμ₁ : 0 < μ₁) (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (hₘ : Roots P μₘ Nmm Nmp)
    (hz : Admissible P z) {t : ℝ} (ht : 0 ≤ t) (hN1 : Nmm < (z t).1) (hN2 : (z t).1 < Nmp) :
    0 < (z t).1 * (P.recruitment (z t).1 - ∑ j, P.μ j * (z t).2.1 j) := by
  have hinv := hz.inv hP ht
  obtain ⟨i⟩ := nonempty_of_mem hinv.1
  have hμₘ : 0 < μₘ := hμ₁.trans_le ((hlo i).trans (hhi i))
  have h1 := (lt_recruitment_iff hP hs hμₘ hₘ.1.le hₘ.2.1 hₘ.2.2.1 hₘ.2.2.2 hinv.2.1.le).2
    ⟨hN1, hN2⟩
  have h2 := (mubar_mem hlo hhi hinv.1).2
  exact mul_pos hinv.2.1 (by linarith)

omit [Fintype ι] in
-- `N ↦ N (c - r N^(s-1) / (b + N^s))` is continuous on a compact interval of `(0, ∞)`.
private theorem continuousOn_mul_sub (hP : P.Positive) {a b c : ℝ} (ha : 0 < a) :
    ContinuousOn (fun N => N * (c - P.recruitment N)) (Icc a b) := fun _ hN =>
  (continuousAt_id.mul (continuousAt_const.sub
    (continuousAt_recruitment hP (ha.trans_le hN.1)))).continuousWithinAt

private theorem N_le (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ N₁m N₁p : ℝ} (hμ₁ : 0 < μ₁)
    (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (h₁ : Roots P μ₁ N₁m N₁p)
    (hz : Admissible P z) {t : ℝ} (ht : 0 ≤ t) : (z t).1 ≤ max (z 0).1 N₁p :=
  le_of_deriv_neg (t₀ := 0) (A := max (z 0).1 N₁p + 1) ht (by linarith)
    (fun u hu => hasDerivAt_N hz.1 hu.1)
    (fun u hu h1 _ => deriv_N_neg hP hs hμ₁ hlo hhi h₁ hz hu.1 ((le_max_right _ _).trans_lt h1))
    (le_max_left _ _)

private theorem eventually_N_le (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ N₁m N₁p : ℝ}
    (hμ₁ : 0 < μ₁) (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (h₁ : Roots P μ₁ N₁m N₁p)
    (hz : Admissible P z) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → (z t).1 ≤ N₁p + ε := by
  -- once at most `N₁⁺ + ε`, the colony stays so
  have hbar : ∀ T₀, 0 ≤ T₀ → (z T₀).1 ≤ N₁p + ε → ∀ t, T₀ ≤ t → (z t).1 ≤ N₁p + ε :=
    fun T₀ hT₀ h t ht => le_of_deriv_neg (t₀ := T₀) (A := N₁p + ε + 1) ht (by linarith)
      (fun u hu => hasDerivAt_N hz.1 (hT₀.trans hu.1))
      (fun u hu h1 _ => deriv_N_neg hP hs hμ₁ hlo hhi h₁ hz (hT₀.trans hu.1) (by linarith)) h
  by_cases hc : (z 0).1 ≤ N₁p + ε
  · exact ⟨0, le_rfl, hbar 0 le_rfl hc⟩
  push Not at hc
  have hpos0 : 0 < N₁p + ε := by linarith [h₁.1, h₁.2.1]
  obtain ⟨δ, hδ, hδle⟩ := Comparison.exists_pos_le (continuousOn_mul_sub hP (c := μ₁)
    (b := (z 0).1) hpos0) (fun N hN => mul_pos (hpos0.trans_le hN.1) (by
      have := recruitment_lt_of_gt hP hs hμ₁ h₁.1.le h₁.2.1 h₁.2.2.1 h₁.2.2.2
        (show N₁p < N by linarith [hN.1])
      linarith))
  obtain ⟨T₀, hT₀, hle⟩ := exists_le_of_deriv_le (t₀ := 0) (ℓ := N₁p + ε) hδ
    (fun t ht => hasDerivAt_N hz.1 ht) (fun t ht hlt => by
      have hinv := hz.inv hP ht
      have hmax := N_le hP hs hμ₁ hlo hhi h₁ hz ht
      rw [max_eq_left (by linarith)] at hmax
      have h1 := hδle (z t).1 ⟨hlt.le, hmax⟩
      have h2 := (mubar_mem hlo hhi hinv.1).1
      have h3 : (z t).1 * (P.recruitment (z t).1 - ∑ j, P.μ j * (z t).2.1 j) ≤
          (z t).1 * (P.recruitment (z t).1 - μ₁) :=
        mul_le_mul_of_nonneg_left (by linarith) hinv.2.1.le
      linarith)
  exact ⟨T₀, hT₀, hbar T₀ hT₀ hle⟩

private theorem N_ge (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ Nmm Nmp : ℝ} (hμ₁ : 0 < μ₁)
    (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (hₘ : Roots P μₘ Nmm Nmp)
    (hz : Admissible P z) (hNm0 : Nmm < (z 0).1) {t : ℝ} (ht : 0 ≤ t) :
    min (z 0).1 Nmp ≤ (z t).1 :=
  ge_of_deriv_pos (t₀ := 0) (a := Nmm) ht (lt_min hNm0 hₘ.2.1)
    (fun _ hu => hasDerivAt_N hz.1 hu.1)
    (fun _ hu h1 h2 => deriv_N_pos hP hs hμ₁ hlo hhi hₘ hz hu.1 h1 (h2.trans_le (min_le_right _ _)))
    (min_le_left _ _)

private theorem eventually_N_ge (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ Nmm Nmp : ℝ}
    (hμ₁ : 0 < μ₁) (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (hₘ : Roots P μₘ Nmm Nmp)
    (hz : Admissible P z) (hNm0 : Nmm < (z 0).1) {ε : ℝ} (hε : 0 < ε) (hε' : ε < Nmp - Nmm) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → Nmp - ε ≤ (z t).1 := by
  have hbar : ∀ T₀, 0 ≤ T₀ → Nmp - ε ≤ (z T₀).1 → ∀ t, T₀ ≤ t → Nmp - ε ≤ (z t).1 :=
    fun T₀ hT₀ h t ht => ge_of_deriv_pos (t₀ := T₀) (a := Nmm) ht (by linarith)
      (fun u hu => hasDerivAt_N hz.1 (hT₀.trans hu.1))
      (fun u hu h1 h2 => deriv_N_pos hP hs hμ₁ hlo hhi hₘ hz (hT₀.trans hu.1) h1 (by linarith)) h
  by_cases hc : Nmp - ε ≤ (z 0).1
  · exact ⟨0, le_rfl, hbar 0 le_rfl hc⟩
  push Not at hc
  have hinv0 := hz.inv hP le_rfl
  obtain ⟨i⟩ := nonempty_of_mem hinv0.1
  have hμₘ : 0 < μₘ := hμ₁.trans_le ((hlo i).trans (hhi i))
  obtain ⟨δ, hδ, hδle⟩ := Comparison.exists_pos_le
    (φ := fun N => -(N * (μₘ - P.recruitment N))) (a := (z 0).1) (b := Nmp - ε)
    (continuousOn_mul_sub hP hz.2.2.1).neg (fun N hN => by
      have hN0 : 0 < N := hz.2.2.1.trans_le hN.1
      have := (lt_recruitment_iff hP hs hμₘ hₘ.1.le hₘ.2.1 hₘ.2.2.1 hₘ.2.2.2 hN0.le).2
        ⟨hNm0.trans_le hN.1, by linarith [hN.2]⟩
      have : 0 < N * (P.recruitment N - μₘ) := mul_pos hN0 (by linarith)
      linarith)
  obtain ⟨T₀, hT₀, hge⟩ := exists_ge_of_deriv_ge (t₀ := 0) (ℓ := Nmp - ε) hδ
    (fun t ht => hasDerivAt_N hz.1 ht) (fun t ht hlt => by
      have hinv := hz.inv hP ht
      have hmin := N_ge hP hs hμ₁ hlo hhi hₘ hz hNm0 ht
      rw [min_eq_left (by linarith)] at hmin
      have h1 := hδle (z t).1 ⟨hmin, hlt.le⟩
      have h2 := (mubar_mem hlo hhi hinv.1).2
      have h3 : (z t).1 * (P.recruitment (z t).1 - μₘ) ≤
          (z t).1 * (P.recruitment (z t).1 - ∑ j, P.μ j * (z t).2.1 j) :=
        mul_le_mul_of_nonneg_left (by linarith) hinv.2.1.le
      linarith)
  exact ⟨T₀, hT₀, hbar T₀ hT₀ hge⟩

/-! ### Demands -/

private theorem x_le_one {w : ℝ × (ι → ℝ) × (ι → ℝ)} (hw : w ∈ stateSpace ι) (i : ι) :
    w.2.1 i ≤ 1 := by
  rw [← hw.2.2.1]
  exact Finset.single_le_sum (f := w.2.1) (fun j _ => hw.2.1 j) (Finset.mem_univ i)

private theorem eventually_D_ge (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ Nmm Nmp : ℝ}
    (hμ₁ : 0 < μ₁) (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (hₘ : Roots P μₘ Nmm Nmp)
    (hz : Admissible P z) (hNm0 : Nmm < (z 0).1) (i : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → P.γ i / P.α i - ε ≤ (z t).2.2 i := by
  have hα := hP.2.2.2.2.2.2 i
  set n₀ := Nmp - (Nmp - Nmm) / 2 with hn₀def
  have hn₀ : 0 < n₀ := by rw [hn₀def]; linarith [hₘ.1, hₘ.2.1]
  obtain ⟨T₁, hT₁, hN⟩ := eventually_N_ge hP hs hμ₁ hlo hhi hₘ hz hNm0
    (ε := (Nmp - Nmm) / 2) (by linarith [hₘ.2.1]) (by linarith [hₘ.2.1])
  set ℓ := P.γ i / P.α i - ε
  have hderiv : ∀ t, T₁ ≤ t → (z t).2.2 i < ℓ →
      n₀ * (P.α i * ε) ≤ (z t).1 * (P.γ i - P.α i * (z t).2.1 i * (z t).2.2 i) :=
    fun t ht hlt => by
      have hinv := hz.inv hP (hT₁.trans ht)
      have hx1 := x_le_one hinv.1 i
      have hD0 := hinv.1.2.2.2 i
      have hNt : n₀ ≤ (z t).1 := hN t ht
      have h1 : P.α i * (z t).2.1 i * (z t).2.2 i ≤ P.α i * (z t).2.2 i := by
        have := mul_le_mul_of_nonneg_right hx1 hD0
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) hα.le
      have h2 : P.α i * (z t).2.2 i < P.α i * ℓ := mul_lt_mul_of_pos_left hlt hα
      have h3 : P.α i * ℓ = P.γ i - P.α i * ε := by
        simp only [ℓ]
        field_simp
      have h4 : P.α i * ε ≤ P.γ i - P.α i * (z t).2.1 i * (z t).2.2 i := by linarith
      calc n₀ * (P.α i * ε) ≤ (z t).1 * (P.α i * ε) :=
            mul_le_mul_of_nonneg_right hNt (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (hn₀.le.trans hNt)
  have hδ : 0 < n₀ * (P.α i * ε) := by positivity
  obtain ⟨T₀, hT₀, hge⟩ := exists_ge_of_deriv_ge (t₀ := T₁) (ℓ := ℓ) hδ
    (fun t ht => hasDerivAt_D hz.1 (hT₁.trans ht) i) hderiv
  exact ⟨T₀, hT₁.trans hT₀, fun t ht => ge_of_deriv_pos (t₀ := T₀) (a := ℓ - 1) ht (by linarith)
    (fun u hu => hasDerivAt_D hz.1 (hT₁.trans (hT₀.trans hu.1)) i)
    (fun u hu _ h2 => hδ.trans_le (hderiv u (hT₀.trans hu.1) h2)) hge⟩

-- A lower bound for `x i'` once the recruitment lies in `[φ₀, φ₁]`.
private theorem colonyField_x_ge {μₘ φ₀ φ₁ : ℝ} (hP : P.Positive) (hhi : ∀ i, P.μ i ≤ μₘ)
    {w : ℝ × (ι → ℝ) × (ι → ℝ)} (hw : w ∈ stateSpace ι) (hW : 0 < P.totalStimulus w.2.2)
    (hφ₀ : φ₀ ≤ P.recruitment w.1) (hφ₁ : P.recruitment w.1 ≤ φ₁) (i : ι) :
    φ₀ * (w.2.2 i / P.θ i / P.totalStimulus w.2.2) - (φ₁ + 1 + μₘ) * w.2.1 i ≤
      (P.colonyField w).2.1 i := by
  have hθ := hP.2.2.2.2.1
  have hμ := hP.2.2.2.1
  obtain ⟨-, hx, hsum, hD⟩ := hw
  set W := P.totalStimulus w.2.2
  set Q := ∑ j, w.2.1 j * (w.2.2 j / P.θ j)
  set p := w.2.2 i / P.θ i / W
  set μbar := ∑ j, P.μ j * w.2.1 j
  have hp : 0 ≤ p := div_nonneg (div_nonneg (hD i) (hθ i).le) hW.le
  have hxi := hx i
  have hQ : Q ≤ W := Finset.sum_le_sum fun j _ => by
    have h1 : w.2.1 j ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (f := w.2.1) (fun k _ => hx k) (Finset.mem_univ j)
    have h2 : 0 ≤ w.2.2 j / P.θ j := div_nonneg (hD j) (hθ j).le
    nlinarith
  have hQW : Q / W ≤ 1 := (div_le_one hW).2 hQ
  have hμbar : 0 ≤ μbar := Finset.sum_nonneg fun j _ => mul_nonneg (hμ j).le (hx j)
  have hexp : (P.colonyField w).2.1 i = P.recruitment w.1 * p - P.recruitment w.1 * w.2.1 i +
      w.2.1 i * p - w.2.1 i * (Q / W) - P.μ i * w.2.1 i + w.2.1 i * μbar := by
    simp only [colonyField, p, Q, W, μbar]
    ring
  rw [hexp]
  have h1 : φ₀ * p ≤ P.recruitment w.1 * p := mul_le_mul_of_nonneg_right hφ₀ hp
  have h2 : P.recruitment w.1 * w.2.1 i ≤ φ₁ * w.2.1 i := mul_le_mul_of_nonneg_right hφ₁ hxi
  have h3 : 0 ≤ w.2.1 i * p := mul_nonneg hxi hp
  have h4 : w.2.1 i * (Q / W) ≤ w.2.1 i := by
    have := mul_le_mul_of_nonneg_left hQW hxi
    linarith
  have h5 : P.μ i * w.2.1 i ≤ μₘ * w.2.1 i := mul_le_mul_of_nonneg_right (hhi i) hxi
  have h6 : 0 ≤ w.2.1 i * μbar := mul_nonneg hxi hμbar
  nlinarith

-- The derivative of `L = D (1 - c x)` is at most `n₁ γ - c φ₀ p D` under the bounds below.
private theorem L_deriv_le {N x D p x' γ α n₀ n₁ c K φ₀ : ℝ} (hn₀ : 0 < n₀) (hN₀ : n₀ ≤ N)
    (hN₁ : N ≤ n₁) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hD : 0 ≤ D) (hc : 0 < c)
    (hc2 : c ≤ 1 / 2) (hcK : c * K ≤ n₀ * α / 2) (hγ : 0 < γ) (hα : 0 < α)
    (hx' : φ₀ * p - K * x ≤ x') :
    N * (γ - α * x * D) * (1 - c * x) + D * -(c * x') ≤ n₁ * γ - c * φ₀ * p * D := by
  have hNpos : 0 < N := hn₀.trans_le hN₀
  have hxD : 0 ≤ x * D := mul_nonneg hx0 hD
  have h1 : 1 / 2 ≤ 1 - c * x := by
    have : c * x ≤ c := by simpa using mul_le_mul_of_nonneg_left hx1 hc.le
    linarith
  have h1' : 1 - c * x ≤ 1 := by
    have : 0 ≤ c * x := mul_nonneg hc.le hx0
    linarith
  have e : N * (γ - α * x * D) * (1 - c * x) =
      N * γ * (1 - c * x) - N * α * (x * D) * (1 - c * x) := by ring
  have a1 : N * γ * (1 - c * x) ≤ n₁ * γ := by
    have h2 : N * γ ≤ n₁ * γ := mul_le_mul_of_nonneg_right hN₁ hγ.le
    have h3 : N * γ * (1 - c * x) ≤ N * γ := by
      simpa using mul_le_mul_of_nonneg_left h1' (mul_nonneg hNpos.le hγ.le)
    linarith
  have a2 : n₀ * α * (x * D) / 2 ≤ N * α * (x * D) * (1 - c * x) := by
    have h2 : n₀ * α * (x * D) ≤ N * α * (x * D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN₀ hα.le) hxD
    have h3 : N * α * (x * D) * (1 / 2) ≤ N * α * (x * D) * (1 - c * x) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hNpos.le hα.le) hxD)
    linarith
  have hB : c * (φ₀ * p - K * x) * D ≤ c * x' * D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' hc.le) hD
  have hC : c * K * (x * D) ≤ n₀ * α / 2 * (x * D) := mul_le_mul_of_nonneg_right hcK hxD
  have e2 : D * -(c * x') = -(c * x' * D) := by ring
  have e3 : c * (φ₀ * p - K * x) * D = c * φ₀ * p * D - c * K * (x * D) := by ring
  have e4 : n₀ * α / 2 * (x * D) = n₀ * α * (x * D) / 2 := by ring
  rw [e, e2]
  linarith

-- The demands stay bounded.
private theorem D_bounded (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ N₁m N₁p Nmm Nmp : ℝ}
    (hμ₁ : 0 < μ₁) (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (h₁ : Roots P μ₁ N₁m N₁p)
    (hₘ : Roots P μₘ Nmm Nmp) (hz : Admissible P z) (hNm0 : Nmm < (z 0).1) :
    ∃ B, ∀ t, 0 ≤ t → ∀ i, (z t).2.2 i ≤ B := by
  have hθ := hP.2.2.2.2.1
  have hγ := hP.2.2.2.2.2.1
  have hα := hP.2.2.2.2.2.2
  obtain ⟨i₀⟩ := nonempty_of_mem hz.2.1
  have : Nonempty ι := ⟨i₀⟩
  have hμₘ : 0 < μₘ := hμ₁.trans_le ((hlo i₀).trans (hhi i₀))
  -- eventually `n₀ ≤ N ≤ n₁`
  obtain ⟨n₀, hn₀, T₁, hT₁, hNlo⟩ : ∃ n₀, 0 < n₀ ∧ ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → n₀ ≤ (z t).1 := by
    obtain ⟨T, hT, h⟩ := eventually_N_ge hP hs hμ₁ hlo hhi hₘ hz hNm0
      (ε := (Nmp - Nmm) / 2) (by linarith [hₘ.2.1]) (by linarith [hₘ.2.1])
    exact ⟨Nmp - (Nmp - Nmm) / 2, by linarith [hₘ.1, hₘ.2.1], T, hT, h⟩
  obtain ⟨T₂, hT₂, hNhi⟩ := eventually_N_le hP hs hμ₁ hlo hhi h₁ hz one_pos
  obtain ⟨n₁, hn₁def⟩ : ∃ n₁, n₁ = N₁p + 1 := ⟨_, rfl⟩
  obtain ⟨T₃, hT₃, hN⟩ : ∃ T₃, 0 ≤ T₃ ∧ ∀ t, T₃ ≤ t → (z t).1 ∈ Icc n₀ n₁ :=
    ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), fun t ht =>
      ⟨hNlo t ((le_max_left _ _).trans ht), hn₁def ▸ hNhi t ((le_max_right _ _).trans ht)⟩⟩
  -- the recruitment lies in `[φ₀, φ₁]` there
  obtain ⟨φ₀, hφ₀, hφ₀le⟩ := exists_pos_le (φ := P.recruitment) (a := n₀) (b := n₁)
    (fun N hN => (continuousAt_recruitment hP (hn₀.trans_le hN.1)).continuousWithinAt)
    (fun N hN => recruitment_pos hP (hn₀.trans_le hN.1))
  obtain ⟨φ₁, hφ₁0, hφ⟩ : ∃ φ₁, 0 ≤ φ₁ ∧ ∀ t, T₃ ≤ t → P.recruitment (z t).1 ≤ φ₁ := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := n₀) (b := n₁)).exists_bound_of_continuousOn
      (f := P.recruitment)
      (fun N hN => (continuousAt_recruitment hP (hn₀.trans_le hN.1)).continuousWithinAt)
    refine ⟨|B|, abs_nonneg _, fun t ht => ?_⟩
    have := hB _ (hN t ht)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_abs_self _))
  obtain ⟨αmin, hαmin, hαle⟩ : ∃ αmin, 0 < αmin ∧ ∀ i, αmin ≤ P.α i :=
    ⟨Finset.univ.inf' ⟨i₀, Finset.mem_univ _⟩ P.α, (Finset.lt_inf'_iff _).2 fun i _ => hα i,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  have hK : 0 < φ₁ + 1 + μₘ := by linarith
  obtain ⟨c, hc, hc2, hcK⟩ : ∃ c, 0 < c ∧ c ≤ 1 / 2 ∧ c * (φ₁ + 1 + μₘ) ≤ n₀ * αmin / 2 := by
    refine ⟨min (1 / 2) (n₀ * αmin / (2 * (φ₁ + 1 + μₘ))), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    calc min (1 / 2) (n₀ * αmin / (2 * (φ₁ + 1 + μₘ))) * (φ₁ + 1 + μₘ) ≤
          n₀ * αmin / (2 * (φ₁ + 1 + μₘ)) * (φ₁ + 1 + μₘ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = n₀ * αmin / 2 := by field_simp
  have hc1 : 0 < 1 - c := by linarith
  have hm : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- `L i = D i (1 - c x i)`, and `F i = L i / θ i`
  have hLd : ∀ i, ∀ t, 0 ≤ t →
      HasDerivAt (fun t => (z t).2.2 i * (1 - c * (z t).2.1 i) / P.θ i)
        (((z t).1 * (P.γ i - P.α i * (z t).2.1 i * (z t).2.2 i) * (1 - c * (z t).2.1 i) +
          (z t).2.2 i * -(c * (P.colonyField (z t)).2.1 i)) / P.θ i) t := fun i t ht =>
    ((hasDerivAt_D hz.1 ht i).mul
      (((hasDerivAt_x hz.1 ht i).const_mul c).const_sub 1)).div_const _
  -- `D i (1 - c) ≤ L i ≤ D i` in the state space
  have hLD : ∀ t, 0 ≤ t → ∀ i, (z t).2.2 i * (1 - c) ≤ (z t).2.2 i * (1 - c * (z t).2.1 i) ∧
      (z t).2.2 i * (1 - c * (z t).2.1 i) ≤ (z t).2.2 i := fun t ht i => by
    have hinv := hz.inv hP ht
    have hD0 := hinv.1.2.2.2 i
    have hx0 := hinv.1.2.1 i
    have hx1 := x_le_one hinv.1 i
    constructor
    · exact mul_le_mul_of_nonneg_left (by nlinarith) hD0
    · have : 0 ≤ (z t).2.2 i * (c * (z t).2.1 i) := mul_nonneg hD0 (mul_nonneg hc.le hx0)
      linarith
  -- the level
  obtain ⟨v, hv0, hv1, hv2⟩ : ∃ v, 0 < v ∧
      (∀ i, (z T₃).2.2 i * (1 - c * (z T₃).2.1 i) / P.θ i < v) ∧
      ∀ i, n₁ * P.γ i * Fintype.card ι / (P.θ i * (c * φ₀ * (1 - c))) < v := by
    refine ⟨∑ i, |(z T₃).2.2 i * (1 - c * (z T₃).2.1 i)| / P.θ i +
      ∑ i, n₁ * P.γ i * Fintype.card ι / (P.θ i * (c * φ₀ * (1 - c))) + 1, ?_, fun i => ?_,
      fun i => ?_⟩
    all_goals
      have hn₁ : 0 < n₁ := by rw [hn₁def]; linarith [h₁.1, h₁.2.1]
      have hs1 : 0 ≤ ∑ i, |(z T₃).2.2 i * (1 - c * (z T₃).2.1 i)| / P.θ i :=
        Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hθ j).le
      have hs2 : 0 ≤ ∑ i, n₁ * P.γ i * Fintype.card ι / (P.θ i * (c * φ₀ * (1 - c))) :=
        Finset.sum_nonneg fun j _ => by have := hγ j; have := hθ j; positivity
    · linarith
    · have h1 : (z T₃).2.2 i * (1 - c * (z T₃).2.1 i) / P.θ i ≤
          |(z T₃).2.2 i * (1 - c * (z T₃).2.1 i)| / P.θ i :=
        div_le_div_of_nonneg_right (le_abs_self _) (hθ i).le
      have h2 := Finset.single_le_sum
        (f := fun j => |(z T₃).2.2 j * (1 - c * (z T₃).2.1 j)| / P.θ j)
        (fun j _ => div_nonneg (abs_nonneg _) (hθ j).le) (Finset.mem_univ i)
      linarith
    · have h2 := Finset.single_le_sum
        (f := fun j => n₁ * P.γ j * Fintype.card ι / (P.θ j * (c * φ₀ * (1 - c))))
        (fun j _ => by have := hγ j; have := hθ j; positivity) (Finset.mem_univ i)
      linarith
  -- no `F i` reaches `v` after `T₃`
  have hclaim := forall_lt_of_deriv_neg (F := fun i t => (z t).2.2 i * (1 - c * (z t).2.1 i) /
      P.θ i) (T₀ := T₃) (v := v) (fun i t ht => hLd i t (hT₃.trans ht)) hv1 (by
    intro i t ht heq hall
    have hinv := hz.inv hP (hT₃.trans ht)
    have hWpos := hinv.2.2
    have hθi := hθ i
    -- the demand `i` is at least `θ i v`, every demand `k` at most `θ k v / (1 - c)`
    have hDi : P.θ i * v ≤ (z t).2.2 i := by
      rw [div_eq_iff hθi.ne'] at heq
      linarith [(hLD t (hT₃.trans ht) i).2]
    have hDk : ∀ k, (z t).2.2 k / P.θ k ≤ v / (1 - c) := fun k => by
      have hk := hall k
      rw [div_le_iff₀ (hθ k)] at hk
      rw [div_le_div_iff₀ (hθ k) hc1]
      nlinarith [(hLD t (hT₃.trans ht) k).1]
    have hWle : P.totalStimulus (z t).2.2 ≤ Fintype.card ι * (v / (1 - c)) := by
      calc P.totalStimulus (z t).2.2 = ∑ k, (z t).2.2 k / P.θ k := rfl
        _ ≤ ∑ _k : ι, v / (1 - c) := Finset.sum_le_sum fun k _ => hDk k
        _ = Fintype.card ι * (v / (1 - c)) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hp : (1 - c) / Fintype.card ι ≤ (z t).2.2 i / P.θ i / P.totalStimulus (z t).2.2 := by
      rw [div_le_div_iff₀ hm hWpos]
      have h1 : v ≤ (z t).2.2 i / P.θ i := by
        rw [le_div_iff₀ hθi]
        linarith
      calc (1 - c) * P.totalStimulus (z t).2.2 ≤ (1 - c) * (Fintype.card ι * (v / (1 - c))) :=
            mul_le_mul_of_nonneg_left hWle hc1.le
        _ = Fintype.card ι * v := by field_simp
        _ ≤ (z t).2.2 i / P.θ i * Fintype.card ι := by nlinarith
    -- the bound on the derivative
    obtain ⟨hNlo', hNhi'⟩ := hN t ht
    have hxge := colonyField_x_ge hP hhi hinv.1 hWpos (hφ₀le _ (hN t ht)) (hφ t ht) i
    have hcKi : c * (φ₁ + 1 + μₘ) ≤ n₀ * P.α i / 2 :=
      hcK.trans (by have := mul_le_mul_of_nonneg_left (hαle i) hn₀.le; linarith)
    have hL := L_deriv_le hn₀ hNlo' hNhi' (hinv.1.2.1 i) (x_le_one hinv.1 i)
      (hinv.1.2.2.2 i) hc hc2 hcKi (hγ i) (hα i) hxge
    have hpD : (1 - c) / Fintype.card ι * (P.θ i * v) ≤
        (z t).2.2 i / P.θ i / P.totalStimulus (z t).2.2 * (z t).2.2 i :=
      mul_le_mul hp hDi (by positivity) ((div_nonneg hc1.le hm.le).trans hp)
    have hkey : n₁ * P.γ i < c * φ₀ * ((1 - c) / Fintype.card ι * (P.θ i * v)) := by
      have hθc : 0 < P.θ i * (c * φ₀ * (1 - c)) := by positivity
      have hlv := hv2 i
      rw [div_lt_iff₀ hθc] at hlv
      have e : c * φ₀ * ((1 - c) / Fintype.card ι * (P.θ i * v)) =
          v * (P.θ i * (c * φ₀ * (1 - c))) / Fintype.card ι := by
        field_simp
      rw [e, lt_div_iff₀ hm]
      linarith
    have h3 : c * φ₀ * ((1 - c) / Fintype.card ι * (P.θ i * v)) ≤
        c * φ₀ * ((z t).2.2 i / P.θ i / P.totalStimulus (z t).2.2 * (z t).2.2 i) :=
      mul_le_mul_of_nonneg_left hpD (by positivity)
    have e2 : c * φ₀ * ((z t).2.2 i / P.θ i / P.totalStimulus (z t).2.2) * (z t).2.2 i =
        c * φ₀ * ((z t).2.2 i / P.θ i / P.totalStimulus (z t).2.2 * (z t).2.2 i) := by ring
    exact div_neg_of_neg_of_pos (by linarith) hθi)
  -- bounds before and after `T₃`
  have hbd : ∀ i, ∃ K, ∀ t ∈ Icc 0 T₃, |(z t).2.2 i| ≤ K := fun i =>
    exists_bound (continuousOn_D hz.1 i)
  choose Kb hKb using hbd
  refine ⟨∑ i, |Kb i| + ∑ i, 2 * P.θ i * v, fun t ht i => ?_⟩
  have hA : 0 ≤ ∑ i, |Kb i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB : 0 ≤ ∑ i, 2 * P.θ i * v := Finset.sum_nonneg fun i _ => by
    have := hθ i
    positivity
  rcases le_or_gt t T₃ with h | h
  · have h1 := (abs_le.1 (hKb i t ⟨ht, h⟩)).2
    have h2 : Kb i ≤ ∑ j, |Kb j| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |Kb j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    linarith
  · have hc' := hclaim t h.le i
    rw [div_lt_iff₀ (hθ i)] at hc'
    have h1 := (hLD t ht i).1
    have hD0 := (hz.inv hP ht).1.2.2.2 i
    have h3 : (z t).2.2 i ≤ 2 * P.θ i * v := by nlinarith
    have h4 : 2 * P.θ i * v ≤ ∑ j, 2 * P.θ j * v :=
      Finset.single_le_sum (f := fun j => 2 * P.θ j * v) (fun j _ => by have := hθ j; positivity)
        (Finset.mem_univ i)
    linarith

/-! ### Extinction below `N₁⁻` -/

private theorem tendsto_N_zero (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ N₁m N₁p : ℝ}
    (hμ₁ : 0 < μ₁) (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ) (h₁ : Roots P μ₁ N₁m N₁p)
    (hz : Admissible P z) (hN1 : (z 0).1 < N₁m) :
    Tendsto (fun t => (z t).1) atTop (𝓝 0) := by
  -- the colony never exceeds `N(0)`
  have hle : ∀ t, 0 ≤ t → (z t).1 ≤ (z 0).1 := fun t ht =>
    le_of_deriv_neg (t₀ := 0) (A := N₁m) ht hN1 (fun _ hu => hasDerivAt_N hz.1 hu.1)
      (fun u hu _ h2 => by
        have hinv := hz.inv hP hu.1
        have h3 := recruitment_lt_of_lt hP hs hμ₁ h₁.1.le h₁.2.1 h₁.2.2.1 h₁.2.2.2
          hinv.2.1.le h2
        have h4 := (mubar_mem hlo hhi hinv.1).1
        exact mul_neg_of_pos_of_neg hinv.2.1 (by linarith)) le_rfl
  -- recruitment stays at least `δ` below `μ₁`
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le (φ := fun N => μ₁ - P.recruitment N) (a := 0)
    (b := (z 0).1)
    (fun N hN => (continuousAt_const.sub
      (continuousAt_recruitment_of_nonneg hP hs hN.1)).continuousWithinAt)
    (fun N hN => by
      have := recruitment_lt_of_lt hP hs hμ₁ h₁.1.le h₁.2.1 h₁.2.2.1 h₁.2.2.2 hN.1
        (hN.2.trans_lt hN1)
      linarith)
  -- so `N e^{δ t}` does not increase
  have hdecay : ∀ t, 0 ≤ t → (z t).1 ≤ (z 0).1 * exp (-(δ * t)) := fun t ht => by
    have hmono := le_of_deriv_nonneg (y := fun t => -((z t).1 * exp (δ * t)))
      (y' := fun t => -((z t).1 * (P.recruitment (z t).1 - ∑ j, P.μ j * (z t).2.1 j) *
        exp (δ * t) + (z t).1 * (exp (δ * t) * δ))) ht
      (fun u hu => by
        have he : HasDerivAt (fun t => exp (δ * t)) (exp (δ * u) * δ) u := by
          simpa using ((hasDerivAt_id u).const_mul δ).exp
        exact ((hasDerivAt_N hz.1 hu.1).mul he).neg)
      (fun u hu => by
        have hinv := hz.inv hP hu.1.le
        have h1 : δ ≤ μ₁ - P.recruitment (z u).1 := hδle (z u).1 ⟨hinv.2.1.le, hle u hu.1.le⟩
        have h2 := (mubar_mem hlo hhi hinv.1).1
        have he := exp_pos (δ * u)
        have h3 : (z u).1 * (P.recruitment (z u).1 - ∑ j, P.μ j * (z u).2.1 j + δ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hinv.2.1.le (by linarith)
        have h4 : 0 ≤ -((z u).1 * (P.recruitment (z u).1 - ∑ j, P.μ j * (z u).2.1 j + δ)) *
            exp (δ * u) := mul_nonneg (by linarith) he.le
        linarith)
    simp only [mul_zero, exp_zero, mul_one] at hmono
    have he := exp_pos (δ * t)
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ he]
    linarith
  have hlim : Tendsto (fun t => (z 0).1 * exp (-(δ * t))) atTop (𝓝 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hδ)).const_mul (z 0).1
    simpa [Function.comp_def] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using (hz.inv hP ht).2.1.le
  · filter_upwards [eventually_ge_atTop 0] with t ht using hdecay t ht

/-! ### Equilibria -/

-- An equilibrium with workers has `D i = γ i / (α i x i)` and recruitment equal to the
-- allocation-weighted mortality.
theorem equilibrium_relations (hP : P.Positive) {w : ℝ × (ι → ℝ) × (ι → ℝ)}
    (hw : P.colonyField w = 0) (hN : w.1 ≠ 0) :
    P.recruitment w.1 = ∑ j, P.μ j * w.2.1 j ∧
      ∀ i, w.2.1 i ≠ 0 ∧ w.2.2 i = P.γ i / (P.α i * w.2.1 i) := by
  have h1 : w.1 * (P.recruitment w.1 - ∑ j, P.μ j * w.2.1 j) = 0 := congrArg Prod.fst hw
  have h3 : ∀ i, w.1 * (P.γ i - P.α i * w.2.1 i * w.2.2 i) = 0 := fun i =>
    congrFun (congrArg (fun z : ℝ × (ι → ℝ) × (ι → ℝ) => z.2.2) hw) i
  refine ⟨by have := (mul_eq_zero.1 h1).resolve_left hN; linarith, fun i => ?_⟩
  have h := (mul_eq_zero.1 (h3 i)).resolve_left hN
  have hγ := hP.2.2.2.2.2.1 i
  have hα := hP.2.2.2.2.2.2 i
  have hx : w.2.1 i ≠ 0 := fun hx => by
    rw [hx, mul_zero, zero_mul, sub_zero] at h
    linarith
  refine ⟨hx, ?_⟩
  rw [eq_div_iff (mul_ne_zero hα.ne' hx)]
  linarith

/-! ### The theorem -/

/-- **Basic dynamics of the response threshold colony model.** Let all parameters be positive,
`s > 1` and `0 < μ₁ ≤ μ i ≤ μₘ` for every task `i`, and let `N₁⁻ < N₁⁺` and `Nₘ⁻ < Nₘ⁺` be
positive roots of `f(·, μ₁)` and `f(·, μₘ)`, where `f(N, μ) = μ (b + N^s) - r N^(s-1)`. Then every
solution `(N, x, D)` started in the state space (`N ≥ 0`, `x` in the simplex, `D ≥ 0`) with
`N(0) > 0` and not all demands `0`:

1. stays in the state space, with `N > 0` and not all demands `0`;
2. if `N(0) > Nₘ⁻`, is bounded and satisfies `Nₘ⁺ ≤ liminf N ≤ limsup N ≤ N₁⁺` and
   `liminf D i ≥ γ i / α i` for every task `i`;
3. if `N(0) < N₁⁻`, satisfies `liminf N = 0`.

Every equilibrium with `N ≠ 0` has `x i ≠ 0` and `D i = γ i / (α i x i)` for every task `i`, and
`r N^(s-1) / (b + N^s) = ∑ j, μ j x j`.

Source: Y. Kang and G. Theraulaz, Bull. Math. Biol. 78 (2016) 879–915, numbering of
arXiv:1511.04769v1 (the version read): Section 3, Theorem 3.1 and Lemma 3.2.

Source's version: Theorem 3.1 orders the mortalities, `μ₁ ≤ ⋯ ≤ μₘ`, and assumes throughout
`f(N_c(μₘ), μₘ) < 0` and `N(0) > Nₘ⁻`, which no colony with `N(0) < N₁⁻` satisfies; Lemma 3.2 states
the equilibrium relations for every equilibrium, including those with `N = 0`, where they fail. -/
theorem basic_dynamics (hP : P.Positive) (hs : 1 < P.s) {μ₁ μₘ N₁m N₁p Nmm Nmp : ℝ}
    (hμ₁ : 0 < μ₁) (hlo : ∀ i, μ₁ ≤ P.μ i) (hhi : ∀ i, P.μ i ≤ μₘ)
    (h₁ : 0 < N₁m ∧ N₁m < N₁p ∧ P.alleeGap μ₁ N₁m = 0 ∧ P.alleeGap μ₁ N₁p = 0)
    (hₘ : 0 < Nmm ∧ Nmm < Nmp ∧ P.alleeGap μₘ Nmm = 0 ∧ P.alleeGap μₘ Nmp = 0) :
    (∀ z : ℝ → ℝ × (ι → ℝ) × (ι → ℝ), IsForwardSolution P.colonyField z → z 0 ∈ stateSpace ι →
      0 < (z 0).1 → 0 < P.totalStimulus (z 0).2.2 →
      (∀ t, 0 ≤ t → z t ∈ stateSpace ι ∧ 0 < (z t).1 ∧ 0 < P.totalStimulus (z t).2.2) ∧
      (Nmm < (z 0).1 → (∃ B, ∀ t, 0 ≤ t → ‖z t‖ ≤ B) ∧
        Nmp ≤ liminf (fun t => (z t).1) atTop ∧ limsup (fun t => (z t).1) atTop ≤ N₁p ∧
        ∀ i, P.γ i / P.α i ≤ liminf (fun t => (z t).2.2 i) atTop) ∧
      ((z 0).1 < N₁m → liminf (fun t => (z t).1) atTop = 0)) ∧
    ∀ w : ℝ × (ι → ℝ) × (ι → ℝ), P.colonyField w = 0 → w.1 ≠ 0 →
      P.recruitment w.1 = ∑ j, P.μ j * w.2.1 j ∧
        ∀ i, w.2.1 i ≠ 0 ∧ w.2.2 i = P.γ i / (P.α i * w.2.1 i) := by
  refine ⟨fun z hz h0 hN0 hW0 => ?_, fun w hw hN => equilibrium_relations hP hw hN⟩
  have hadm : Admissible P z := ⟨hz, h0, hN0, hW0⟩
  refine ⟨fun t ht => hadm.inv hP ht, fun hNm0 => ?_,
    fun hN1 => (tendsto_N_zero hP hs hμ₁ hlo hhi h₁ hadm hN1).liminf_eq⟩
  obtain ⟨BD, hBD⟩ := D_bounded hP hs hμ₁ hlo hhi h₁ hₘ hadm hNm0
  have hNle : ∀ t, 0 ≤ t → (z t).1 ≤ max (z 0).1 N₁p := fun t ht =>
    N_le hP hs hμ₁ hlo hhi h₁ hadm ht
  refine ⟨⟨max (max (z 0).1 N₁p) (max 1 BD), fun t ht => ?_⟩, ?_, ?_, fun i => ?_⟩
  · have hinv := hadm.inv hP ht
    have hr : 0 ≤ max (max (z 0).1 N₁p) (max 1 BD) :=
      zero_le_one.trans ((le_max_left 1 BD).trans (le_max_right _ _))
    rw [norm_prod_le_iff, norm_prod_le_iff]
    refine ⟨?_, (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_,
      (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_⟩
    · rw [Real.norm_eq_abs, abs_of_pos hinv.2.1]
      exact (hNle t ht).trans (le_max_left _ _)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hinv.1.2.1 i)]
      exact (x_le_one hinv.1 i).trans ((le_max_left 1 BD).trans (le_max_right _ _))
    · rw [Real.norm_eq_abs, abs_of_nonneg (hinv.1.2.2.2 i)]
      exact (hBD t ht i).trans ((le_max_right 1 BD).trans (le_max_right _ _))
  · have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun t => (z t).1) :=
      isCoboundedUnder_ge_of_eventually_le atTop (x := max (z 0).1 N₁p)
        (by filter_upwards [eventually_ge_atTop 0] with t ht using hNle t ht)
    refine le_of_forall_sub_le fun ε hε => ?_
    have hmin := min_le_left ε ((Nmp - Nmm) / 2)
    have hmin' := min_le_right ε ((Nmp - Nmm) / 2)
    obtain ⟨T, -, hT⟩ := eventually_N_ge hP hs hμ₁ hlo hhi hₘ hadm hNm0
      (ε := min ε ((Nmp - Nmm) / 2)) (lt_min hε (by linarith [hₘ.2.1]))
      (by linarith [hₘ.2.1])
    refine le_liminf_of_le hcob ?_
    filter_upwards [eventually_ge_atTop T] with t ht
    linarith [hT t ht]
  · have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun t => (z t).1) :=
      isCoboundedUnder_le_of_eventually_le atTop (x := 0)
        (by filter_upwards [eventually_ge_atTop 0] with t ht using (hadm.inv hP ht).2.1.le)
    refine le_of_forall_sub_le fun ε hε => ?_
    obtain ⟨T, -, hT⟩ := eventually_N_le hP hs hμ₁ hlo hhi h₁ hadm hε
    have : limsup (fun t => (z t).1) atTop ≤ N₁p + ε := limsup_le_of_le hcob
      (by filter_upwards [eventually_ge_atTop T] with t ht using hT t ht)
    linarith
  · have hcob : IsCoboundedUnder (· ≥ ·) atTop (fun t => (z t).2.2 i) :=
      isCoboundedUnder_ge_of_eventually_le atTop (x := BD)
        (by filter_upwards [eventually_ge_atTop 0] with t ht using hBD t ht i)
    refine le_of_forall_sub_le fun ε hε => ?_
    obtain ⟨T, -, hT⟩ := eventually_D_ge hP hs hμ₁ hlo hhi hₘ hadm hNm0 i hε
    exact le_liminf_of_le hcob (by filter_upwards [eventually_ge_atTop T] with t ht using hT t ht)

end ResponseThresholdColony

end Domains.Biology.Ecology.TaskAllocation
