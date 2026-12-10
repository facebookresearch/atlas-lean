/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Barriers on a band below or above a level

Barrier arguments for a scalar function `y` that ask for a sign of `y'` only on a band beside a
level, not at the level itself:

* if `m ≤ y(t₀)` and `y' > 0` at every time in `[t₀, T]` where `a < y < m`, for some `a < m`, then
  `m ≤ y(T)`; symmetrically for an upper level;
* at the first time `τ > t₀` at which `y` reaches a level `v` from below, `y'(τ) ≥ 0`;
* finitely many functions that start below `v`, and decrease at every time at which one of them
  equals `v` while none exceeds `v`, stay below `v`.

Mathlib's `image_le_of_deriv_right_lt_deriv_boundary` asks for the strict inequality at the level
itself. Here `y'` may vanish at the level: in a population model with an Allee effect, a density
with `y' = c (y - a) (m - y)` increases on `(a, m)`, and the first statement keeps it at least `m`
once it is there.

## Main results

* `le_of_band_deriv_pos`, `le_of_band_deriv_neg`: the barriers below and above a level.
* `deriv_nonneg_of_first_hit`: the sign of the derivative at a first hitting time.
* `forall_lt_of_deriv_neg_at_max`: the barrier for finitely many functions.

## Implementation notes

For `le_of_band_deriv_pos`, after the last time `σ` in `[t₀, T]` at which `y ≥ m`, `y < m`, and by
continuity `y > a` just after `σ`; there `y' > 0`, so `y` does not decrease, against
`y(σ) ≥ m > y`. For `forall_lt_of_deriv_neg_at_max`, at the first time at which some function
reaches `v` (the infimum of a finite union of closed sets), every function is at most `v`, and the
one at `v` has a nonnegative derivative by `deriv_nonneg_of_first_hit`, against the hypothesis.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.Analysis.ODE.BandBarrier

-- A function with nonnegative derivative on the interior of `[a, b]`, continuous on `[a, b]`,
-- does not decrease there.
private theorem le_of_deriv_nonneg {y y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t) (h : ∀ t ∈ Ioo a b, 0 ≤ y' t) : y a ≤ y b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht ⊢
      exact (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact h t ht) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **A barrier on a band below a level.** Let $y, y' : \mathbb{R} \to \mathbb{R}$, $t_0 \le T$
and $a < m$, with $y$ having derivative $y'(t)$ at every $t \in [t_0, T]$. If $0 < y'(t)$ at
every $t \in [t_0, T]$ with $a < y(t) < m$, and $m \le y(t_0)$, then $m \le y(T)$.

Source: derived here. -/
theorem le_of_band_deriv_pos {y y' : ℝ → ℝ} {t₀ T a m : ℝ} (hT : t₀ ≤ T) (ham : a < m)
    (hd : ∀ t ∈ Icc t₀ T, HasDerivAt y (y' t) t)
    (hpos : ∀ t ∈ Icc t₀ T, a < y t → y t < m → 0 < y' t) (hy0 : m ≤ y t₀) : m ≤ y T := by
  -- After the last time in `[t₀, T]` at which `y ≥ m`, `y` would have to fall below `m` through
  -- the band `(a, m)`, where it increases.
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

/-- **A barrier on a band above a level.** Let $y, y' : \mathbb{R} \to \mathbb{R}$, $t_0 \le T$
and $M < A$, with $y$ having derivative $y'(t)$ at every $t \in [t_0, T]$. If $y'(t) < 0$ at
every $t \in [t_0, T]$ with $M < y(t) < A$, and $y(t_0) \le M$, then $y(T) \le M$.

Source: derived here. -/
theorem le_of_band_deriv_neg {y y' : ℝ → ℝ} {t₀ T M A : ℝ} (hT : t₀ ≤ T) (hMA : M < A)
    (hd : ∀ t ∈ Icc t₀ T, HasDerivAt y (y' t) t)
    (hneg : ∀ t ∈ Icc t₀ T, M < y t → y t < A → y' t < 0) (hy0 : y t₀ ≤ M) : y T ≤ M := by
  -- Apply `le_of_band_deriv_pos` to `-y`.
  have := le_of_band_deriv_pos (y := fun t => -y t) (y' := fun t => -y' t) (a := -A) (m := -M) hT
    (by linarith) (fun t ht => (hd t ht).neg)
    (fun t ht h1 h2 => by have := hneg t ht (by linarith) (by linarith); linarith) (by linarith)
  linarith

/-- **The derivative at a first hitting time.** Let $y : \mathbb{R} \to \mathbb{R}$ have
derivative $d$ at $\tau$, and let $t_0 < \tau$ and $v \in \mathbb{R}$. If $y(t) < v$ at every
$t \in [t_0, \tau)$ and $y(\tau) = v$, then $0 \le d$.

Source: derived here. -/
theorem deriv_nonneg_of_first_hit {y : ℝ → ℝ} {d t₀ τ v : ℝ} (hτ : t₀ < τ)
    (hd : HasDerivAt y d τ) (hbelow : ∀ t ∈ Ico t₀ τ, y t < v) (hτv : y τ = v) : 0 ≤ d := by
  -- The difference quotients of `y` at `τ` from the left are nonnegative.
  refine ge_of_tendsto hd.tendsto_slope_zero_left ?_
  have : ∀ᶠ h in 𝓝[<] (0 : ℝ), t₀ - τ < h := by
    filter_upwards [Ioo_mem_nhdsLT (show t₀ - τ < 0 by linarith)] with h hh using hh.1
  filter_upwards [this, self_mem_nhdsWithin] with h h1 h2
  have h2' : h < 0 := h2
  have hy : y (τ + h) < v := hbelow _ ⟨by linarith, by linarith⟩
  have : 0 ≤ h⁻¹ * (y (τ + h) - y τ) := by
    rw [hτv]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 h2'.le) (by linarith)
  simpa [smul_eq_mul] using this

/-- **A barrier for finitely many functions.** Let $\iota$ be finite,
$F, F' : \iota \to \mathbb{R} \to \mathbb{R}$ and $T_0, v \in \mathbb{R}$, with each $F_i$ having
derivative $F'_i(t)$ at every $t \ge T_0$. If $F_i(T_0) < v$ for every $i$, and $F'_i(t) < 0$ at
every $t \ge T_0$ with $F_i(t) = v$ and $F_k(t) \le v$ for every $k$, then $F_i(t) < v$ for every
$i$ and every $t \ge T_0$.

Source: derived here. -/
theorem forall_lt_of_deriv_neg_at_max {ι : Type*} [Finite ι] {F F' : ι → ℝ → ℝ} {T₀ v : ℝ}
    (hd : ∀ i, ∀ t, T₀ ≤ t → HasDerivAt (F i) (F' i t) t) (h0 : ∀ i, F i T₀ < v)
    (hneg : ∀ i, ∀ t, T₀ ≤ t → F i t = v → (∀ k, F k t ≤ v) → F' i t < 0) :
    ∀ t, T₀ ≤ t → ∀ i, F i t < v := by
  -- At the first time at which some `F i` reaches `v`, its derivative would be nonnegative by
  -- `deriv_nonneg_of_first_hit`.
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
  have hd' := deriv_nonneg_of_first_hit hT₀τ (hd i₂ _ hτ1) (fun t ht => hbefore t ht i₂) heq
  exact absurd (hneg i₂ _ hτ1 heq hat) (not_lt.2 hd')

end MathlibExt.Analysis.ODE.BandBarrier
