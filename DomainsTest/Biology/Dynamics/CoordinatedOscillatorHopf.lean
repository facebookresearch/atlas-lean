/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CoordinatedOscillatorHopf

/-! Tests for `Domains.Biology.Dynamics.CoordinatedOscillatorHopf`.

The Neumann modes `kᵢ² = i²` on `[0, π]` and the systems with `d₁ = d₂ = 1` whose matrix
`A + F` is `[[s, 1], [-1, -s]]` (traceless): the mode `i` has the eigenvalues
`-i² ± i √(1 - s²)`, so for `|s| < 1` the Hopf spectral condition holds with `ω = √(1 - s²)`.

* `s = 0` is the original oscillator (`F = 0`, `ω = 1`), `s = 1/2` with the traceless coordinator
  `F = diag (1/2, -1/2)` has `ω = √3 / 2`.
* The hypotheses of `hopf_spectrum` and `hopf_critical_values` are satisfiable: the family
  `a₁₁ = ε` has the unique critical value `ε = 0` with and without the coordinator.
* The formula `ω² = -(a₁₂ + f₁₂)(a₂₁ + f₂₁) - ξ²` evaluates to `3/4` for the coordinated system.
-/

open Complex Filter Topology
open Domains.Biology.Dynamics.CoordinatedOscillatorHopf

namespace DomainsTest.Biology.Dynamics.CoordinatedOscillatorHopf

/-- The Neumann modes `kᵢ² = i²`. -/
private def neumann (i : ℕ) : ℝ := (i : ℝ) ^ 2

private lemma neumann_strictMono : StrictMono neumann := fun i j hij => by
  have : (i : ℝ) < j := by exact_mod_cast hij
  unfold neumann
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- The systems with `d₁ = d₂ = 1` and `A + F = [[s, 1], [-1, -s]]`. -/
private def sys (s : ℝ) : Params where
  d1 := 1
  d2 := 1
  a11 := s
  a12 := 1
  a21 := -1
  a22 := -s
  f11 := 0
  f12 := 0
  f21 := 0
  f22 := 0
  d1_nonneg := zero_le_one
  d2_nonneg := zero_le_one
  d_pos := by norm_num

private lemma sys_c1 (s k2 : ℝ) : (sys s).c1 k2 = 2 * k2 := by
  simp only [Params.c1, sys]
  ring

private lemma sys_c0 (s k2 : ℝ) : (sys s).c0 k2 = k2 ^ 2 + (1 - s ^ 2) := by
  simp only [Params.c0, sys]
  ring

/-- For `|s| < 1`, the system satisfies the Hopf spectral condition with `ω = √(1 - s²)`. -/
private lemma isHopfPair_sys {s : ℝ} (hs : s ^ 2 < 1) :
    (sys s).IsHopfPair neumann (Real.sqrt (1 - s ^ 2)) := by
  have hpos : 0 < 1 - s ^ 2 := by linarith
  have hω : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
  push_cast at hsq
  refine ⟨hω, (Params.mem_spectrum_iff _ _ _).2 ⟨0, ?_⟩, (Params.mem_spectrum_iff _ _ _).2 ⟨0, ?_⟩,
    fun l hl h1 h2 => ?_⟩
  · simp only [sys_c1, sys_c0, neumann]
    push_cast
    linear_combination ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq - hsq
  · simp only [sys_c1, sys_c0, neumann]
    push_cast
    linear_combination ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq - hsq
  · obtain ⟨i, hi⟩ := (Params.mem_spectrum_iff _ _ _).1 hl
    simp only [sys_c1, sys_c0, neumann] at hi
    push_cast at hi
    have key : (l + ((i : ℂ) ^ 2 - ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) * I)) *
        (l + ((i : ℂ) ^ 2 + ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) * I)) = 0 := by
      linear_combination hi + hsq - (((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
    have hi0 : i ≠ 0 := by
      rintro rfl
      rcases mul_eq_zero.1 key with h | h
      · exact h1 (by linear_combination h)
      · exact h2 (by linear_combination h)
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi0
    have hre : l.re = -((i : ℝ) ^ 2) := by
      rcases mul_eq_zero.1 key with h | h
      · have hl : l = -((i : ℂ) ^ 2) + ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) * I := by
          linear_combination h
        rw [hl]
        simp [pow_two]
      · have hl : l = -((i : ℂ) ^ 2) - ((Real.sqrt (1 - s ^ 2) : ℝ) : ℂ) * I := by
          linear_combination h
        rw [hl]
        simp [pow_two]
    rw [hre]
    nlinarith

/-- The Hopf spectral condition depends only on `c₁` and `c₀`. -/
private lemma isHopfPair_congr {p q : Params} (h1 : ∀ k, p.c1 k = q.c1 k)
    (h0 : ∀ k, p.c0 k = q.c0 k) {ω : ℝ} : p.IsHopfPair neumann ω → q.IsHopfPair neumann ω := by
  have hs : p.spectrum neumann = q.spectrum neumann := by
    ext l
    simp only [Params.mem_spectrum_iff, h1, h0]
  intro h
  rw [Params.IsHopfPair, ← hs]
  exact h

/-- The original oscillator, `s = 0`: the Hopf pair is `± i` and `c₁(k₀) = 0`, `c₀(k₀) = 1`. -/
example : (sys 0).c1 (neumann 0) = 0 ∧ (sys 0).c0 (neumann 0) = 1 := by
  have h := (sys 0).hopf_spectrum neumann_strictMono (isHopfPair_sys (s := 0) (by norm_num))
  refine ⟨h.2.1, ?_⟩
  rw [h.2.2]
  simp

/-- The coordinated oscillator `F = diag (1/2, -1/2)`: `ω² = 3/4`. -/
example : ((sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2)).omegaSq 0 = 3 / 4 := by
  simp only [Params.omegaSq, Params.xi, Params.withCoordinator, sys]
  norm_num

/-- With the traceless coordinator the roots of the quadratic of the mode `k₀ = 0` are
`μ ± i ω = ± i √3 / 2` (`μ = 0`). -/
example (l : ℂ) :
    l ^ 2 + (((sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2)).c1 0 : ℂ) * l +
        (((sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2)).c0 0 : ℂ) = 0 ↔
      l = (((sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2)).mu 0 : ℂ) +
          (Real.sqrt (((sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2)).omegaSq 0) : ℂ) * I ∨
        l = (((sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2)).mu 0 : ℂ) -
          (Real.sqrt (((sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2)).omegaSq 0) : ℂ) * I := by
  refine Params.eigenvalues_iff _ (by simp [Params.withCoordinator, sys]; norm_num) 0 ?_ l
  simp only [Params.omegaSq, Params.xi, Params.withCoordinator, sys]
  norm_num

/-- The coordinated system `A + F = [[1/2, 1], [-1, -1/2]]` satisfies the Hopf spectral condition
with `ω = √(1 - (1/2)²)`, as `sys (1/2)`: they have the same `c₁` and `c₀`. -/
private lemma isHopfPair_coord :
    ((sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2)).IsHopfPair neumann
      (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)) := by
  refine isHopfPair_congr (p := sys (1 / 2)) (fun k => ?_) (fun k => ?_)
    (isHopfPair_sys (s := 1 / 2) (by norm_num))
  · simp only [Params.c1, Params.withCoordinator, sys]
    ring
  · simp only [Params.c0, Params.withCoordinator, sys]
    ring

/-- The family `a₁₁ = ε`: the Hopf trace condition `c₁(k₀) = -ε = 0` has the unique solution
`ε = 0`, with and without the coordinator `diag (1/2, -1/2)`; the critical value is the same,
as the coordinator is traceless (`hopf_critical_values`). -/
example : (0 : ℝ) = 0 ↔ (1 / 2 : ℝ) + (-1 / 2) = 0 := by
  have h := Params.hopf_critical_values neumann_strictMono
    (fun ε => { sys 0 with a11 := ε }) (1 / 2) 0 0 (-1 / 2)
    (ε₀ := 0) (ε₁ := 0) (ω₀ := Real.sqrt (1 - (0 : ℝ) ^ 2))
    (ω₁ := Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))
    (fun ε ε' h h' => by
      simp [Params.c1, Params.withCoordinator, sys, neumann] at h h'
      linarith)
    (isHopfPair_congr (p := sys 0) (fun k => by simp [Params.c1, Params.withCoordinator, sys])
      (fun k => by simp [Params.c0, Params.withCoordinator, sys])
      (isHopfPair_sys (s := 0) (by norm_num)))
    (isHopfPair_congr (p := (sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2))
      (fun k => by simp [Params.c1, Params.withCoordinator, sys])
      (fun k => by simp [Params.c0, Params.withCoordinator, sys]) isHopfPair_coord)
  exact h

/-- The set form of Theorem 1: for the family `a₁₁ = ε`, the zeros of `c₁(k₀)` are the same with
and without the coordinator `diag (1/2, -1/2)`, because it is traceless
(`hopf_critical_set`); with the non-traceless coordinator `diag (1, 0)` they differ. -/
example : (∀ ε : ℝ, (({ sys 0 with a11 := ε } : Params).withCoordinator (1 / 2) 0 0
        (-1 / 2)).c1 (neumann 0) = 0 ↔
      (({ sys 0 with a11 := ε } : Params).withCoordinator 0 0 0 0).c1 (neumann 0) = 0) ↔
    (1 / 2 : ℝ) + (-1 / 2) = 0 :=
  Params.hopf_critical_set neumann_strictMono (fun ε => { sys 0 with a11 := ε }) (1 / 2) 0 0
    (-1 / 2) (ε₀ := 0) (ω₀ := Real.sqrt (1 - (0 : ℝ) ^ 2))
    (isHopfPair_congr (p := sys 0) (fun k => by simp [Params.c1, Params.withCoordinator, sys])
      (fun k => by simp [Params.c0, Params.withCoordinator, sys])
      (isHopfPair_sys (s := 0) (by norm_num)))

example : ¬ (∀ ε : ℝ, (({ sys 0 with a11 := ε } : Params).withCoordinator 1 0 0 0).c1
        (neumann 0) = 0 ↔
      (({ sys 0 with a11 := ε } : Params).withCoordinator 0 0 0 0).c1 (neumann 0) = 0) := by
  intro h
  have h2 := (Params.hopf_critical_set neumann_strictMono (fun ε => { sys 0 with a11 := ε }) 1 0 0 0
    (ε₀ := 0) (ω₀ := Real.sqrt (1 - (0 : ℝ) ^ 2))
    (isHopfPair_congr (p := sys 0) (fun k => by simp [Params.c1, Params.withCoordinator, sys])
      (fun k => by simp [Params.c0, Params.withCoordinator, sys])
      (isHopfPair_sys (s := 0) (by norm_num)))).1 h
  norm_num at h2

/-- Near `ε = 0` the eigenvalues of the lowest mode of the coordinated family `a₁₁ = ε` are
`μ(ε) ± i ω(ε)` with `ω(ε)² > 0` (`eventually_eigenvalues_iff`; the hypotheses are satisfiable). -/
example : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (({ sys 0 with a11 := ε } : Params).withCoordinator (1 / 2) 0 0
      (-1 / 2)).omegaSq (neumann 0) := by
  have h := Params.eventually_eigenvalues_iff neumann_strictMono
    (fun ε => ({ sys 0 with a11 := ε } : Params).withCoordinator (1 / 2) 0 0 (-1 / 2))
    (ε₀ := 0) (ω := Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))
    (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Params.withCoordinator, sys] <;>
        first | exact continuousAt_const | exact continuousAt_id)
    (fun ε => by simp [Params.withCoordinator, sys]; norm_num)
    (isHopfPair_congr (p := (sys 0).withCoordinator (1 / 2) 0 0 (-1 / 2))
      (fun k => by simp [Params.c1, Params.withCoordinator, sys])
      (fun k => by simp [Params.c0, Params.withCoordinator, sys]) isHopfPair_coord)
  exact h.mono fun ε hε => hε.1

end DomainsTest.Biology.Dynamics.CoordinatedOscillatorHopf
