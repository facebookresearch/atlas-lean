/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRLimits

/-!
# The stopping index

For `0 < θ < 1` and `X₀` half-edges, `selJ X₀ θ` is the first number of firings `J` with
`2 J + 3 ≤ X₀` and `π₁(J) ≤ θ`. When `θ² X₀ ≥ 5` it exists and (`selJ_spec`), writing
`η = 1 / (θ² X₀ - 1)` and `a_J = X₀ - 2 J`,

* `θ (1 - η) ≤ π₁(J) ≤ θ`,
* `θ² X₀ (1 - η)² ≤ a_J ≤ θ² X₀ (1 + 1 / (a_J - 2))`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset

open scoped Classical in
/-- **The stopping index.** For `X₀ ∈ ℕ` and `θ ∈ ℝ`, the least `J ∈ ℕ` with `2 J + 3 ≤ X₀` and
`π_1(J) ≤ θ`, where `π_1(J) = survProd X₀ 1 J`, or `0` if there is no such `J`.

Source: introduced here, for the proof of the small-outbreak theorem. -/
noncomputable def selJ (X₀ : ℕ) (θ : ℝ) : ℕ :=
  if h : ∃ J, 2 * J + 3 ≤ X₀ ∧ survProd X₀ 1 J ≤ θ then Nat.find h else 0

private theorem exists_selJ {X₀ : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hX : 5 ≤ θ ^ 2 * X₀) :
    ∃ J, 2 * J + 3 ≤ X₀ ∧ survProd X₀ 1 J ≤ θ := by
  set J₀ := ⌈(1 - θ ^ 2) * X₀ / 2⌉₊
  have hX0 : (0 : ℝ) < X₀ := by nlinarith
  have hθ2 : θ ^ 2 < 1 := by nlinarith
  have hc1 : ((1 - θ ^ 2) * X₀ / 2 : ℝ) ≤ J₀ := Nat.le_ceil _
  have hc2 : (J₀ : ℝ) < (1 - θ ^ 2) * X₀ / 2 + 1 :=
    Nat.ceil_lt_add_one (by apply div_nonneg _ (by norm_num); nlinarith)
  have hJ : 2 * J₀ + 3 ≤ X₀ := by
    have : (2 * J₀ + 3 : ℝ) ≤ X₀ := by nlinarith
    exact_mod_cast this
  refine ⟨J₀, hJ, ?_⟩
  have hsq := sq_survProd_one_le (X₀ := X₀) (j := J₀) (by exact_mod_cast hX0) (by omega)
  have hpos : 0 < survProd X₀ 1 J₀ := survProd_pos (by
    have : ((2 * J₀ + 3 : ℕ) : ℝ) ≤ X₀ := by exact_mod_cast hJ
    push_cast at this ⊢; linarith)
  have h2 : ((X₀ : ℝ) - 2 * J₀) / X₀ ≤ θ ^ 2 := by
    rw [div_le_iff₀ hX0]; nlinarith
  have : survProd X₀ 1 J₀ ^ 2 ≤ θ ^ 2 := hsq.trans h2
  nlinarith [sq_nonneg (survProd X₀ 1 J₀ - θ)]

/-- **Bounds at the stopping index.** Let `X₀ ∈ ℕ` and `θ ∈ (0, 1)` with `θ² X₀ ≥ 5`, and write
`J = selJ X₀ θ`, `π_1(J) = survProd X₀ 1 J` and `η = 1 / (θ² X₀ - 1)`. Then `2 J + 3 ≤ X₀`,
`θ (1 - η) ≤ π_1(J) ≤ θ` and `θ² X₀ (1 - η)² ≤ X₀ - 2 J ≤ θ² X₀ (1 + 1 / (X₀ - 2 J - 2))`.

Source: derived here. -/
theorem selJ_spec {X₀ : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hX : 5 ≤ θ ^ 2 * X₀) :
    2 * selJ X₀ θ + 3 ≤ X₀ ∧ survProd X₀ 1 (selJ X₀ θ) ≤ θ ∧
      θ * (1 - 1 / (θ ^ 2 * X₀ - 1)) ≤ survProd X₀ 1 (selJ X₀ θ) ∧
      θ ^ 2 * X₀ * (1 - 1 / (θ ^ 2 * X₀ - 1)) ^ 2 ≤ (X₀ : ℝ) - 2 * selJ X₀ θ ∧
      (X₀ : ℝ) - 2 * selJ X₀ θ ≤
        θ ^ 2 * X₀ * (1 + 1 / ((X₀ : ℝ) - 2 * selJ X₀ θ - 2)) := by
  classical
  have hex := exists_selJ hθ0 hθ1 hX
  have hsel : selJ X₀ θ = Nat.find hex := by simp [selJ, hex]
  set J := selJ X₀ θ with hJdef
  have hspec := Nat.find_spec hex
  rw [← hsel] at hspec
  obtain ⟨hJ3, hπ⟩ := hspec
  have hX0 : (0 : ℝ) < X₀ := by nlinarith
  have hJpos : 1 ≤ J := by
    by_contra h0
    push Not at h0
    have : J = 0 := by omega
    rw [this, survProd_zero] at hπ
    linarith
  have hmin : θ < survProd X₀ 1 (J - 1) := by
    have := Nat.find_min hex (show J - 1 < Nat.find hex by omega)
    push Not at this
    exact this (by omega)
  set η : ℝ := 1 / (θ ^ 2 * X₀ - 1)
  have hη0 : 0 ≤ η := by simp only [η]; apply div_nonneg zero_le_one; linarith
  have hη1 : η ≤ 1 / 4 := by
    simp only [η]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- the free half-edges one firing earlier
  have hsq' := sq_survProd_one_le (X₀ := X₀) (j := J - 1) (by exact_mod_cast (by omega : 0 < X₀))
    (by omega)
  have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by rw [Nat.cast_sub hJpos, Nat.cast_one]
  rw [hcast] at hsq'
  set a' : ℝ := (X₀ : ℝ) - 2 * ((J : ℝ) - 1)
  have ha' : θ ^ 2 * X₀ < a' := by
    have h1 : θ ^ 2 < survProd X₀ 1 (J - 1) ^ 2 := by nlinarith
    have h2 : survProd X₀ 1 (J - 1) ^ 2 * X₀ ≤ a' := by
      rwa [le_div_iff₀ hX0] at hsq'
    nlinarith
  have hstep : survProd X₀ 1 J = survProd X₀ 1 (J - 1) * (1 - 1 / (a' - 1)) := by
    conv_lhs => rw [show J = J - 1 + 1 by omega]
    rw [survProd_succ, hcast]
    simp only [a', Nat.cast_one]
  have hfac : 1 - η ≤ 1 - 1 / (a' - 1) := by
    have : 1 / (a' - 1) ≤ η := by
      simp only [η]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hlow : θ * (1 - η) ≤ survProd X₀ 1 J := by
    rw [hstep]
    exact mul_le_mul hmin.le hfac (by linarith) (by linarith)
  have hJr : ((2 * J + 3 : ℕ) : ℝ) ≤ X₀ := by exact_mod_cast hJ3
  push_cast at hJr
  have hsqJ := sq_survProd_one_le (X₀ := X₀) (j := J) (by exact_mod_cast (by omega : 0 < X₀))
    (by omega)
  have hup := div_le_sq_survProd_one (X₀ := X₀) (j := J) hJ3
  have hπ0 : 0 ≤ θ * (1 - η) := mul_nonneg hθ0.le (by linarith)
  refine ⟨hJ3, hπ, hlow, ?_, ?_⟩
  · have h1 : (θ * (1 - η)) ^ 2 ≤ survProd X₀ 1 J ^ 2 := pow_le_pow_left₀ hπ0 hlow 2
    have h2 : survProd X₀ 1 J ^ 2 * X₀ ≤ (X₀ : ℝ) - 2 * J := by rwa [le_div_iff₀ hX0] at hsqJ
    nlinarith
  · have hπsq : survProd X₀ 1 J ^ 2 ≤ θ ^ 2 :=
      pow_le_pow_left₀ (le_trans hπ0 hlow) hπ 2
    have hpos : 0 ≤ 1 + 1 / ((X₀ : ℝ) - 2 * J - 2) := by
      have : 0 ≤ 1 / ((X₀ : ℝ) - 2 * J - 2) := by apply div_nonneg zero_le_one; linarith
      linarith
    rw [div_le_iff₀ hX0] at hup
    calc (X₀ : ℝ) - 2 * J ≤ survProd X₀ 1 J ^ 2 * (1 + 1 / ((X₀ : ℝ) - 2 * J - 2)) * X₀ := hup
      _ ≤ θ ^ 2 * (1 + 1 / ((X₀ : ℝ) - 2 * J - 2)) * X₀ := by gcongr
      _ = θ ^ 2 * X₀ * (1 + 1 / ((X₀ : ℝ) - 2 * J - 2)) := by ring

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
