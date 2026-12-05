/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NPIAdherence

/-!
# Tests for the coupled SIRS–replicator model of NPI adherence

Witnesses that the hypotheses of every clause of `coupled_sirs_replicator_npi_adherence` are
satisfiable, with `γ = μ = 1`, `δ = 2`, `p = 1/2` and `ξ = 1`:

* `β = 1/2` (`R₀ = 1/4 < 1`): the disease-free equilibrium `(1, 0, 0)` is locally asymptotically
  stable;
* `β = 8` (`R₀ = 4`, `p R₀ = 2`), for which `E₀ = (1/4, 9/16, 0)`, `E₁ = (1/2, 3/8, 1)` and the
  threshold of `c / ξ` is `9/4`:
  * `c = 1` (below the threshold): the partial-adherence equilibrium `(3/7, 3/7, 5/6)` exists, is
    a constant solution and is locally asymptotically stable, while `E₀` and `E₁` are unstable;
  * `c = 9/4` (at the threshold, where `xₘ = 0` and `E₀` is not hyperbolic): `E₀` is Lyapunov
    stable and attracting for the solutions starting in the feasible region;
  * `c = 3` (above the threshold): `xₘ = -1/2 < 0` and `E₀` is again stable;
* with vaccination `q = 1/2`, `ν = 1` and `β = 8`: `S⁰ = 5/8`, `R₀ S⁰ = 5/2 > 1`, the
  no-adherence endemic equilibrium `(1/4, 3/8, 0)` and the partial-adherence equilibrium
  `(5/16, 5/16, 2/5)`.

Also: a feasible solution from `exists_isSolution`, the equal payoffs `π_N = π_A = -2` at the
partial-adherence equilibrium, the replicator form of a constant adherence share at a rest point of
the game, and the dependence on `c / ξ` only.
-/

open Set Filter Topology
open scoped Matrix

namespace DomainsTest.Biology.Epidemiology.NPIAdherence

open Domains.Biology.Epidemiology.NPIAdherence

/-- A feasible solution of the model without vaccination from `(1/2, 1/4, 1/2)`, for `β = 8`,
`γ = μ = 1`, `δ = 2`, `p = 1/2`, `ξ = c = 1`. -/
example : ∃ S I x : ℝ → ℝ, S 0 = 1 / 2 ∧ I 0 = 1 / 4 ∧ x 0 = 1 / 2 ∧
    IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 S I x ∧
    ∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t ∧ S t + I t ≤ 1 ∧ 0 ≤ x t ∧ x t ≤ 1 :=
  exists_isSolution (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At the partial-adherence equilibrium `(3/7, 3/7, 5/6)` for `β = 8`, `ξ = c = 1`, `p = 1/2`,
transmission is scaled by `b(5/6) = 7/12` and both strategies earn `-2`:
`π_N = -β I ξ b(x) = -2` and `π_A = p π_N - c = -2`. -/
example : transmissionFactor (1 / 2) (5 / 6) = 7 / 12 ∧
    payoffNonadherent 8 1 (1 / 2) (3 / 7) (5 / 6) = -2 ∧
    payoffAdherent 8 1 (1 / 2) 1 (3 / 7) (5 / 6) = -2 := by
  norm_num [transmissionFactor, payoffAdherent, payoffNonadherent]

/-- The partial-adherence equilibrium `(3/7, 3/7, 5/6)` for `β = 8`, `γ = μ = 1`, `δ = 2`,
`p = 1/2`, `ξ = c = 1` is a constant solution: there `b(x) = 7/12`, `b β S = γ + μ = 2` and the
payoff difference `π_A - π_N` vanishes. -/
example :
    IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 (fun _ => 3 / 7) (fun _ => 3 / 7) (fun _ => 5 / 6) := by
  refine ⟨fun t _ => ?_, fun t _ => ?_, fun t _ => ?_⟩
  · convert hasDerivAt_const t (3 / 7 : ℝ) using 1
    norm_num [transmissionFactor]
  · convert hasDerivAt_const t (3 / 7 : ℝ) using 1
    norm_num [transmissionFactor]
  · convert hasDerivAt_const t (5 / 6 : ℝ) using 1
    norm_num [payoffAdherent, payoffNonadherent]

/-- Below the threshold (`c = 1 < 9/4`), the partial-adherence equilibrium `(3/7, 3/7, 5/6)` is
locally asymptotically stable. -/
example :
    (∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 S I x →
      dist (S 0, I 0, x 0) (3 / 7, 3 / 7, 5 / 6) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (3 / 7, 3 / 7, 5 / 6) < ε) ∧
    ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 S I x →
      dist (S 0, I 0, x 0) (3 / 7, 3 / 7, 5 / 6) < η →
        Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 (3 / 7, 3 / 7, 5 / 6)) := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h3, -⟩ := h
  have := (h3 (by norm_num) (by norm_num)).1
  norm_num at this ⊢
  exact this

/-- Below the threshold (`c = 1`), the no-adherence endemic equilibrium `E₀ = (1/4, 9/16, 0)` and
the full-adherence one `E₁ = (1/2, 3/8, 1)` (`p R₀ = 2 > 1`) are unstable: not Lyapunov stable
for the solutions starting in the feasible region. -/
example :
    (¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (1 / 4, 9 / 16, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (1 / 4, 9 / 16, 0) < ε) ∧
    ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (1 / 2, 3 / 8, 1) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (1 / 2, 3 / 8, 1) < ε := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h3, -⟩ := h
  have h3' := h3 (by norm_num) (by norm_num)
  have h0 := h3'.2.1
  have h1 := h3'.2.2 (by norm_num)
  norm_num at h0 h1 ⊢
  exact ⟨h0, h1⟩

/-- Below the threshold (`c = 1`), a partial-adherence equilibrium exists in the feasible region,
and the existence criterion `0 < xₘ < 1` holds. -/
example : ∃ S I x : ℝ, 0 < I ∧ 0 < x ∧ x < 1 ∧
    (0 ≤ S ∧ 0 ≤ I ∧ S + I ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1) ∧
    IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 (fun _ => S) (fun _ => I) (fun _ => x) := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := h
  have := h2.2 (by norm_num)
  simpa using this

/-- At the threshold (`c = 9/4 = (R₀ - 1) (1 - p) (γ + μ) (μ + δ) / (γ + μ + δ)`), where
`xₘ = 0` and `E₀ = (1/4, 9/16, 0)` is not hyperbolic, `E₀` is Lyapunov stable and attracting for
the solutions starting in the feasible region. -/
example :
    (∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 (9 / 4) 0 0 S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (1 / 4, 9 / 16, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (1 / 4, 9 / 16, 0) < ε) ∧
    ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 (9 / 4) 0 0 S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (1 / 4, 9 / 16, 0) < η →
        Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 (1 / 4, 9 / 16, 0)) := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 9 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, -⟩ := h
  have h4' := h4 (by norm_num)
  have hthr : (8 / (1 + 1) - 1) * (1 - 1 / 2) * (1 + 1) * (1 + 2) / (1 + 1 + 2) ≤
      (9 / 4 : ℝ) / 1 := by norm_num
  have hs := h4'.1.2 hthr
  have ha := h4'.2.1 hthr
  norm_num at hs ha ⊢
  exact ⟨hs, ha⟩

/-- At the threshold (`c = 9/4`) the partial-adherence formula gives `xₘ = 0`, and the threshold
inequality holds with equality. -/
example :
    1 / (1 - 1 / 2) * (1 - (1 + 1) / (8 * ((1 - 1 / 2) * (1 + 1) * 1 / (9 / 4) *
      ((1 + 2) / ((1 - 1 / 2) * (1 + 1) * (1 + 2) * 1 / (9 / 4) + 1 + 1 + 2))))) = (0 : ℝ) ∧
    (8 / (1 + 1) - 1) * (1 - 1 / 2) * (1 + 1) * (1 + 2) / (1 + 1 + 2) = (9 / 4 : ℝ) / 1 := by
  norm_num

/-- Above the threshold (`c = 3`), `xₘ = -1/2 < 0` and `E₀ = (1/4, 9/16, 0)` is Lyapunov stable
for the solutions starting in the feasible region. -/
example :
    1 / (1 - 1 / 2) * (1 - (1 + 1) / (8 * ((1 - 1 / 2) * (1 + 1) * 1 / 3 *
      ((1 + 2) / ((1 - 1 / 2) * (1 + 1) * (1 + 2) * 1 / 3 + 1 + 1 + 2))))) = (-1 / 2 : ℝ) ∧
    ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 3 0 0 S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (1 / 4, 9 / 16, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (1 / 4, 9 / 16, 0) < ε := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, -⟩ := h
  have hs := (h4 (by norm_num)).1.2 (by norm_num)
  refine ⟨by norm_num, ?_⟩
  norm_num at hs ⊢
  exact hs

/-- For `β = 1/2` (`R₀ = 1/4 < 1`), the disease-free equilibrium `(1, 0, 0)` is locally
asymptotically stable. -/
example :
    (∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution (1 / 2) 1 1 2 (1 / 2) 1 1 0 0 S I x →
      dist (S 0, I 0, x 0) (1, 0, 0) < η → ∀ t, 0 ≤ t → dist (S t, I t, x t) (1, 0, 0) < ε) ∧
    ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution (1 / 2) 1 1 2 (1 / 2) 1 1 0 0 S I x →
      dist (S 0, I 0, x 0) (1, 0, 0) < η →
        Tendsto (fun t => (S t, I t, x t)) atTop (𝓝 (1, 0, 0)) := by
  have h := coupled_sirs_replicator_npi_adherence (β := 1 / 2) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, h1, -⟩ := h
  have := h1 (by norm_num)
  simpa using this

/-- For `β = 8` (`R₀ = 4 > 1`), both disease-free equilibria `(1, 0, 0)` and `(1, 0, 1)` are
unstable. -/
example :
    (¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (1, 0, 0) < η → ∀ t, 0 ≤ t → dist (S t, I t, x t) (1, 0, 0) < ε) ∧
    ¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 1 0 0 S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (1, 0, 1) < η → ∀ t, 0 ≤ t → dist (S t, I t, x t) (1, 0, 1) < ε := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, -, h2, h3, -⟩ := h
  have h2' := h2 (by norm_num)
  norm_num at h2' h3 ⊢
  exact ⟨h2', h3⟩

/-- With vaccination `q = 1/2`, `ν = 1` (`β = 8`): `S⁰ = 5/8`, `R₀ S⁰ = 5/2 > 1`, so `(5/8, 0, 0)`
is unstable; `(1/4, 3/8, 0)` is the no-adherence endemic equilibrium; and `(5/16, 5/16, 2/5)` is
the partial-adherence one. -/
example :
    (¬ ∀ ε > 0, ∃ η > 0, ∀ S I x : ℝ → ℝ, IsSolution 8 1 1 2 (1 / 2) 1 1 (1 / 2) 1 S I x →
      (0 ≤ S 0 ∧ 0 ≤ I 0 ∧ S 0 + I 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 0 ≤ 1) →
      dist (S 0, I 0, x 0) (5 / 8, 0, 0) < η →
        ∀ t, 0 ≤ t → dist (S t, I t, x t) (5 / 8, 0, 0) < ε) ∧
    IsSolution 8 1 1 2 (1 / 2) 1 1 (1 / 2) 1 (fun _ => 1 / 4) (fun _ => 3 / 8) (fun _ => 0) ∧
    IsSolution 8 1 1 2 (1 / 2) 1 1 (1 / 2) 1 (fun _ => 5 / 16) (fun _ => 5 / 16)
      (fun _ => 2 / 5) := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv⟩ := h
  obtain ⟨-, -, hv3, -, hv5, -, hv7⟩ := hv (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have := hv3 (by norm_num)
    norm_num at this ⊢
    exact this
  · exact (hv5 (1 / 4) (3 / 8) (by norm_num)).2 (by norm_num)
  · exact (hv7 (5 / 16) (5 / 16) (2 / 5) (by norm_num) (by norm_num) (by norm_num)).2
      (by norm_num)

/-- The replicator form: at the infection level `I = 3/7` of the partial-adherence equilibrium
for `β = 8`, `ξ = c = 1`, `p = 1/2`, the constant share `x = 5/6` solves the adherence equation,
so the constant strategy frequencies `(1/6, 5/6)` solve the replicator equation of the game with
payoff matrix `[[-24/7, -12/7], [-19/7, -13/7]]`. -/
example : MathlibExt.Biology.Dynamics.Replicator.IsSolution
    (fun y => !![-(8 * (3 / 7) * 1), -(1 / 2 * 8 * (3 / 7) * 1);
      -(1 / 2 * 8 * (3 / 7) * 1) - 1, -((1 / 2) ^ 2 * 8 * (3 / 7) * 1) - 1] *ᵥ y)
    fun _ => ![1 - 5 / 6, 5 / 6] := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, hrep, -⟩ := h
  refine (hrep (3 / 7) fun _ => 5 / 6).1 fun t _ => ?_
  convert hasDerivAt_const t (5 / 6 : ℝ) using 1
  norm_num [payoffAdherent, payoffNonadherent]

/-- The partial-adherence quantities depend on `c` and `ξ` only through `c / ξ`: they agree at
`(c, ξ) = (1, 1)` and `(2, 2)`. -/
example :
    (1 - 1 / 2) * (1 + 1) * 1 / 1 *
        ((1 + 2) / ((1 - 1 / 2) * (1 + 1) * (1 + 2) * 1 / 1 + 1 + 1 + 2)) =
      (1 - 1 / 2) * (1 + 1) * 2 / 2 *
        ((1 + 2) / ((1 - 1 / 2) * (1 + 1) * (1 + 2) * 2 / 2 + 1 + 1 + 2) : ℝ) := by
  have h := coupled_sirs_replicator_npi_adherence (β := 8) (γ := 1) (μ := 1) (δ := 2)
    (p := 1 / 2) (ξ := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hratio, -⟩ := h
  exact (hratio 1 1 2 2 (by norm_num)).1

end DomainsTest.Biology.Epidemiology.NPIAdherence
