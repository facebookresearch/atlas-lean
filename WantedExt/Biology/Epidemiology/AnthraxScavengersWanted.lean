/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AnthraxScavengers

/-!
# Equilibria and thresholds of the zebra–carcass–scavenger anthrax model

Mackey and Kribs (2021) list the equilibria of the model
`Domains.Biology.Epidemiology.AnthraxScavengers` (living zebras `z`, natural-death carcasses `u`,
anthrax carcasses `c`, scavengers `j`), their existence conditions and their local stability in
terms of `m = μ / r`, the anthrax reproduction numbers `R_Z`, `R_J` and the scavenger
demographic reproduction numbers `D(E₁)`, `D(E₃)` (Section 3, Tables 2 and 3, and Section 4),
and prove global stability of the disease-free state without scavengers (Section 3.4.3).

Points where the statement below makes the source precise:

* An equilibrium *exists* when it lies in the nonnegative orthant: `E₁` whenever `m < 1`, and
  `E₂`, `E₃`, `E₄` when, in addition, the coordinate that distinguishes it is positive (the
  scavengers of `E₂`, the anthrax carcasses of `E₃`, and every coordinate of `E₄`). Every
  equilibrium in the nonnegative orthant is one of `0, E₁, …, E₄`.
* Local asymptotic stability (`IsLocallyAsymptoticallyStable`) is Lyapunov stability with local
  attraction for the forward solutions of the model on `ℝ⁴`, the notion that the source's
  eigenvalue criteria give. The source's Table 3 declares `E₀ = 0` stable when `m > 1`; when
  `m < 1` its eigenvalue `r - μ` is positive, and the statement says that `0` is not locally
  asymptotically stable.
* *Anthrax persists* is read as: some equilibrium in the nonnegative orthant with anthrax
  carcasses (`c > 0`) is locally asymptotically stable, which is how the source reads
  persistence off its stability regions (Section 3.3, Figs. 1 and 2). Its necessary condition is
  `min(R_Z, R_J) > 1`. The source writes `R₀ = max(R_Z, R_J)`, which does not match that
  condition. Which of `R_Z` and `R_J` is the minimum is decided by the equivalence
  `D(E₁) > 1 ↔ R_J < R_Z`: the scavengers' equilibrium `E₂` exists exactly when `R_J < R_Z`,
  that is, when scavengers can persist without anthrax.
* The global attraction to `E₁` is stated for solutions with nonnegative initial state (the
  populations) and positive initial number of zebras; on the face `z = 0` they tend to `0`.

Source: C. Mackey and C. Kribs, "Can scavengers save zebras from anthrax? A modeling study",
Infectious Disease Modelling 6 (2021) 56–74, Section 3.1, Eqs. (5)–(8), Section 3.3,
Tables 2 and 3, Section 3.4.3, Section 4, Appendices A and B,
<https://doi.org/10.1016/j.idm.2020.10.016>.
-/

open Filter Topology MathlibExt.Analysis.ODE

namespace WantedExt.Biology.Epidemiology.AnthraxScavengersWanted

open Domains.Biology.Epidemiology.AnthraxScavengers

/-- **Equilibria and thresholds of the zebra–carcass–scavenger anthrax model.** Let all eight
parameters `r, K, μ, a, ρ, α, b, d` be positive (`Params.Positive`), and write `m = μ / r`,
`R_Z = a K (1 - m) / ρ`, `R_J = a d / (b μ)`, `D(E₁) = b μ K (1 - m) / (ρ d)` and
`D(E₃) = (b r / (a d)) (1 - ρ / (a K))`. A state is nonnegative when all four of its coordinates
`(z, u, c, j)` are, and an equilibrium is a zero of `field P`. The case `m = 1` is in neither
part.

1. If `m > 1`, the only nonnegative equilibrium is `0`, and `0` is locally asymptotically
   stable (`IsLocallyAsymptoticallyStable`).
2. If `m < 1`:
   * `0`, `E₁`, `E₂`, `E₃` and `E₄` are equilibria, and every nonnegative equilibrium is one of
     them;
   * `E₁` is nonnegative with positive zebra coordinate; `E₂` is nonnegative with positive
     scavenger coordinate if and only if `D(E₁) > 1`; `E₃` is nonnegative with positive
     anthrax-carcass coordinate if and only if `R_Z > 1`; and all four coordinates of `E₄` are
     positive if and only if `D(E₃) > 1` and `R_J > 1`;
   * `0` is not locally asymptotically stable; `E₁` is if `R_Z < 1` and `D(E₁) < 1`; `E₂` is
     if `D(E₁) > 1` and `R_J < 1`; `E₃` is if `R_Z > 1` and `D(E₃) < 1`; and `E₄` is if
     `D(E₃) > 1` and `R_J > 1`;
   * `D(E₁) > 1` if and only if `R_J < R_Z`, and `D(E₃) > 1` if and only if
     `m R_J + (1 - m) / R_Z < 1`;
   * every locally asymptotically stable nonnegative equilibrium with positive anthrax-carcass
     coordinate has `min(R_Z, R_J) > 1`;
   * if `R_Z < 1` and `D(E₁) < 1`, every forward solution (`IsForwardSolution`) with
     nonnegative initial state tends to `E₁` when its initial zebra coordinate is positive;
     when that coordinate is zero, the zebra coordinate stays zero for all `t ≥ 0` and the
     solution tends to `0`.

Source: C. Mackey and C. Kribs, Infectious Disease Modelling 6 (2021) 56–74, Section 3.1,
Section 3.3, Tables 2 and 3, Section 3.4.3 and Section 4. -/
public theorem_wanted equilibria_and_thresholds (P : Params) (hP : P.Positive) :
    (1 < m P →
      (∀ x : State, (∀ i, 0 ≤ x i) → field P x = 0 → x = 0) ∧
        IsLocallyAsymptoticallyStable P 0) ∧
    (m P < 1 →
      (field P 0 = 0 ∧ field P (E1 P) = 0 ∧ field P (E2 P) = 0 ∧ field P (E3 P) = 0 ∧
        field P (E4 P) = 0) ∧
      (∀ x : State, (∀ i, 0 ≤ x i) → field P x = 0 →
        x = 0 ∨ x = E1 P ∨ x = E2 P ∨ x = E3 P ∨ x = E4 P) ∧
      ((∀ i, 0 ≤ E1 P i) ∧ 0 < E1 P 0) ∧
      ((∀ i, 0 ≤ E2 P i) ∧ 0 < E2 P 3 ↔ 1 < DE1 P) ∧
      ((∀ i, 0 ≤ E3 P i) ∧ 0 < E3 P 2 ↔ 1 < RZ P) ∧
      ((∀ i, 0 < E4 P i) ↔ 1 < DE3 P ∧ 1 < RJ P) ∧
      ¬ IsLocallyAsymptoticallyStable P 0 ∧
      (RZ P < 1 → DE1 P < 1 → IsLocallyAsymptoticallyStable P (E1 P)) ∧
      (1 < DE1 P → RJ P < 1 → IsLocallyAsymptoticallyStable P (E2 P)) ∧
      (1 < RZ P → DE3 P < 1 → IsLocallyAsymptoticallyStable P (E3 P)) ∧
      (1 < DE3 P → 1 < RJ P → IsLocallyAsymptoticallyStable P (E4 P)) ∧
      (1 < DE1 P ↔ RJ P < RZ P) ∧
      (1 < DE3 P ↔ m P * RJ P + (1 - m P) / RZ P < 1) ∧
      (∀ x : State, (∀ i, 0 ≤ x i) → field P x = 0 → 0 < x 2 →
        IsLocallyAsymptoticallyStable P x → 1 < min (RZ P) (RJ P)) ∧
      (RZ P < 1 → DE1 P < 1 → ∀ x : ℝ → State, IsForwardSolution (field P) x →
        (∀ i, 0 ≤ x 0 i) →
          (0 < x 0 0 → Tendsto x atTop (𝓝 (E1 P))) ∧
          (x 0 0 = 0 → (∀ t, 0 ≤ t → x t 0 = 0) ∧ Tendsto x atTop (𝓝 0))))

end WantedExt.Biology.Epidemiology.AnthraxScavengersWanted
