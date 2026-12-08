/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIS
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Data.Set.Card
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases

/-!
# The opinion-driven SIS model (NOD-SIS)

A well-mixed population has infected fraction `p ∈ [0, 1]` and opinion `x ∈ [-1, 1]` on
contact behaviour (`x < 0`: risk aversion, `x > 0`: risk seeking). With transmissibility `β̄`,
recovery rate `δ`, opinion timescale `τ_x`, infection feedback gain `k_p`, peer-pressure gain
`k_x` and basal urgency `u_0`, the NOD-SIS model of Ordorica Arango, Bizyaeva, Levin and Leonard
is

  `ṗ = β̄ (1 + x)(1 - p) p - δ p`,   `τ_x ẋ = -x + tanh ((k_p p + k_x x² + u_0) x)`.

States are `z = (p, x)`, stored as `![z 0, z 1]` in `Fin 2 → ℝ` with the sup norm; solutions are
`MathlibExt.Analysis.ODE.IsForwardSolution`s of `Params.field`. The second threshold is
`β̄* = δ k_p / (k_p - 1 + u_0)`, the opinion nullcline is
`f₁(x) = (artanh x / x - k_x x² - u_0) / k_p` and the opinionated root function is
`f₂(x) = f₁(x) + δ / (β̄ (1 + x)) - 1`.

## Main results

* `mapsTo_stateSquare`, `exists_isForwardSolution`: for `δ ≥ 0`, `τ_x > 0`, the square
  `Ω = [0, 1] × [-1, 1]` is positively invariant and every initial state in `Ω` has a forward
  solution in `Ω` (Theorem III.1).
* `field_iife`, `field_iee`, `hasFDerivAt_field_axis`: the IIFE `(0, 0)` and, for `β̄ ≠ 0`, the
  IEE `(1 - δ / β̄, 0)` are equilibria, with explicit Jacobians on the axis `x = 0`.
* `iife_isLocallyExponentiallyStable`, `iife_not_isLyapunovStable`,
  `iee_isLocallyExponentiallyStable`, `iee_not_isLyapunovStable_of_betaStar_lt`: the IIFE is
  locally exponentially stable for `β̄ < δ`, `u_0 < 1`, `τ_x > 0` and unstable for `0 ≤ δ < β̄`;
  the IEE is locally exponentially stable for `0 < δ < β̄ < β̄*`, `k_p + u_0 > 1`, `τ_x > 0`,
  and unstable for `β̄ > β̄*` when `δ > 0`, `τ_x > 0`, `k_x ≥ 0`, `u_0 < 1`, `k_p + u_0 > 1`
  (Theorem IV.1 ii)).
* `iee_not_isLyapunovStable_of_lt`: the IEE is unstable for `0 < β̄ < δ` (the exchange of
  stability at `β̄ = δ` in Theorem IV.1 iii)).
* `transcritical_at_delta`: for `δ > 0`, `τ_x > 0`, `0 ≤ u_0 < 1`, `k_p + u_0 > 1`, near
  `(0, 0)` the only equilibria are the IIFE and the IEE, the two branches cross at `β̄ = δ`, and
  they exchange stability there (Theorem IV.1 iii)). `isForwardSolution_sisAxis`: on the axis
  `x = 0` the model is the SIS model with `N = 1`.
* `field_eq_zero_iff_of_sisRegime`, `sisEquivalence_of_lt_half_delta`: for `k_x ≤ 1 / 3`,
  `u_0 < 1` and `k_p (2 β̄ - δ) ≤ 2 β̄ (1 - u_0)` (with `β̄, δ > 0`, `τ_x ≠ 0`, `k_p ≥ 0`), the
  only equilibria in `Ω` are the IIFE and the IEE; in particular this holds for `β̄, δ ∈ (0, 1)`,
  `k_p ∈ [0, 1]`, `k_x ≤ 1 / 3` and `0 ≤ u_0 < δ / 2` (Theorem IV.2).
* `field_eq_zero_iff_of_ne_zero`: for `β̄, τ_x, k_p ≠ 0`, a state `(p, x)` with `p, x ≠ 0` is an
  equilibrium iff `x ∈ (-1, 1)`, `f₂(x) = 0` and `p = 1 - δ / (β̄ (1 + x))`.
* `tendsto_rootFunction_zero`, `limit_rootFunction_neg_iff`, `tendsto_rootFunction_one`,
  `tendsto_rootFunction_neg_one`: `f₂(x) → (1 - u_0) / k_p + δ / β̄ - 1` as `x → 0`, this limit
  is negative iff `β̄ > β̄*` (for `β̄, k_p > 0`, `k_p + u_0 > 1`), and `f₂ → ∞` at `±1`.
  `exists_opinionated_equilibrium`: for `δ > 0`, `τ_x ≠ 0`, `u_0 < 1`, `k_p + u_0 > 1` and
  `β̄ > β̄*` there is an opinionated equilibrium with `x* ∈ (0, 1)`, so the SIS equivalence fails
  without a bound on `β̄`.
* `equilibriaIn_eq_of_two_roots`: for `δ > 0`, `τ_x ≠ 0`, `k_x ≤ 1 / 3`, `u_0 < 1`,
  `k_p + u_0 > 1`, `β̄ > β̄*` and exactly two roots `x*₋ ≤ x*₊` of `f₂`, there are exactly four
  equilibria in `Ω`, `x*₋ < 0 < x*₊`, and `p*₋ < 1 - δ / β̄ < p*₊` (Corollary IV.1 i), iii)).
* `opinion_pos_of_pos`, `opinion_neg_of_neg`: for `δ ≥ 0`, `τ_x > 0` and `k_p, k_x, u_0 ≥ 0`,
  the sign of the opinion is preserved along forward solutions in `Ω` (Corollary IV.1 ii)).

The second transcritical bifurcation at `β̄ = β̄*` (Theorem IV.3) is stated in
`WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted`, and the convergence of every solution
starting in `(0, 1) × (0, 1)` to `OEE⁺` (Corollary IV.1 ii)) is proved in
`Domains.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos`.

## References

* M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard, *Opinion-driven risk
  perception and reaction in SIS epidemics*, 2025 American Control Conference (ACC) (2025),
  4998–5003, https://doi.org/10.23919/acc63710.2025.11107837; preprint arXiv:2410.12993
  (numbering as in the preprint).
-/

@[expose] public section

open Real Set Filter Topology
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Epidemiology.SIS (sisInfected growthIntegral)

namespace Domains.Biology.Epidemiology.OpinionDrivenSIS

/-- **Parameters of the opinion-driven SIS model.** `beta` is the transmissibility `β̄`, `delta`
the recovery rate `δ`, `tau` the opinion timescale `τ_x`, `kp` the infection feedback gain `k_p`,
`kx` the peer-pressure gain `k_x` and `u0` the basal urgency `u_0`. No sign constraints are built
in; theorems state the ones they use.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, Eqs. (2)–(3). -/
structure Params where
  /-- Transmissibility `β̄`. -/
  beta : ℝ
  /-- Recovery rate `δ`. -/
  delta : ℝ
  /-- Opinion timescale `τ_x`. -/
  tau : ℝ
  /-- Infection feedback gain `k_p`. -/
  kp : ℝ
  /-- Peer-pressure gain `k_x`. -/
  kx : ℝ
  /-- Basal urgency `u_0`. -/
  u0 : ℝ

namespace Params

variable (P : Params)

/-- **Net urgency.** `u(p, x) = k_p p + k_x x² + u_0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, the definition of `u(p, x)` after Eq. (3). -/
noncomputable def urgency (p x : ℝ) : ℝ := P.kp * p + P.kx * x ^ 2 + P.u0

/-- **Infection rate.** `ṗ = β̄ (1 + x)(1 - p) p - δ p`, the SIS rate with contact rate
scaled by `1 + x`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, Eq. (2). -/
noncomputable def infectionRate (p x : ℝ) : ℝ := P.beta * (1 + x) * (1 - p) * p - P.delta * p

/-- **Opinion rate.** `ẋ = (-x + tanh (u(p, x) x)) / τ_x`. With Lean's division, `τ_x = 0`
gives the rate `0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, Eq. (3). -/
noncomputable def opinionRate (p x : ℝ) : ℝ := (-x + tanh (P.urgency p x * x)) / P.tau

/-- **NOD-SIS vector field.** On states `z = (p, x)`, stored as `![z 0, z 1]`, the field is
`(infectionRate p x, opinionRate p x)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, Eqs. (2)–(3). -/
noncomputable def field (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.infectionRate (z 0) (z 1), P.opinionRate (z 0) (z 1)]

/-- **Indifferent endemic equilibrium (IEE).** The state `(1 - δ / β̄, 0)`. With Lean's division,
`β̄ = 0` gives `(1, 0)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 i). -/
noncomputable def iee : Fin 2 → ℝ := ![1 - P.delta / P.beta, 0]

/-- **Second threshold.** `β̄* = δ k_p / (k_p - 1 + u_0)`. With Lean's division,
`k_p - 1 + u_0 = 0` gives `0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 ii). -/
noncomputable def betaStar : ℝ := P.delta * P.kp / (P.kp - 1 + P.u0)

/-- **Opinion nullcline.** `f₁(x) = (artanh x / x - k_x x² - u_0) / k_p`. Lean conventions:
`artanh x / x = 0` at `x = 0`, and `k_p = 0` gives `0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, proof of Theorem IV.2, Eq. (6). -/
noncomputable def opinionNullcline (x : ℝ) : ℝ := (artanh x / x - P.kx * x ^ 2 - P.u0) / P.kp

/-- **Infection-nullcline prevalence.** `p(x) = 1 - δ / (β̄ (1 + x))`. With Lean's division,
`β̄ (1 + x) = 0` gives `1`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Theorem IV.3 (`p*± = 1 - δ / (β̄ (1 + x*±))`). -/
noncomputable def nullclinePrevalence (x : ℝ) : ℝ := 1 - P.delta / (P.beta * (1 + x))

/-- **Opinionated root function.** `f₂(x) = f₁(x) + δ / (β̄ (1 + x)) - 1`, with the Lean
conventions of `opinionNullcline` and of real division.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, proof of Theorem IV.2, Eq. (7). -/
noncomputable def rootFunction (x : ℝ) : ℝ :=
  P.opinionNullcline x + P.delta / (P.beta * (1 + x)) - 1

/-- **Opinionated roots.** The roots of `f₂` in `(-1, 1)` other than `0`:
`{x | x ∈ (-1, 1), x ≠ 0, f₂ x = 0}`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Theorem IV.3 (the real roots `x*±` of Eq. (7)). -/
noncomputable def opinionatedRoots : Set ℝ := {x | x ∈ Ioo (-1) 1 ∧ x ≠ 0 ∧ P.rootFunction x = 0}

/-- **Opinionated endemic state.** The state `(p(x), x)` with `p(x) = 1 - δ / (β̄ (1 + x))`;
the source's `OEE±` are these states at the roots `x*±` of `f₂`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Theorem IV.3 (`OEE± = (p*±, x*±)`). -/
noncomputable def oee (x : ℝ) : Fin 2 → ℝ := ![P.nullclinePrevalence x, x]

/-- **Changing the transmissibility.** The parameters `P` with `β̄` replaced by `b`, used for
the bifurcation in `β̄`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorems IV.1 iii) and IV.3 (bifurcation parameter `β̄`). -/
noncomputable def withBeta (b : ℝ) : Params := { P with beta := b }

end Params

/-- **State square.** `Ω = [0, 1] × [-1, 1]`, as a coordinate box in `Fin 2 → ℝ`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, Theorem III.1. -/
noncomputable def stateSquare : Set (Fin 2 → ℝ) := Icc ![0, -1] ![1, 1]

/-- **Indifferent infection-free equilibrium (IIFE).** The state `(0, 0)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 i). -/
noncomputable def iife : Fin 2 → ℝ := ![0, 0]

/-- **Equilibria in the state square.** `{z ∈ Ω | field z = 0}`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Corollary IV.1 i). -/
noncomputable def equilibriaIn (P : Params) : Set (Fin 2 → ℝ) :=
  {z | z ∈ stateSquare ∧ P.field z = 0}

namespace Params

variable (P : Params)

@[simp] private theorem field_apply_zero (z : Fin 2 → ℝ) :
    P.field z 0 = P.infectionRate (z 0) (z 1) := rfl

@[simp] private theorem field_apply_one (z : Fin 2 → ℝ) :
    P.field z 1 = P.opinionRate (z 0) (z 1) := rfl

@[simp] private theorem withBeta_beta (b : ℝ) : (P.withBeta b).beta = b := rfl
@[simp] private theorem withBeta_delta (b : ℝ) : (P.withBeta b).delta = P.delta := rfl
@[simp] private theorem withBeta_tau (b : ℝ) : (P.withBeta b).tau = P.tau := rfl
@[simp] private theorem withBeta_kp (b : ℝ) : (P.withBeta b).kp = P.kp := rfl
@[simp] private theorem withBeta_kx (b : ℝ) : (P.withBeta b).kx = P.kx := rfl
@[simp] private theorem withBeta_u0 (b : ℝ) : (P.withBeta b).u0 = P.u0 := rfl

end Params

private theorem eq_vec (z : Fin 2 → ℝ) : z = ![z 0, z 1] := by
  ext i
  fin_cases i <;> rfl

private theorem vec_eq_iff {a b c d : ℝ} : (![a, b] : Fin 2 → ℝ) = ![c, d] ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Equilibria of the NOD-SIS field.** `field z = 0` exactly when both rates vanish at
`(z 0, z 1)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, proof of Theorem IV.2 (equilibria as nullcline intersections). -/
theorem field_eq_zero_iff (P : Params) (z : Fin 2 → ℝ) :
    P.field z = 0 ↔ P.infectionRate (z 0) (z 1) = 0 ∧ P.opinionRate (z 0) (z 1) = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1

/-- **Membership in the state square.** `z ∈ Ω` iff `0 ≤ z 0 ≤ 1` and `-1 ≤ z 1 ≤ 1`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, Theorem III.1 (`Ω = [0, 1] × [-1, 1]`). -/
theorem mem_stateSquare {z : Fin 2 → ℝ} :
    z ∈ stateSquare ↔ (0 ≤ z 0 ∧ z 0 ≤ 1) ∧ (-1 ≤ z 1 ∧ z 1 ≤ 1) := by
  simp only [stateSquare, mem_Icc, Pi.le_def, Fin.forall_fin_two]
  simp
  tauto

private theorem opinionRate_eq_zero_iff {P : Params} (hτ : P.tau ≠ 0) {p x : ℝ} :
    P.opinionRate p x = 0 ↔ x = tanh (P.urgency p x * x) := by
  simp only [Params.opinionRate, div_eq_zero_iff, hτ, or_false]
  constructor <;> intro h <;> linarith

private theorem eq_zero_of_eq_tanh {u x : ℝ} (hu : |u| < 1) (h : x = tanh (u * x)) : x = 0 := by
  by_contra hx
  have h1 := abs_tanh_le_abs (u * x)
  rw [← h, abs_mul] at h1
  have hx' : 0 < |x| := abs_pos.2 hx
  have := mul_lt_of_lt_one_left hx' hu
  linarith

private theorem bound_of_eq_tanh {u x : ℝ} (hx : x ≠ 0) (h : x = tanh (u * x)) :
    |x| < 1 ∧ artanh x / x = u ∧ 1 + x ^ 2 / 3 ≤ u := by
  have h1 : |x| < 1 := by rw [h]; exact abs_tanh_lt_one _
  have h2 : artanh x = u * x := by
    conv_lhs => rw [h]
    exact artanh_tanh _
  have h3 : artanh x / x = u := by rw [h2, mul_div_assoc, div_self hx, mul_one]
  exact ⟨h1, h3, h3 ▸ one_add_sq_div_three_le_artanh_div hx h1⟩

/-- **The IIFE is an equilibrium.** `field (0, 0) = 0` for all parameters.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 i). -/
theorem field_iife (P : Params) : P.field iife = 0 := by
  rw [field_eq_zero_iff]
  simp [iife, Params.infectionRate, Params.opinionRate]

/-- **The IEE is an equilibrium.** If `β̄ ≠ 0`, then `field (1 - δ / β̄, 0) = 0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 i). -/
theorem field_iee (P : Params) (hβ : P.beta ≠ 0) : P.field P.iee = 0 := by
  rw [field_eq_zero_iff]
  refine ⟨?_, by simp [Params.iee, Params.opinionRate]⟩
  simp only [Params.iee, Matrix.cons_val_zero, Matrix.cons_val_one, Params.infectionRate]
  field_simp
  ring

/-- **The IEE lies in the state square.** If `0 < β̄` and `0 ≤ δ ≤ β̄`, then
`(1 - δ / β̄, 0) ∈ Ω`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 i) (`p_IEE < 0` when `β̄ < δ`). -/
theorem iee_mem_stateSquare (P : Params) (hβ : 0 < P.beta) (hδ : 0 ≤ P.delta)
    (hδβ : P.delta ≤ P.beta) : P.iee ∈ stateSquare := by
  rw [mem_stateSquare]
  have h1 : P.delta / P.beta ≤ 1 := (div_le_one hβ).2 hδβ
  have h2 : 0 ≤ P.delta / P.beta := div_nonneg hδ hβ.le
  simp only [Params.iee, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩

/-- **The NOD-SIS field is `C¹`.**

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, Eqs. (2)–(3) (polynomial terms and `tanh`). -/
theorem contDiff_field (P : Params) : ContDiff ℝ 1 P.field := by
  have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 0) := contDiff_pi.1 contDiff_id 0
  have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 1) := contDiff_pi.1 contDiff_id 1
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · change ContDiff ℝ 1 (fun z => P.field z 0)
    simp only [Params.field_apply_zero, Params.infectionRate]
    exact (((contDiff_const.mul (contDiff_const.add h1)).mul (contDiff_const.sub h0)).mul
      h0).sub (contDiff_const.mul h0)
  · change ContDiff ℝ 1 (fun z => P.field z 1)
    simp only [Params.field_apply_one, Params.opinionRate, Params.urgency]
    exact (h1.neg.add (contDiff_tanh.comp ((((contDiff_const.mul h0).add
      (contDiff_const.mul (h1.pow 2))).add contDiff_const).mul h1))).div_const _

private theorem square_le : (![0, -1] : Fin 2 → ℝ) ≤ ![1, 1] := by
  intro i
  fin_cases i <;> norm_num

private theorem inward (P : Params) (hδ : 0 ≤ P.delta) (hτ : 0 < P.tau) :
    ∀ y ∈ Icc (![0, -1] : Fin 2 → ℝ) ![1, 1], ∀ i,
      (y i = (![0, -1] : Fin 2 → ℝ) i → 0 ≤ P.field y i) ∧
      (y i = (![1, 1] : Fin 2 → ℝ) i → P.field y i ≤ 0) := by
  intro y _ i
  fin_cases i
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h
      simp [Params.infectionRate, h]
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at h
      simpa [Params.infectionRate, h] using hδ
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      simp only [Fin.mk_one, Fin.isValue, Params.field_apply_one, Params.opinionRate, h]
      exact div_nonneg (by linarith [neg_one_lt_tanh (P.urgency (y 0) (-1) * -1)]) hτ.le
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at h
      simp only [Fin.mk_one, Fin.isValue, Params.field_apply_one, Params.opinionRate, h]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith [tanh_lt_one (P.urgency (y 0) 1 * 1)])
        hτ.le

/-- **Positive invariance of the state square.** Let `δ ≥ 0` and `τ_x > 0`. Every forward
solution of the NOD-SIS model that starts in `Ω = [0, 1] × [-1, 1]` stays in `Ω` for all
`t ≥ 0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, Theorem III.1. -/
theorem mapsTo_stateSquare (P : Params) (hδ : 0 ≤ P.delta) (hτ : 0 < P.tau)
    {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z) (hz0 : z 0 ∈ stateSquare)
    {t : ℝ} (ht : 0 ≤ t) : z t ∈ stateSquare := by
  have hcurve : IsIntegralCurveOn z (fun _ => P.field) (Icc 0 t) :=
    fun s hs => (hz s hs.1).hasDerivWithinAt
  exact mapsTo_Icc_of_inward square_le (contDiff_field P).locallyLipschitz (inward P hδ hτ)
    hcurve hz0 ⟨ht, le_rfl⟩

/-- **Forward solutions exist in the state square.** Let `δ ≥ 0` and `τ_x > 0`. From every
initial state `z₀ ∈ Ω` there is a forward solution `z` of the NOD-SIS model with `z 0 = z₀`
that stays in `Ω` for all `t ≥ 0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §III, the well-posedness claim before Theorem III.1, and Theorem III.1
(positive invariance of `Ω`). -/
theorem exists_isForwardSolution (P : Params) (hδ : 0 ≤ P.delta) (hτ : 0 < P.tau)
    {z₀ : Fin 2 → ℝ} (hz₀ : z₀ ∈ stateSquare) :
    ∃ z : ℝ → Fin 2 → ℝ, z 0 = z₀ ∧ IsForwardSolution P.field z ∧
      ∀ t, 0 ≤ t → z t ∈ stateSquare := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (![0, -1] : Fin 2 → ℝ) ![1, 1]))
    (contDiff_field P).locallyLipschitz.locallyLipschitzOn
  obtain ⟨z, hz0, hbox, hder⟩ :=
    exists_forward_solution_in_Icc square_le hK (inward P hδ hτ) 0 hz₀
  exact ⟨z, hz0, fun t ht => hder t ht, fun t ht => hbox t ht⟩

/-- **Jacobian on the indifferent axis.** At every state `(p, 0)` the NOD-SIS field is Fréchet
differentiable with Jacobian matrix
`[[β̄ (1 - 2 p) - δ, β̄ (1 - p) p], [0, (k_p p + u_0 - 1) / τ_x]]`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, proof of Theorem IV.1, Eqs. (4)–(5). -/
theorem hasFDerivAt_field_axis (P : Params) (p : ℝ) :
    HasFDerivAt P.field (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![P.beta * (1 - 2 * p) - P.delta, P.beta * (1 - p) * p;
        0, (P.kp * p + P.u0 - 1) / P.tau])) ![p, 0] := by
  have hX := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) (![p, 0] : Fin 2 → ℝ)
  have hY := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) (![p, 0] : Fin 2 → ℝ)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun z => P.field z 0) _ _
    simp only [Params.field_apply_zero, Params.infectionRate]
    convert ((((hY.const_add 1).const_mul P.beta).fun_mul (hX.const_sub 1)).fun_mul hX).fun_sub
      (hX.const_mul P.delta) using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun z => P.field z 1) _ _
    simp only [Params.field_apply_one, Params.opinionRate, Params.urgency, div_eq_mul_inv]
    have hg := (((hX.const_mul P.kp).fun_add ((hY.pow 2).const_mul P.kx)).add_const
      P.u0).fun_mul hY
    have ht : HasFDerivAt (fun z : Fin 2 → ℝ => tanh ((P.kp * z 0 + P.kx * z 1 ^ 2 + P.u0) * z 1))
        _ (![p, 0] : Fin 2 → ℝ) := (hasDerivAt_tanh _).comp_hasFDerivAt (![p, 0] : Fin 2 → ℝ) hg
    convert (hY.fun_neg.fun_add ht).mul_const P.tau⁻¹ using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring

/-- **The IIFE is locally exponentially stable below the epidemic threshold.** If `τ_x > 0`,
`β̄ < δ` and `u_0 < 1`, then `(0, 0)` is locally exponentially stable: the Jacobian
`[[β̄ - δ, 0], [0, (u_0 - 1) / τ_x]]` is Hurwitz.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 ii) and Eq. (4). -/
theorem iife_isLocallyExponentiallyStable (P : Params) (hτ : 0 < P.tau)
    (hβδ : P.beta < P.delta) (hu0 : P.u0 < 1) : IsLocallyExponentiallyStable P.field iife := by
  refine LinearizedStability.globalSolution_decay_of_hasFDerivAt (field_iife P)
    (hasFDerivAt_field_axis P 0) ?_
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
    Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  have h2 : (P.kp * 0 + P.u0 - 1) / P.tau < 0 := div_neg_of_neg_of_pos (by linarith) hτ
  constructor <;> nlinarith

/-- **The IEE is locally exponentially stable between the two thresholds.** Let `τ_x > 0`,
`0 < δ < β̄`, `k_p + u_0 > 1` and `β̄ < β̄* = δ k_p / (k_p - 1 + u_0)`. Then
`(1 - δ / β̄, 0)` is locally exponentially stable: the Jacobian has eigenvalues `δ - β̄ < 0` and
`(u_0 - 1 + k_p (1 - δ / β̄)) / τ_x < 0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 ii) and Eq. (5). -/
theorem iee_isLocallyExponentiallyStable (P : Params) (hτ : 0 < P.tau) (hδ : 0 < P.delta)
    (hδβ : P.delta < P.beta) (hA : 1 < P.kp + P.u0)
    (hβs : P.beta < P.betaStar) : IsLocallyExponentiallyStable P.field P.iee := by
  have hβ : 0 < P.beta := hδ.trans hδβ
  refine LinearizedStability.globalSolution_decay_of_hasFDerivAt (field_iee P hβ.ne')
    (hasFDerivAt_field_axis P (1 - P.delta / P.beta)) ?_
  have hpos : 0 < P.kp - 1 + P.u0 := by linarith
  have h1 : P.beta * (P.kp - 1 + P.u0) < P.delta * P.kp := by
    have := hβs
    rw [Params.betaStar, lt_div_iff₀ hpos] at this
    exact this
  have hl2 : P.kp * (1 - P.delta / P.beta) + P.u0 - 1 < 0 := by
    have : P.kp * (1 - P.delta / P.beta) + P.u0 - 1 =
        (P.beta * (P.kp - 1 + P.u0) - P.delta * P.kp) / P.beta := by
      field_simp
      ring
    rw [this]
    exact div_neg_of_neg_of_pos (by linarith) hβ
  have h2 : (P.kp * (1 - P.delta / P.beta) + P.u0 - 1) / P.tau < 0 :=
    div_neg_of_neg_of_pos hl2 hτ
  have h3 : P.beta * (1 - 2 * (1 - P.delta / P.beta)) - P.delta = P.delta - P.beta := by
    field_simp
    ring
  rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
    Matrix.trace_fin_two_of, Matrix.det_fin_two_of, h3]
  constructor <;> nlinarith

/-- **On the indifferent axis the model is the SIS model.** Let `p₀` be such that the
denominator `1 + β̄ p₀ φ(t)` of the explicit SIS solution `sisInfected β̄ δ 1 p₀` (population
size `N = 1`) is nonzero for `t ≥ 0`. Then `t ↦ (sisInfected β̄ δ 1 p₀ t, 0)` is a forward
solution of the NOD-SIS model.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §II-B, Eq. (1) with `α = 1`, and §III, Eqs. (2)–(3) at `x = 0`. -/
theorem isForwardSolution_sisAxis (P : Params) {p₀ : ℝ}
    (hden : ∀ t, 0 ≤ t → 1 + P.beta * p₀ / 1 * growthIntegral (P.beta - P.delta) t ≠ 0) :
    IsForwardSolution P.field (fun t => ![sisInfected P.beta P.delta 1 p₀ t, 0]) := by
  intro t ht
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h := MathlibExt.Biology.Epidemiology.SIS.hasDerivAt_sisInfected (N := 1) one_ne_zero
      (hden t ht)
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Params.field_apply_zero,
      Params.infectionRate, Matrix.cons_val_one]
    convert h using 1
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Params.field_apply_one,
      Params.opinionRate, Matrix.cons_val_zero, mul_zero, tanh_zero, neg_zero, add_zero,
      zero_div]
    exact hasDerivAt_const _ _

/-- **The IIFE is unstable above the epidemic threshold.** If `0 ≤ δ < β̄`, then `(0, 0)` is
not Lyapunov stable: the SIS solutions `(sisInfected β̄ δ 1 p₀ t, 0)` with small `p₀ > 0` tend to
`(1 - δ / β̄, 0)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 ii). -/
theorem iife_not_isLyapunovStable (P : Params) (hδ : 0 ≤ P.delta) (hδβ : P.delta < P.beta) :
    ¬ IsLyapunovStable P.field iife := by
  have hβ : 0 < P.beta := lt_of_le_of_lt hδ hδβ
  have hpinf : 0 < 1 - P.delta / P.beta := by
    rw [sub_pos, div_lt_one hβ]
    exact hδβ
  refine not_isLyapunovStable_of_escape (half_pos hpinf) fun r hr => ?_
  have hm : 0 < min r 1 := lt_min hr one_pos
  have hp₀ : 0 < min r 1 / 2 := half_pos hm
  have hp₀r : min r 1 / 2 < r := by linarith [min_le_left r 1]
  refine ⟨_, isForwardSolution_sisAxis P fun t ht => (lt_of_lt_of_le one_pos
    (MathlibExt.Biology.Epidemiology.SIS.one_le_sisDenom hβ.le one_pos hp₀.le ht)).ne', ?_, ?_⟩
  · rw [pi_norm_lt_iff hr]
    intro i
    fin_cases i <;> simp [iife, abs_of_pos hm, hp₀r, hr]
  · have hlim := MathlibExt.Biology.Epidemiology.SIS.tendsto_sisInfected_endemic hδ hδβ
      one_ne_zero hp₀
    rw [one_mul] at hlim
    obtain ⟨t, ht1, ht0⟩ := ((hlim.eventually (Ioo_mem_nhds (half_lt_self hpinf)
      (lt_add_of_pos_right _ hpinf))).and (eventually_ge_atTop 0)).exists
    refine ⟨t, ht0, le_trans ?_ (norm_le_pi_norm _ 0)⟩
    simp only [iife, Pi.sub_apply, Matrix.cons_val_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith [ht1.1])]
    exact ht1.1.le

/-- **The IEE is unstable below the epidemic threshold.** If `0 < β̄ < δ`, then
`(1 - δ / β̄, 0)` (which has negative prevalence) is not Lyapunov stable: SIS solutions on the
axis `x = 0` that start between `1 - δ / β̄` and `0` tend to `(0, 0)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 iii) (exchange of stability at `β̄ = δ`). -/
theorem iee_not_isLyapunovStable_of_lt (P : Params) (hβ : 0 < P.beta)
    (hβδ : P.beta < P.delta) : ¬ IsLyapunovStable P.field P.iee := by
  have hqneg : 1 - P.delta / P.beta < 0 := by
    rw [sub_neg, one_lt_div hβ]
    exact hβδ
  have hρ : P.beta - P.delta < 0 := by linarith
  refine not_isLyapunovStable_of_escape (ε := -(1 - P.delta / P.beta) / 2) (by linarith)
    fun r hr => ?_
  have hm : 0 < min r (-(1 - P.delta / P.beta)) := lt_min hr (by linarith)
  set q := 1 - P.delta / P.beta with hq
  set p₀ := q + min r (-q) / 2 with hp₀
  have hp₀q : q < p₀ := by linarith
  have hp₀neg : p₀ < 0 := by linarith [min_le_right r (-q)]
  have hβq : P.beta * q = P.beta - P.delta := by
    rw [hq]
    field_simp
  have hkey : 0 < P.delta - P.beta + P.beta * p₀ := by nlinarith
  have hdenom (t : ℝ) (ht : 0 ≤ t) :
      0 < 1 + P.beta * p₀ / 1 * growthIntegral (P.beta - P.delta) t := by
    rw [MathlibExt.Biology.Epidemiology.SIS.growthIntegral_of_ne_zero hρ.ne, div_one]
    have he : Real.exp ((P.beta - P.delta) * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hρ.le ht)
    have he0 : 0 < Real.exp ((P.beta - P.delta) * t) := Real.exp_pos _
    have hd : P.delta - P.beta ≠ 0 := by linarith
    have hd' : P.beta - P.delta ≠ 0 := hρ.ne
    rw [show 1 + P.beta * p₀ * ((Real.exp ((P.beta - P.delta) * t) - 1) / (P.beta - P.delta)) =
        ((P.delta - P.beta) + P.beta * p₀ * (1 - Real.exp ((P.beta - P.delta) * t))) /
          (P.delta - P.beta) by
      field_simp
      ring]
    apply div_pos _ (by linarith)
    nlinarith [mul_pos (neg_pos.2 (mul_neg_of_pos_of_neg hβ hp₀neg)) he0]
  refine ⟨_, isForwardSolution_sisAxis P fun t ht => (hdenom t ht).ne', ?_, ?_⟩
  · rw [pi_norm_lt_iff hr]
    intro i
    fin_cases i
    · simp only [Params.iee, Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.cons_val_zero,
        MathlibExt.Biology.Epidemiology.SIS.sisInfected_zero, Real.norm_eq_abs, ← hq]
      rw [abs_of_pos (by linarith)]
      linarith [min_le_left r (-q)]
    · simp [Params.iee, hr]
  · have hE : Tendsto (fun t => Real.exp ((P.beta - P.delta) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hρ)
    have hD : 1 + P.beta * p₀ / 1 * ((0 - 1) / (P.beta - P.delta)) ≠ 0 := by
      have hd : P.beta - P.delta ≠ 0 := hρ.ne
      rw [show 1 + P.beta * p₀ / 1 * ((0 - 1) / (P.beta - P.delta)) =
          (P.delta - P.beta + P.beta * p₀) / (P.delta - P.beta) by field_simp; ring]
      exact (div_pos hkey (by linarith)).ne'
    have hs : Tendsto (fun t => sisInfected P.beta P.delta 1 p₀ t) atTop (𝓝 0) := by
      have hfun : (fun t => sisInfected P.beta P.delta 1 p₀ t) = fun t =>
          p₀ * Real.exp ((P.beta - P.delta) * t) / (1 + P.beta * p₀ / 1 *
            ((Real.exp ((P.beta - P.delta) * t) - 1) / (P.beta - P.delta))) := by
        funext t
        simp only [sisInfected,
          MathlibExt.Biology.Epidemiology.SIS.growthIntegral_of_ne_zero hρ.ne]
      rw [hfun]
      have hc : ∀ c : ℝ, Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := fun c => tendsto_const_nhds
      have := ((hc p₀).mul hE).div ((hc 1).add ((hc (P.beta * p₀ / 1)).mul
        ((hE.sub_const 1).div_const (P.beta - P.delta)))) hD
      rwa [mul_zero, zero_div] at this
    have hq2 : q / 2 < 0 := by linarith
    obtain ⟨t, ht1, ht0⟩ := ((hs.eventually (Ioo_mem_nhds hq2 (by linarith : (0 : ℝ) < -q / 2))).and
      (eventually_ge_atTop 0)).exists
    refine ⟨t, ht0, le_trans ?_ (norm_le_pi_norm _ 0)⟩
    simp only [Params.iee, Pi.sub_apply, Matrix.cons_val_zero, Real.norm_eq_abs, ← hq]
    rw [abs_of_pos (by linarith [ht1.1])]
    linarith [ht1.1]

/-- **Opinion growth near the IEE above the second threshold.** Let `δ > 0`, `τ_x > 0`, `k_x ≥ 0`,
`u_0 < 1`, `k_p + u_0 > 1` and `β̄ > β̄*`, and write `p_I = 1 - δ / β̄`. Then there are `ε` with
`0 < ε ≤ 1` and `η > 0` such that `η x ≤ ẋ` at every state `(p, x)` with `0 ≤ p ≤ 1`,
`|p - p_I| < ε` and `0 < x < ε`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, proof of Theorem IV.1 ii) (`λ₂ > 0` for `β̄ > β̄*`). -/
theorem exists_opinionRate_ge_near_iee (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hkx : 0 ≤ P.kx) (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) :
    ∃ ε η : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < η ∧ ∀ p x : ℝ, 0 ≤ p → p ≤ 1 →
      |p - (1 - P.delta / P.beta)| < ε → 0 < x → x < ε → η * x ≤ P.opinionRate p x := by
  have hkp0 : 0 < P.kp - 1 + P.u0 := by linarith
  have hkp : 0 < P.kp := by linarith
  have h1 : P.delta * P.kp < P.beta * (P.kp - 1 + P.u0) := by
    have := hβs
    rw [Params.betaStar, div_lt_iff₀ hkp0] at this
    exact this
  have hβ : 0 < P.beta := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hδ hkp]
  set pI := 1 - P.delta / P.beta with hpI
  have huI : 1 < P.kp * pI + P.u0 := by
    have : P.kp * pI + P.u0 - 1 = (P.beta * (P.kp - 1 + P.u0) - P.delta * P.kp) / P.beta := by
      rw [hpI]
      field_simp
      ring
    have : 0 < P.kp * pI + P.u0 - 1 := by rw [this]; exact div_pos (by linarith) hβ
    linarith
  set g := P.kp * pI + P.u0 - 1 with hg
  have hg0 : 0 < g := by linarith
  set U := P.kp + P.kx + P.u0 with hU
  have hpI1 : pI ≤ 1 := by
    have : 0 ≤ P.delta / P.beta := div_nonneg hδ.le hβ.le
    linarith
  have hU1 : 1 < U := by nlinarith
  set ε := min 1 (g / (4 * (P.kp + U ^ 3 + 1))) with hε
  have hden : 0 < 4 * (P.kp + U ^ 3 + 1) := by positivity
  have hε0 : 0 < ε := lt_min one_pos (div_pos hg0 hden)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ g / (4 * (P.kp + U ^ 3 + 1)) := min_le_right _ _
  have hεmul : ε * (4 * (P.kp + U ^ 3 + 1)) ≤ g := (le_div_iff₀ hden).1 hε2
  have hU3 : 0 < U ^ 3 := by positivity
  have hεkp : 0 ≤ ε * P.kp := mul_nonneg hε0.le hkp.le
  have hεU : 0 ≤ U ^ 3 * ε := mul_nonneg hU3.le hε0.le
  have hexpand : ε * (4 * (P.kp + U ^ 3 + 1)) = 4 * (ε * P.kp) + 4 * (U ^ 3 * ε) + 4 * ε := by
    ring
  rw [hexpand] at hεmul
  have hkpε : ε * P.kp ≤ g / 4 := by linarith
  have hU3ε : U ^ 3 * ε ≤ g / 4 := by linarith
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have hUε : U ^ 3 * ε ^ 2 ≤ g / 4 := le_trans (mul_le_mul_of_nonneg_left hεsq hU3.le) hU3ε
  refine ⟨ε, g / (2 * P.tau), hε0, hε1, div_pos hg0 (by positivity), ?_⟩
  intro p x hp0 hp1 hpε hx0 hxε
  have hpl : pI - ε < p := by linarith [(abs_lt.1 hpε).1]
  have hx1 : x ≤ 1 := by linarith
  have hxsq : x ^ 2 ≤ 1 := by nlinarith
  set u := P.kp * p + P.kx * x ^ 2 + P.u0 with hu
  have hulow : 1 + 3 * g / 4 ≤ u := by
    have h1 : P.kp * (pI - ε) ≤ P.kp * p := mul_le_mul_of_nonneg_left hpl.le hkp.le
    have h2 : 0 ≤ P.kx * x ^ 2 := by positivity
    have h3 : P.kp * (pI - ε) = (P.kp * pI + P.u0 - 1) + 1 - P.u0 - ε * P.kp := by ring
    linarith
  have hu0' : 0 ≤ u := by linarith
  have huup : u ≤ U := by
    have h1 : P.kp * p ≤ P.kp := mul_le_of_le_one_right hkp.le hp1
    have h2 : P.kx * x ^ 2 ≤ P.kx := mul_le_of_le_one_right hkx hxsq
    linarith
  have hux : 0 ≤ u * x := mul_nonneg hu0' hx0.le
  have htanh := sub_pow_three_div_three_le_tanh hux
  have hcube : (u * x) ^ 3 ≤ U ^ 3 * ε ^ 2 * x := by
    have h3 : u ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ hu0' huup 3
    have hx2 : x ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hx0.le hxε.le 2
    have : (u * x) ^ 3 = u ^ 3 * (x ^ 2 * x) := by ring
    rw [this]
    calc u ^ 3 * (x ^ 2 * x) ≤ U ^ 3 * (x ^ 2 * x) := by gcongr
      _ ≤ U ^ 3 * (ε ^ 2 * x) := by gcongr
      _ = U ^ 3 * ε ^ 2 * x := by ring
  have h4 : U ^ 3 * ε ^ 2 * x ≤ g / 4 * x := mul_le_mul_of_nonneg_right hUε hx0.le
  have h5 : (1 + 3 * g / 4) * x ≤ u * x := mul_le_mul_of_nonneg_right hulow hx0.le
  have h6 : 0 ≤ g * x := mul_nonneg hg0.le hx0.le
  have hrate : g / 2 * x ≤ -x + tanh (u * x) := by linarith
  rw [Params.opinionRate, Params.urgency, ← hu, le_div_iff₀ hτ]
  have : g / (2 * P.tau) * x * P.tau = g / 2 * x := by field_simp
  linarith

/-- **The IEE is unstable above the second threshold.** Let `δ > 0`, `τ_x > 0`, `k_x ≥ 0`,
`u_0 < 1`, `k_p + u_0 > 1` and `β̄ > β̄*`. Then `(1 - δ / β̄, 0)` is not Lyapunov stable: forward
solutions in `Ω` starting at `(1 - δ / β̄, x₀)` with small `x₀ > 0` leave a fixed neighbourhood.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 ii). -/
theorem iee_not_isLyapunovStable_of_betaStar_lt (P : Params) (hδ : 0 < P.delta)
    (hτ : 0 < P.tau) (hkx : 0 ≤ P.kx) (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0)
    (hβs : P.betaStar < P.beta) : ¬ IsLyapunovStable P.field P.iee := by
  obtain ⟨ε, η, hε0, hε1, hη, hrate⟩ := exists_opinionRate_ge_near_iee P hδ hτ hkx hu1 hA hβs
  have hkp0 : 0 < P.kp - 1 + P.u0 := by linarith
  have hkp : 0 < P.kp := by linarith
  have h1 : P.delta * P.kp < P.beta * (P.kp - 1 + P.u0) := by
    have := hβs
    rw [Params.betaStar, div_lt_iff₀ hkp0] at this
    exact this
  have hβ : 0 < P.beta := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hδ hkp]
  have hδβ : P.delta < P.beta := by nlinarith
  have hIΩ := iee_mem_stateSquare P hβ hδ.le hδβ.le
  refine not_isLyapunovStable_of_escape hε0 fun r hr => ?_
  have hm : 0 < min r ε := lt_min hr hε0
  set x₀ := min r ε / 2 with hx₀
  have hx₀0 : 0 < x₀ := half_pos hm
  have hx₀ε : x₀ < ε := by linarith [min_le_right r ε]
  have hx₀r : x₀ < r := by linarith [min_le_left r ε]
  have hz₀ : (![1 - P.delta / P.beta, x₀] : Fin 2 → ℝ) ∈ stateSquare := by
    rw [mem_stateSquare] at hIΩ ⊢
    simp only [Params.iee, Matrix.cons_val_zero, Matrix.cons_val_one] at hIΩ ⊢
    exact ⟨hIΩ.1, by linarith, by linarith⟩
  obtain ⟨z, hz0, hz, hzΩ⟩ := exists_isForwardSolution P hδ.le hτ hz₀
  refine ⟨z, hz, ?_, ?_⟩
  · rw [hz0, pi_norm_lt_iff hr]
    intro i
    fin_cases i <;> simp [Params.iee, abs_of_pos hx₀0, hx₀r, hr]
  · by_contra hall
    push Not at hall
    have hcomp (t : ℝ) (ht : 0 ≤ t) :
        |z t 0 - (1 - P.delta / P.beta)| < ε ∧ |z t 1| < ε := by
      have hn := hall t ht
      have h0 := lt_of_le_of_lt (norm_le_pi_norm (z t - P.iee) 0) hn
      have h1 := lt_of_le_of_lt (norm_le_pi_norm (z t - P.iee) 1) hn
      simp only [Params.iee, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_zero, Real.norm_eq_abs] at h0 h1
      exact ⟨h0, h1⟩
    have hgrowth (t : ℝ) (ht : 0 ≤ t) := mul_exp_le_of_hasDerivAt (u := fun t => z t 1)
      (u' := fun t => P.opinionRate (z t 0) (z t 1)) (k := η)
      (fun s hs => (hasDerivAt_pi.1 (hz s hs)) 1)
      (by simp [hz0, hx₀0])
      (fun s hs hpos => by
        have hΩ := mem_stateSquare.1 (hzΩ s hs)
        exact hrate (z s 0) (z s 1) hΩ.1.1 hΩ.1.2 (hcomp s hs).1 hpos
          (lt_of_le_of_lt (le_abs_self _) (hcomp s hs).2)) ht
    have hratio : 1 < ε / x₀ := (one_lt_div hx₀0).2 hx₀ε
    set T := Real.log (ε / x₀) / η with hT
    have hT0 : 0 ≤ T := div_nonneg (Real.log_nonneg hratio.le) hη.le
    have hgT := hgrowth T hT0
    have hexp : Real.exp (η * T) = ε / x₀ := by
      rw [hT, mul_div_cancel₀ _ hη.ne', Real.exp_log (by linarith)]
    simp only [hz0, Matrix.cons_val_one, Matrix.cons_val_zero, hexp] at hgT
    have : x₀ * (ε / x₀) = ε := by field_simp
    have hlt := lt_of_le_of_lt (le_abs_self _) (hcomp T hT0).2
    linarith

/-- **Transcritical exchange of stability at `β̄ = δ`.** Let `δ > 0`, `τ_x > 0`, `0 ≤ u_0 < 1`
and `k_p + u_0 > 1`. There is `r > 0` such that:

* for every `β̄ > 0`, the equilibria `z` with `‖z‖ < r` are exactly the IIFE `(0, 0)` and the
  IEE `(1 - δ / β̄, 0)`;
* the two branches meet at `β̄ = δ`, and the IEE prevalence `1 - δ / β̄` has derivative
  `1 / δ ≠ 0` there;
* for `0 < β̄ < δ` the IIFE is locally exponentially stable and the IEE is unstable;
* for `δ < β̄ < β̄*` the IIFE is unstable and the IEE is locally exponentially stable.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 ii)–iii), and the remark after its proof that the SIS
model (1) of §II-B has the same exchange of stability at `β̄ = δ`. -/
theorem transcritical_at_delta (P : Params) (hδ : 0 < P.delta) (hτ : 0 < P.tau)
    (hu0 : 0 ≤ P.u0) (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) :
    ∃ r > 0,
      (∀ b, 0 < b → ∀ z : Fin 2 → ℝ, ‖z‖ < r →
        ((P.withBeta b).field z = 0 ↔ z = iife ∨ z = (P.withBeta b).iee)) ∧
      (P.withBeta P.delta).iee = iife ∧
      HasDerivAt (fun b => (P.withBeta b).iee 0) (1 / P.delta) P.delta ∧
      (∀ b, 0 < b → b < P.delta →
        IsLocallyExponentiallyStable (P.withBeta b).field iife ∧
          ¬ IsLyapunovStable (P.withBeta b).field (P.withBeta b).iee) ∧
      (∀ b, P.delta < b → b < P.betaStar →
        ¬ IsLyapunovStable (P.withBeta b).field iife ∧
          IsLocallyExponentiallyStable (P.withBeta b).field (P.withBeta b).iee) := by
  have hkp : 0 < P.kp := by linarith
  set K := P.kp + |P.kx| + 1 with hK
  have hK0 : 0 < K := by positivity
  set r := min 1 ((1 - P.u0) / K) / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min one_pos (div_pos (by linarith) hK0))
  have hr1 : r ≤ 1 / 2 := by linarith [min_le_left 1 ((1 - P.u0) / K)]
  have hrK : r * K ≤ (1 - P.u0) / 2 := by
    have : min 1 ((1 - P.u0) / K) ≤ (1 - P.u0) / K := min_le_right _ _
    have : r ≤ (1 - P.u0) / K / 2 := by linarith
    calc r * K ≤ (1 - P.u0) / K / 2 * K := by gcongr
      _ = (1 - P.u0) / 2 := by field_simp
  refine ⟨r, hr0, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb z hz
    have hz0 : |z 0| < r := by
      have := lt_of_le_of_lt (norm_le_pi_norm z 0) hz
      rwa [Real.norm_eq_abs] at this
    have hz1 : |z 1| < r := by
      have := lt_of_le_of_lt (norm_le_pi_norm z 1) hz
      rwa [Real.norm_eq_abs] at this
    constructor
    · intro h
      rw [field_eq_zero_iff] at h
      have hτ' : (P.withBeta b).tau ≠ 0 := hτ.ne'
      have hx := (opinionRate_eq_zero_iff hτ').1 h.2
      have hu : |(P.withBeta b).urgency (z 0) (z 1)| < 1 := by
        simp only [Params.urgency, Params.withBeta_kp, Params.withBeta_kx, Params.withBeta_u0]
        have h1 : |P.kp * z 0| ≤ P.kp * r := by
          rw [abs_mul, abs_of_pos hkp]
          exact mul_le_mul_of_nonneg_left hz0.le hkp.le
        have h2 : |P.kx * z 1 ^ 2| ≤ |P.kx| * r := by
          rw [abs_mul, abs_pow]
          have : |z 1| ^ 2 ≤ r := by nlinarith [abs_nonneg (z 1)]
          exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
        have h3 : P.kp * r + |P.kx| * r ≤ (1 - P.u0) / 2 := by nlinarith
        rw [abs_lt]
        constructor
        · nlinarith [neg_abs_le (P.kp * z 0), neg_abs_le (P.kx * z 1 ^ 2)]
        · nlinarith [le_abs_self (P.kp * z 0), le_abs_self (P.kx * z 1 ^ 2)]
      have hx0 := eq_zero_of_eq_tanh hu hx
      have hinf := h.1
      simp only [Params.infectionRate, Params.withBeta_beta, Params.withBeta_delta, hx0,
        add_zero, mul_one] at hinf
      have hfac : z 0 * (b * (1 - z 0) - P.delta) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with hp | hp
      · left
        rw [eq_vec z, hp, hx0]
        rfl
      · right
        rw [eq_vec z, hx0]
        simp only [Params.iee, Params.withBeta_beta, Params.withBeta_delta]
        rw [vec_eq_iff]
        refine ⟨?_, rfl⟩
        field_simp
        linarith
    · rintro (rfl | rfl)
      · exact field_iife _
      · exact field_iee _ hb.ne'
  · simp only [Params.iee, Params.withBeta_beta, Params.withBeta_delta, div_self hδ.ne',
      sub_self]
    rfl
  · simp only [Params.iee, Params.withBeta_beta, Params.withBeta_delta, Matrix.cons_val_zero]
    have := ((hasDerivAt_const P.delta P.delta).div (hasDerivAt_id P.delta) hδ.ne').const_sub 1
    convert this using 1
    · rfl
    · change 1 / P.delta = -((0 * P.delta - P.delta * 1) / P.delta ^ 2)
      have hd : P.delta ≠ 0 := hδ.ne'
      rw [zero_mul, zero_sub, mul_one, neg_div, neg_neg, sq, div_mul_eq_div_div, div_self hd]
  · intro b hb hbδ
    exact ⟨iife_isLocallyExponentiallyStable _ hτ hbδ hu1,
      iee_not_isLyapunovStable_of_lt _ hb hbδ⟩
  · intro b hδb hbs
    exact ⟨iife_not_isLyapunovStable _ hδ.le hδb,
      iee_isLocallyExponentiallyStable _ hτ hδ hδb hA hbs⟩

private theorem opinion_eq_zero_of_infected_zero {P : Params} (hτ : P.tau ≠ 0)
    (hkx : P.kx ≤ 1 / 3) (hu1 : P.u0 < 1) {x : ℝ} (h : P.opinionRate 0 x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨-, -, hb⟩ := bound_of_eq_tanh hx ((opinionRate_eq_zero_iff hτ).1 h)
  simp only [Params.urgency, mul_zero, zero_add] at hb
  nlinarith [mul_nonneg (sub_nonneg.2 hkx) (sq_nonneg x)]

/-- **SIS equivalence for weak urgency (explicit condition).** Let `0 < β̄`, `0 < δ`, `τ_x ≠ 0`,
`k_p ≥ 0`, `k_x ≤ 1 / 3`, `u_0 < 1` and `k_p (2 β̄ - δ) ≤ 2 β̄ (1 - u_0)`. Then a state
`z ∈ Ω` is an equilibrium exactly when it is the IIFE `(0, 0)` or the IEE `(1 - δ / β̄, 0)`:
the steady states are those of the SIS model.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Theorem IV.2 and the nullcline reduction in its proof. -/
theorem field_eq_zero_iff_of_sisRegime (P : Params) (hβ : 0 < P.beta) (hδ : 0 < P.delta)
    (hτ : P.tau ≠ 0) (hkp : 0 ≤ P.kp) (hkx : P.kx ≤ 1 / 3) (hu1 : P.u0 < 1)
    (hreg : P.kp * (2 * P.beta - P.delta) ≤ 2 * P.beta * (1 - P.u0)) {z : Fin 2 → ℝ}
    (hz : z ∈ stateSquare) : P.field z = 0 ↔ z = iife ∨ z = P.iee := by
  constructor
  · intro h
    rw [field_eq_zero_iff] at h
    obtain ⟨⟨hp0, hp1⟩, -, -⟩ := mem_stateSquare.1 hz
    by_cases hx : z 1 = 0
    · have hinf := h.1
      simp only [Params.infectionRate, hx, add_zero, mul_one] at hinf
      have hfac : z 0 * (P.beta * (1 - z 0) - P.delta) = 0 := by linarith
      rcases mul_eq_zero.1 hfac with hp | hp
      · left
        rw [eq_vec z, hp, hx]
        rfl
      · right
        rw [eq_vec z, hx]
        simp only [Params.iee]
        rw [vec_eq_iff]
        refine ⟨?_, rfl⟩
        field_simp
        linarith
    · exfalso
      obtain ⟨habs, -, hb⟩ := bound_of_eq_tanh hx ((opinionRate_eq_zero_iff hτ).1 h.2)
      simp only [Params.urgency] at hb
      have hkpp : 1 - P.u0 ≤ P.kp * z 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hkx) (sq_nonneg (z 1))]
      have hp_ne : z 0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hkpp
        linarith
      have hkpos : 0 < P.kp := by
        rcases hkp.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_mul] at hkpp
          linarith
      have hinf := h.1
      have hfac : z 0 * (P.beta * (1 + z 1) * (1 - z 0) - P.delta) = 0 := by
        unfold Params.infectionRate at hinf
        linear_combination hinf
      have hb2 : P.beta * (1 + z 1) * (1 - z 0) = P.delta := by
        rcases mul_eq_zero.1 hfac with h' | h'
        · exact absurd h' hp_ne
        · linarith
      have hxl : -1 < z 1 := (abs_lt.1 habs).1
      have hxu : z 1 < 1 := (abs_lt.1 habs).2
      have hq : 0 ≤ P.beta * (1 - z 0) := mul_nonneg hβ.le (by linarith)
      have hb3 : (1 + z 1) * (P.beta * (1 - z 0)) = P.delta := by linear_combination hb2
      have hqpos : 0 < P.beta * (1 - z 0) := by
        rcases hq.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', mul_zero] at hb3
          linarith
      have h3 : P.delta < 2 * (P.beta * (1 - z 0)) := by
        nlinarith [mul_pos hqpos (by linarith : (0 : ℝ) < 1 - z 1)]
      have h4 : P.kp * (2 * P.beta * z 0) < P.kp * (2 * P.beta - P.delta) :=
        mul_lt_mul_of_pos_left (by linarith) hkpos
      have h5 : 2 * P.beta * (1 - P.u0) ≤ 2 * P.beta * (P.kp * z 0) :=
        mul_le_mul_of_nonneg_left hkpp (by linarith)
      nlinarith
  · rintro (rfl | rfl)
    · exact field_iife P
    · exact field_iee P hβ.ne'

/-- **SIS equivalence for small basal urgency.** Let `β̄, δ ∈ (0, 1)`, `τ_x ≠ 0`,
`k_p ∈ [0, 1]` and `k_x ≤ 1 / 3`. For every basal urgency `0 ≤ u_0 < δ / 2`, the equilibria in
`Ω` are exactly the IIFE `(0, 0)` and the IEE `(1 - δ / β̄, 0)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Theorem IV.2, which states this for all sufficiently small `u_0`;
here the bound `δ / 2` is explicit. -/
theorem sisEquivalence_of_lt_half_delta (P : Params) (hβ : P.beta ∈ Ioo 0 1)
    (hδ : P.delta ∈ Ioo 0 1) (hτ : P.tau ≠ 0) (hkp : P.kp ∈ Icc 0 1) (hkx : P.kx ≤ 1 / 3) :
    ∀ u, 0 ≤ u → u < P.delta / 2 → ∀ z ∈ stateSquare,
      ({ P with u0 := u } : Params).field z = 0 ↔ z = iife ∨ z = P.iee := by
  intro u hu0 huε z hz
  have hu1 : u < 1 := by linarith [hδ.2]
  have hreg : P.kp * (2 * P.beta - P.delta) ≤ 2 * P.beta * (1 - u) := by
    rcases le_or_gt (2 * P.beta - P.delta) 0 with h | h
    · nlinarith [hkp.1, hβ.1]
    · have h1 : P.kp * (2 * P.beta - P.delta) ≤ 2 * P.beta - P.delta := by
        nlinarith [hkp.2]
      have h2 : 2 * P.beta * u ≤ 2 * u := by nlinarith [hβ.2]
      nlinarith
  exact field_eq_zero_iff_of_sisRegime { P with u0 := u } hβ.1 hδ.1 hτ hkp.1 hkx hu1 hreg hz

/-- **Opinionated equilibria are the roots of `f₂`.** Let `β̄ ≠ 0`, `τ_x ≠ 0` and `k_p ≠ 0`. For
`p ≠ 0` and `x ≠ 0`, the state `(p, x)` is an equilibrium iff `x ∈ (-1, 1)`, `f₂(x) = 0` and
`p = 1 - δ / (β̄ (1 + x))`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, proof of Theorem IV.2, Eqs. (6)–(7), and Theorem IV.3. -/
theorem field_eq_zero_iff_of_ne_zero (P : Params) (hβ : P.beta ≠ 0) (hτ : P.tau ≠ 0)
    (hkp : P.kp ≠ 0) {p x : ℝ} (hp : p ≠ 0) (hx : x ≠ 0) :
    P.field ![p, x] = 0 ↔
      x ∈ Ioo (-1) 1 ∧ P.rootFunction x = 0 ∧ p = P.nullclinePrevalence x := by
  rw [field_eq_zero_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hi, ho⟩
    obtain ⟨habs, hart, -⟩ := bound_of_eq_tanh hx ((opinionRate_eq_zero_iff hτ).1 ho)
    have hx1 : x ∈ Ioo (-1) 1 := ⟨(abs_lt.1 habs).1, (abs_lt.1 habs).2⟩
    have h1x : 0 < 1 + x := by linarith [hx1.1]
    have hbx : P.beta * (1 + x) ≠ 0 := mul_ne_zero hβ h1x.ne'
    have hfac : p * (P.beta * (1 + x) * (1 - p) - P.delta) = 0 := by
      unfold Params.infectionRate at hi
      linear_combination hi
    have hb : P.beta * (1 + x) * (1 - p) = P.delta := by
      rcases mul_eq_zero.1 hfac with h | h
      · exact absurd h hp
      · linarith
    have hδ : P.delta / (P.beta * (1 + x)) = 1 - p := by
      rw [← hb]
      field_simp
    have hpeq : p = P.nullclinePrevalence x := by
      unfold Params.nullclinePrevalence
      rw [hδ]
      ring
    refine ⟨hx1, ?_, hpeq⟩
    have hf1 : (artanh x / x - P.kx * x ^ 2 - P.u0) / P.kp = p := by
      rw [hart, Params.urgency]
      field_simp
      ring
    unfold Params.rootFunction Params.opinionNullcline
    rw [hf1, hδ]
    ring
  · rintro ⟨hx1, hr, hpeq⟩
    have h1x : 0 < 1 + x := by linarith [hx1.1]
    have hbx : P.beta * (1 + x) ≠ 0 := mul_ne_zero hβ h1x.ne'
    have hδ : P.delta / (P.beta * (1 + x)) = 1 - p := by
      rw [hpeq]
      unfold Params.nullclinePrevalence
      ring
    constructor
    · have hb : P.beta * (1 + x) * (1 - p) = P.delta := by
        rw [← hδ]
        field_simp
      unfold Params.infectionRate
      linear_combination p * hb
    · rw [opinionRate_eq_zero_iff hτ]
      unfold Params.rootFunction Params.opinionNullcline at hr
      rw [hδ] at hr
      have h1 : (artanh x / x - P.kx * x ^ 2 - P.u0) / P.kp = p := by linarith
      rw [div_eq_iff hkp] at h1
      have hart : artanh x = P.urgency p x * x := by
        unfold Params.urgency
        have h2 : artanh x / x = p * P.kp + P.kx * x ^ 2 + P.u0 := by linarith
        rw [div_eq_iff hx] at h2
        rw [h2]
        ring
      rw [← hart, tanh_artanh hx1]

private theorem nullclinePrevalence_eq_of_root {P : Params} {x : ℝ}
    (hr : P.rootFunction x = 0) : P.nullclinePrevalence x = P.opinionNullcline x := by
  unfold Params.rootFunction at hr
  unfold Params.nullclinePrevalence
  linarith

private theorem opinionNullcline_ge {P : Params} (hkp : 0 < P.kp) (hkx : P.kx ≤ 1 / 3)
    {x : ℝ} (hx0 : x ≠ 0) (hx : x ∈ Ioo (-1) 1) : (1 - P.u0) / P.kp ≤ P.opinionNullcline x := by
  unfold Params.opinionNullcline
  have h := one_add_sq_div_three_le_artanh_div hx0 (abs_lt.2 ⟨hx.1, hx.2⟩)
  apply div_le_div_of_nonneg_right _ hkp.le
  nlinarith [mul_nonneg (sub_nonneg.2 hkx) (sq_nonneg x)]

/-- **Continuity of `f₂`.** If `β̄ ≠ 0`, the root function is continuous on
`(-1, 1) \ {0}`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Eq. (7). -/
theorem continuousOn_rootFunction (P : Params) (hβ : P.beta ≠ 0) :
    ContinuousOn P.rootFunction {x | x ∈ Ioo (-1) 1 ∧ x ≠ 0} := by
  have hA : ContinuousOn (fun x : ℝ => artanh x / x) {x | x ∈ Ioo (-1) 1 ∧ x ≠ 0} :=
    (continuousOn_artanh.mono fun x (hx : x ∈ {x : ℝ | x ∈ Ioo (-1) 1 ∧ x ≠ 0}) => hx.1).div
      continuousOn_id fun x (hx : x ∈ {x : ℝ | x ∈ Ioo (-1) 1 ∧ x ≠ 0}) => hx.2
  have hB : ContinuousOn (fun x : ℝ => P.delta / (P.beta * (1 + x)))
      {x | x ∈ Ioo (-1) 1 ∧ x ≠ 0} :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
      fun x hx => mul_ne_zero hβ (by linarith [hx.1.1])
  exact ((((hA.sub (continuousOn_const.mul (continuousOn_pow 2))).sub continuousOn_const).div_const
    P.kp).add hB).sub continuousOn_const

/-- **Limit of `f₂` at the origin.** If `β̄ ≠ 0`, then
`f₂(x) → (1 - u_0) / k_p + δ / β̄ - 1` as `x → 0`, `x ≠ 0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Eq. (7), with `artanh x / x → 1`. -/
theorem tendsto_rootFunction_zero (P : Params) (hβ : P.beta ≠ 0) :
    Tendsto P.rootFunction (𝓝[≠] 0) (𝓝 ((1 - P.u0) / P.kp + P.delta / P.beta - 1)) := by
  have h2 : Tendsto (fun x : ℝ => P.kx * x ^ 2) (𝓝[≠] 0) (𝓝 (P.kx * 0 ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun x : ℝ => P.delta / (P.beta * (1 + x))) (𝓝[≠] 0)
      (𝓝 (P.delta / (P.beta * (1 + 0)))) :=
    ((continuousAt_const.div (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
      (by simpa using hβ)).tendsto).mono_left nhdsWithin_le_nhds
  have := ((((tendsto_artanh_div_self.sub h2).sub_const P.u0).div_const P.kp).add h3).sub_const 1
  rw [show (1 - P.u0) / P.kp + P.delta / P.beta - 1 =
      (1 - P.kx * 0 ^ 2 - P.u0) / P.kp + P.delta / (P.beta * (1 + 0)) - 1 by simp]
  exact this

/-- **Sign of the limit of `f₂` at the origin.** Let `0 < β̄`, `0 < k_p` and `k_p + u_0 > 1`.
Then `(1 - u_0) / k_p + δ / β̄ - 1 < 0` iff `β̄ > β̄*`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV, Theorem IV.1 ii) (definition of `β̄*`) and Eq. (7). -/
theorem limit_rootFunction_neg_iff (P : Params) (hβ : 0 < P.beta) (hkp : 0 < P.kp)
    (hA : 1 < P.kp + P.u0) :
    (1 - P.u0) / P.kp + P.delta / P.beta - 1 < 0 ↔ P.betaStar < P.beta := by
  have hkp0 : 0 < P.kp - 1 + P.u0 := by linarith
  have e : (1 - P.u0) / P.kp + P.delta / P.beta - 1 =
      (P.delta * P.kp - P.beta * (P.kp - 1 + P.u0)) / (P.kp * P.beta) := by
    field_simp
    ring
  rw [e, div_lt_iff₀ (mul_pos hkp hβ), zero_mul, Params.betaStar, div_lt_iff₀ hkp0]
  constructor <;> intro h <;> linarith

/-- **`f₂` blows up at `1`.** If `0 < β̄`, `0 ≤ δ` and `0 < k_p`, then `f₂(x) → ∞` as
`x → 1⁻`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Eq. (7) (`artanh x → ∞` as `x → 1⁻`). -/
theorem tendsto_rootFunction_one (P : Params) (hβ : 0 < P.beta) (hδ : 0 ≤ P.delta)
    (hkp : 0 < P.kp) : Tendsto P.rootFunction (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun x => artanh x + (-|P.kx| - P.u0)) (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_artanh_nhdsLT_one
  have h3 := tendsto_atTop_add_const_right _ (-1) (h1.atTop_div_const hkp)
  refine tendsto_atTop_mono' _ ?_ h3
  have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ioo 0 1 := Ioo_mem_nhdsLT (by norm_num)
  refine hev.mono fun x hx => ?_
  have ha : artanh x ≤ artanh x / x :=
    le_div_self (artanh_nonneg hx.1.le) hx.1 hx.2.le
  have hk : P.kx * x ^ 2 ≤ |P.kx| := by
    have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    calc P.kx * x ^ 2 ≤ |P.kx| * x ^ 2 := by gcongr; exact le_abs_self _
      _ ≤ |P.kx| * 1 := by gcongr
      _ = |P.kx| := mul_one _
  have hd : 0 ≤ P.delta / (P.beta * (1 + x)) :=
    div_nonneg hδ (mul_nonneg hβ.le (by linarith [hx.1]))
  have h4 : (artanh x + (-|P.kx| - P.u0)) / P.kp ≤ (artanh x / x - P.kx * x ^ 2 - P.u0) / P.kp :=
    div_le_div_of_nonneg_right (by linarith) hkp.le
  unfold Params.rootFunction Params.opinionNullcline
  linarith

/-- **`f₂` blows up at `-1`.** If `0 < β̄`, `0 < δ` and `0 < k_p`, then `f₂(x) → ∞` as
`x → -1⁺`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Eq. (7) (`δ / (β̄ (1 + x)) → ∞` as `x → -1⁺`). -/
theorem tendsto_rootFunction_neg_one (P : Params) (hβ : 0 < P.beta) (hδ : 0 < P.delta)
    (hkp : 0 < P.kp) : Tendsto P.rootFunction (𝓝[>] (-1)) atTop := by
  have hsub : Tendsto (fun x : ℝ => 1 + x) (𝓝[>] (-1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 1 + x) (𝓝 (-1)) (𝓝 (1 + -1)) :=
        tendsto_const_nhds.add tendsto_id
      simpa using this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun x hx => by
        simp only [mem_Ioi] at hx ⊢
        linarith
  have h1 : Tendsto (fun x : ℝ => P.delta / P.beta * (1 + x)⁻¹) (𝓝[>] (-1)) atTop :=
    (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (div_pos hδ hβ)
  have h2 := tendsto_atTop_add_const_right _ ((1 - |P.kx| - P.u0) / P.kp - 1) h1
  refine tendsto_atTop_mono' _ ?_ h2
  have hev : ∀ᶠ x in 𝓝[>] (-1 : ℝ), x ∈ Ioo (-1) 0 := Ioo_mem_nhdsGT (by norm_num)
  refine hev.mono fun x hx => ?_
  have hx0 : x ≠ 0 := hx.2.ne
  have h1x : 0 < 1 + x := by linarith [hx.1]
  have ha := one_add_sq_div_three_le_artanh_div hx0 (abs_lt.2 ⟨hx.1, by linarith [hx.2]⟩)
  have hk : P.kx * x ^ 2 ≤ |P.kx| := by
    have hsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    calc P.kx * x ^ 2 ≤ |P.kx| * x ^ 2 := by gcongr; exact le_abs_self _
      _ ≤ |P.kx| * 1 := by gcongr
      _ = |P.kx| := mul_one _
  have h4 : (1 - |P.kx| - P.u0) / P.kp ≤ (artanh x / x - P.kx * x ^ 2 - P.u0) / P.kp :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg x]) hkp.le
  have h5 : P.delta / P.beta * (1 + x)⁻¹ = P.delta / (P.beta * (1 + x)) := by
    field_simp
  unfold Params.rootFunction Params.opinionNullcline
  linarith

private theorem beta_facts {P : Params} (hδ : 0 < P.delta) (hu1 : P.u0 < 1)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) :
    0 < P.kp ∧ 0 < P.beta ∧ P.delta < P.beta := by
  have hkp0 : 0 < P.kp - 1 + P.u0 := by linarith
  have hkp : 0 < P.kp := by linarith
  have h1 : P.delta * P.kp < P.beta * (P.kp - 1 + P.u0) := by
    have := hβs
    rw [Params.betaStar, div_lt_iff₀ hkp0] at this
    exact this
  have hβ : 0 < P.beta := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hδ hkp]
  exact ⟨hkp, hβ, by nlinarith⟩

/-- **A positive opinionated root above the second threshold.** Let `δ > 0`, `u_0 < 1`,
`k_p + u_0 > 1` and `β̄ > β̄*`. Then `f₂` has a root `x ∈ (0, 1)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Eq. (7) and Fig. 1 (two opinionated roots for `β̄ > β̄*`). -/
theorem exists_mem_opinionatedRoots_pos (P : Params) (hδ : 0 < P.delta) (hu1 : P.u0 < 1)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) :
    ∃ x ∈ Ioo 0 1, x ∈ P.opinionatedRoots := by
  obtain ⟨hkp, hβ, -⟩ := beta_facts hδ hu1 hA hβs
  have hL := (limit_rootFunction_neg_iff P hβ hkp hA).2 hβs
  have hev := ((tendsto_rootFunction_zero P hβ.ne').eventually (gt_mem_nhds hL)).filter_mono
    (nhdsWithin_mono _ fun x (hx : x ∈ Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0))
  obtain ⟨a, ha, ha'⟩ := (hev.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨b, hb, hb'⟩ := (((tendsto_rootFunction_one P hβ hδ.le hkp).eventually
    (eventually_gt_atTop 0)).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  have hsub : uIcc a b ⊆ {x | x ∈ Ioo (-1) 1 ∧ x ≠ 0} := by
    intro x hx
    have h1 := (Set.uIcc_subset_Icc (show a ∈ Icc 0 1 from ⟨ha'.1.le, ha'.2.le⟩)
      (show b ∈ Icc 0 1 from ⟨hb'.1.le, hb'.2.le⟩)) hx
    have hxa : min a b ≤ x := hx.1
    have hpos : 0 < x := lt_of_lt_of_le (lt_min ha'.1 hb'.1) hxa
    have hlt : x < 1 := lt_of_le_of_lt hx.2 (max_lt ha'.2 hb'.2)
    exact ⟨⟨by linarith, hlt⟩, hpos.ne'⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc ((continuousOn_rootFunction P hβ.ne').mono hsub)
    (show (0 : ℝ) ∈ uIcc (P.rootFunction a) (P.rootFunction b) from
      Set.mem_uIcc.2 (Or.inl ⟨ha.le, hb.le⟩))
  have hcs := hsub hc
  have hcpos : 0 < c := lt_of_lt_of_le (lt_min ha'.1 hb'.1) hc.1
  exact ⟨c, ⟨hcpos, hcs.1.2⟩, hcs.1, hcs.2, hc0⟩

/-- **A negative opinionated root above the second threshold.** Let `δ > 0`, `u_0 < 1`,
`k_p + u_0 > 1` and `β̄ > β̄*`. Then `f₂` has a root `x ∈ (-1, 0)`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Eq. (7) and Fig. 1 (two opinionated roots for `β̄ > β̄*`). -/
theorem exists_mem_opinionatedRoots_neg (P : Params) (hδ : 0 < P.delta) (hu1 : P.u0 < 1)
    (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) :
    ∃ x ∈ Ioo (-1) 0, x ∈ P.opinionatedRoots := by
  obtain ⟨hkp, hβ, -⟩ := beta_facts hδ hu1 hA hβs
  have hL := (limit_rootFunction_neg_iff P hβ hkp hA).2 hβs
  have hev := ((tendsto_rootFunction_zero P hβ.ne').eventually (gt_mem_nhds hL)).filter_mono
    (nhdsWithin_mono _ fun x (hx : x ∈ Iio (0 : ℝ)) => (ne_of_lt hx : x ≠ 0))
  obtain ⟨a, ha, ha'⟩ := (hev.and (Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num))).exists
  obtain ⟨b, hb, hb'⟩ := (((tendsto_rootFunction_neg_one P hβ hδ hkp).eventually
    (eventually_gt_atTop 0)).and (Ioo_mem_nhdsGT (show (-1 : ℝ) < 0 by norm_num))).exists
  have hsub : uIcc a b ⊆ {x | x ∈ Ioo (-1) 1 ∧ x ≠ 0} := by
    intro x hx
    have hxa : min a b ≤ x := hx.1
    have hneg : x < 0 := lt_of_le_of_lt hx.2 (max_lt ha'.2 hb'.2)
    have hgt : -1 < x := lt_of_lt_of_le (lt_min ha'.1 hb'.1) hxa
    exact ⟨⟨hgt, by linarith⟩, hneg.ne⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc ((continuousOn_rootFunction P hβ.ne').mono hsub)
    (show (0 : ℝ) ∈ uIcc (P.rootFunction a) (P.rootFunction b) from
      Set.mem_uIcc.2 (Or.inl ⟨ha.le, hb.le⟩))
  have hcs := hsub hc
  have hcneg : c < 0 := lt_of_le_of_lt hc.2 (max_lt ha'.2 hb'.2)
  exact ⟨c, ⟨hcs.1.1, hcneg⟩, hcs.1, hcs.2, hc0⟩

private theorem nullclinePrevalence_lt_one {P : Params} (hβ : 0 < P.beta) (hδ : 0 < P.delta)
    {x : ℝ} (hx : -1 < x) : P.nullclinePrevalence x < 1 := by
  unfold Params.nullclinePrevalence
  have : 0 < P.delta / (P.beta * (1 + x)) := div_pos hδ (mul_pos hβ (by linarith))
  linarith

private theorem nullclinePrevalence_lt_iff {P : Params} (hβ : 0 < P.beta) (hδ : 0 < P.delta)
    {x : ℝ} (hx : -1 < x) : P.nullclinePrevalence x < 1 - P.delta / P.beta ↔ x < 0 := by
  unfold Params.nullclinePrevalence
  have h1x : 0 < 1 + x := by linarith
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_left hδ hβ (mul_pos hβ h1x)]
  constructor <;> intro h <;> nlinarith

private theorem lt_nullclinePrevalence_iff {P : Params} (hβ : 0 < P.beta) (hδ : 0 < P.delta)
    {x : ℝ} (hx : -1 < x) : 1 - P.delta / P.beta < P.nullclinePrevalence x ↔ 0 < x := by
  unfold Params.nullclinePrevalence
  have h1x : 0 < 1 + x := by linarith
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_left hδ (mul_pos hβ h1x) hβ]
  constructor <;> intro h <;> nlinarith

/-- **An opinionated endemic equilibrium above the second threshold.** Let `δ > 0`, `τ_x ≠ 0`,
`u_0 < 1`, `k_p + u_0 > 1` and `β̄ > β̄*`. Then there is a root `x* ∈ (0, 1)` of `f₂` such that
`(1 - δ / (β̄ (1 + x*)), x*)` is an equilibrium in `Ω`. In particular, without an upper bound on
`β̄` the equilibria are not only those of the SIS model.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Eq. (7), Theorem IV.3 and Fig. 1B. -/
theorem exists_opinionated_equilibrium (P : Params) (hδ : 0 < P.delta) (hτ : P.tau ≠ 0)
    (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta) :
    ∃ x ∈ Ioo 0 1, x ∈ P.opinionatedRoots ∧ P.oee x ∈ stateSquare ∧
      P.field (P.oee x) = 0 := by
  obtain ⟨hkp, hβ, hδβ⟩ := beta_facts hδ hu1 hA hβs
  obtain ⟨x, hx, hroot⟩ := exists_mem_opinionatedRoots_pos P hδ hu1 hA hβs
  have hpI : 0 < 1 - P.delta / P.beta := by
    rw [sub_pos, div_lt_one hβ]
    exact hδβ
  have hp0 : 0 < P.nullclinePrevalence x :=
    hpI.trans ((lt_nullclinePrevalence_iff hβ hδ (by linarith [hx.1])).2 hx.1)
  have hp1 := nullclinePrevalence_lt_one hβ hδ (x := x) (by linarith [hx.1])
  refine ⟨x, hx, hroot, ?_, ?_⟩
  · rw [mem_stateSquare]
    simp only [Params.oee, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨hp0.le, hp1.le⟩, by linarith [hx.1], hx.2.le⟩
  · exact (field_eq_zero_iff_of_ne_zero P hβ.ne' hτ hkp.ne' hp0.ne' hx.1.ne').2
      ⟨hroot.1, hroot.2.2, rfl⟩

/-- **Exactly four equilibria, ordered prevalences.** Let `δ > 0`, `τ_x ≠ 0`, `k_x ≤ 1 / 3`,
`u_0 < 1`, `k_p + u_0 > 1` and `β̄ > β̄*`, and suppose the roots of `f₂` in `(-1, 1) \ {0}` are
exactly `x*₋ ≤ x*₊`. Then `x*₋ < 0 < x*₊`; the equilibria in `Ω` are exactly the IIFE, the IEE,
the risk-seeking `OEE⁺ = (p*₊, x*₊)` and the risk-averse `OEE⁻ = (p*₋, x*₋)`, where
`p*± = 1 - δ / (β̄ (1 + x*±))`; these four states are distinct; and
`p*₋ < 1 - δ / β̄ < p*₊`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Corollary IV.1 i) and iii). -/
theorem equilibriaIn_eq_of_two_roots (P : Params) (hδ : 0 < P.delta) (hτ : P.tau ≠ 0)
    (hkx : P.kx ≤ 1 / 3) (hu1 : P.u0 < 1) (hA : 1 < P.kp + P.u0) (hβs : P.betaStar < P.beta)
    {xm xp : ℝ} (hle : xm ≤ xp) (hroots : P.opinionatedRoots = {xm, xp}) :
    xm < 0 ∧ 0 < xp ∧ equilibriaIn P = {iife, P.iee, P.oee xp, P.oee xm} ∧
      (equilibriaIn P).encard = 4 ∧
      P.nullclinePrevalence xm < 1 - P.delta / P.beta ∧
      1 - P.delta / P.beta < P.nullclinePrevalence xp := by
  obtain ⟨hkp, hβ, hδβ⟩ := beta_facts hδ hu1 hA hβs
  obtain ⟨a, ha, har⟩ := exists_mem_opinionatedRoots_pos P hδ hu1 hA hβs
  obtain ⟨c, hc, hcr⟩ := exists_mem_opinionatedRoots_neg P hδ hu1 hA hβs
  have hmr : xm ∈ P.opinionatedRoots := by rw [hroots]; exact mem_insert _ _
  have hpr : xp ∈ P.opinionatedRoots := by rw [hroots]; exact mem_insert_of_mem _ rfl
  rw [hroots, mem_insert_iff, mem_singleton_iff] at har hcr
  have hxm : xm < 0 := by
    rcases hcr with h | h
    · rw [← h]; exact hc.2
    · linarith [hc.2]
  have hxp : 0 < xp := by
    rcases har with h | h
    · linarith [ha.1]
    · rw [← h]; exact ha.1
  have hpI : 0 < 1 - P.delta / P.beta := by
    rw [sub_pos, div_lt_one hβ]
    exact hδβ
  have hpm : P.nullclinePrevalence xm < 1 - P.delta / P.beta :=
    (nullclinePrevalence_lt_iff hβ hδ hmr.1.1).2 hxm
  have hpp : 1 - P.delta / P.beta < P.nullclinePrevalence xp :=
    (lt_nullclinePrevalence_iff hβ hδ hpr.1.1).2 hxp
  have hpm0 : 0 < P.nullclinePrevalence xm := by
    rw [nullclinePrevalence_eq_of_root hmr.2.2]
    exact lt_of_lt_of_le (div_pos (by linarith) hkp) (opinionNullcline_ge hkp hkx hmr.2.1 hmr.1)
  have hoee (x : ℝ) (hx : x ∈ P.opinionatedRoots) (hp0 : 0 < P.nullclinePrevalence x) :
      P.oee x ∈ equilibriaIn P := by
    refine ⟨?_, (field_eq_zero_iff_of_ne_zero P hβ.ne' hτ hkp.ne' hp0.ne' hx.2.1).2
      ⟨hx.1, hx.2.2, rfl⟩⟩
    rw [mem_stateSquare]
    simp only [Params.oee, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨hp0.le, (nullclinePrevalence_lt_one hβ hδ hx.1.1).le⟩, hx.1.1.le, hx.1.2.le⟩
  have hset : equilibriaIn P = {iife, P.iee, P.oee xp, P.oee xm} := by
    ext z
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz, hf⟩
      have hf' := (field_eq_zero_iff P z).1 hf
      by_cases hx : z 1 = 0
      · have hinf := hf'.1
        simp only [Params.infectionRate, hx, add_zero, mul_one] at hinf
        have hfac : z 0 * (P.beta * (1 - z 0) - P.delta) = 0 := by linarith
        rcases mul_eq_zero.1 hfac with hp | hp
        · left
          rw [eq_vec z, hp, hx]
          rfl
        · right; left
          rw [eq_vec z, hx]
          simp only [Params.iee]
          rw [vec_eq_iff]
          refine ⟨?_, rfl⟩
          field_simp
          linarith
      · by_cases hp : z 0 = 0
        · exfalso
          have ho := hf'.2
          rw [hp] at ho
          exact hx (opinion_eq_zero_of_infected_zero hτ hkx hu1 ho)
        · have hf2 : P.field ![z 0, z 1] = 0 := by rw [← eq_vec z]; exact hf
          obtain ⟨hx1, hr, hpeq⟩ :=
            (field_eq_zero_iff_of_ne_zero P hβ.ne' hτ hkp.ne' hp hx).1 hf2
          have hmem : z 1 ∈ P.opinionatedRoots := ⟨hx1, hx, hr⟩
          rw [hroots, mem_insert_iff, mem_singleton_iff] at hmem
          rcases hmem with h | h
          · right; right; right
            rw [eq_vec z, hpeq, h]
            rfl
          · right; right; left
            rw [eq_vec z, hpeq, h]
            rfl
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨?_, field_iife P⟩
        rw [mem_stateSquare]
        simp [iife]
      · exact ⟨iee_mem_stateSquare P hβ hδ.le hδβ.le, field_iee P hβ.ne'⟩
      · exact hoee xp hpr (hpI.trans hpp)
      · exact hoee xm hmr hpm0
  have hne {u v : Fin 2 → ℝ} (h : u 1 ≠ v 1) : u ≠ v := fun huv => h (by rw [huv])
  have h1 : iife ∉ ({P.iee, P.oee xp, P.oee xm} : Set (Fin 2 → ℝ)) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h => ?_, hne (by simpa [iife, Params.oee] using hxp.ne),
      hne (by simpa [iife, Params.oee] using hxm.ne')⟩
    have := congrFun h 0
    simp [iife, Params.iee] at this
    linarith
  have h2 : P.iee ∉ ({P.oee xp, P.oee xm} : Set (Fin 2 → ℝ)) := by
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hne (by simpa [Params.iee, Params.oee] using hxp.ne),
      hne (by simpa [Params.iee, Params.oee] using hxm.ne')⟩
  have h3 : P.oee xp ∉ ({P.oee xm} : Set (Fin 2 → ℝ)) := by
    simp only [mem_singleton_iff]
    exact hne (by simpa [Params.oee] using (hxm.trans hxp).ne')
  refine ⟨hxm, hxp, hset, ?_, hpm, hpp⟩
  rw [hset, Set.encard_insert_of_notMem h1, Set.encard_insert_of_notMem h2,
    Set.encard_insert_of_notMem h3, Set.encard_singleton]
  norm_num

/-- **Risk seeking persists.** Let `δ ≥ 0`, `τ_x > 0` and `k_p, k_x, u_0 ≥ 0`. Along every forward
solution starting in `Ω` with `x(0) > 0`, the opinion stays positive:
`x(t) ≥ x(0) e^{-t / τ_x} > 0` for all `t ≥ 0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Corollary IV.1 ii). -/
theorem opinion_pos_of_pos (P : Params) (hδ : 0 ≤ P.delta) (hτ : 0 < P.tau) (hkp : 0 ≤ P.kp)
    (hkx : 0 ≤ P.kx) (hu0 : 0 ≤ P.u0) {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z)
    (hz0 : z 0 ∈ stateSquare) (hx0 : 0 < z 0 1) {t : ℝ} (ht : 0 ≤ t) :
    z 0 1 * Real.exp (-1 / P.tau * t) ≤ z t 1 ∧ 0 < z t 1 := by
  have hb := mul_exp_le_of_hasDerivAt (u := fun s => z s 1)
    (u' := fun s => P.opinionRate (z s 0) (z s 1)) (k := -1 / P.tau)
    (fun s hs => (hasDerivAt_pi.1 (hz s hs)) 1) hx0 (fun s hs hpos => by
      have hΩ := mem_stateSquare.1 (mapsTo_stateSquare P hδ hτ hz hz0 hs)
      have hu : 0 ≤ P.urgency (z s 0) (z s 1) :=
        add_nonneg (add_nonneg (mul_nonneg hkp hΩ.1.1) (mul_nonneg hkx (sq_nonneg _))) hu0
      have htn := tanh_nonneg (mul_nonneg hu hpos.le)
      have he : -1 / P.tau * z s 1 = -z s 1 / P.tau := by ring
      change -1 / P.tau * z s 1 ≤ (-z s 1 + tanh (P.urgency (z s 0) (z s 1) * z s 1)) / P.tau
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) hτ.le) ht
  exact ⟨hb, lt_of_lt_of_le (mul_pos hx0 (Real.exp_pos _)) hb⟩

/-- **Risk aversion persists.** Let `δ ≥ 0`, `τ_x > 0` and `k_p, k_x, u_0 ≥ 0`. Along every
forward solution starting in `Ω` with `x(0) < 0`, the opinion stays negative:
`x(t) ≤ x(0) e^{-t / τ_x} < 0` for all `t ≥ 0`.

Source: M. Ordorica Arango, A. Bizyaeva, S. A. Levin and N. E. Leonard (2025),
arXiv:2410.12993, §IV-A, Corollary IV.1 ii). -/
theorem opinion_neg_of_neg (P : Params) (hδ : 0 ≤ P.delta) (hτ : 0 < P.tau) (hkp : 0 ≤ P.kp)
    (hkx : 0 ≤ P.kx) (hu0 : 0 ≤ P.u0) {z : ℝ → Fin 2 → ℝ} (hz : IsForwardSolution P.field z)
    (hz0 : z 0 ∈ stateSquare) (hx0 : z 0 1 < 0) {t : ℝ} (ht : 0 ≤ t) :
    z t 1 ≤ z 0 1 * Real.exp (-1 / P.tau * t) ∧ z t 1 < 0 := by
  have hb := mul_exp_le_of_hasDerivAt (u := fun s => -z s 1)
    (u' := fun s => -P.opinionRate (z s 0) (z s 1)) (k := -1 / P.tau)
    (fun s hs => ((hasDerivAt_pi.1 (hz s hs)) 1).neg) (by simpa using hx0) (fun s hs hpos => by
      have hΩ := mem_stateSquare.1 (mapsTo_stateSquare P hδ hτ hz hz0 hs)
      have hu : 0 ≤ P.urgency (z s 0) (z s 1) :=
        add_nonneg (add_nonneg (mul_nonneg hkp hΩ.1.1) (mul_nonneg hkx (sq_nonneg _))) hu0
      have htn := tanh_nonneg (mul_nonneg hu hpos.le)
      have hodd : tanh (P.urgency (z s 0) (z s 1) * -z s 1) =
          -tanh (P.urgency (z s 0) (z s 1) * z s 1) := by
        rw [mul_neg, tanh_neg]
      have he : -1 / P.tau * -z s 1 = z s 1 / P.tau := by ring
      change -1 / P.tau * -z s 1 ≤ -((-z s 1 + tanh (P.urgency (z s 0) (z s 1) * z s 1)) / P.tau)
      rw [he, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hτ.le) ht
  have h2 : z t 1 ≤ z 0 1 * Real.exp (-1 / P.tau * t) := by linarith
  exact ⟨h2, lt_of_le_of_lt h2 (mul_neg_of_neg_of_pos hx0 (Real.exp_pos _))⟩

end Domains.Biology.Epidemiology.OpinionDrivenSIS
