/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Germinal-center competitive affinity exclusion

B-cell clones competing for a single limiting antigen pool under Michaelis–Menten uptake:
only the highest-affinity clone survives.
-/

@[expose] public section

namespace WantedExt.Biology.GerminalCenterAffinityExclusionWanted

open Filter
open scoped Topology BigOperators

/-- Parameters of the germinal-center competition model with `n` clones: common maximal
division rate `rhomax` (`ρ_max`), clonal loss rate `dB` (`d_B`), antigen supply rate `SA`
(`S_A`), antigen clearance rate `dA` (`d_A`), consumption coefficients `gamma i` (`γ_i`) and
binding affinities `K i` (`K_i`). The structure imposes no sign or ordering constraints. -/
structure Params (n : ℕ) where
  rhomax : ℝ
  dB : ℝ
  SA : ℝ
  dA : ℝ
  gamma : Fin n → ℝ
  K : Fin n → ℝ

/-- Clonal abundances `B` and shared antigen `A`: `z.1 i = B_i`, `z.2 = A`. -/
abbrev State (n : ℕ) := (Fin n → ℝ) × ℝ

/-- Michaelis–Menten uptake rate of clone `i` at antigen level `A`:
`ρ_max K_i A / (1 + K_i A)`. -/
noncomputable def uptake {n : ℕ} (p : Params n) (A : ℝ) (i : Fin n) : ℝ :=
  p.rhomax * p.K i * A / (1 + p.K i * A)

/-- Break-even antigen threshold of clone `i`: `A_i^* = d_B / (K_i (ρ_max - d_B))`. -/
noncomputable def breakEven {n : ℕ} (p : Params n) (i : Fin n) : ℝ :=
  p.dB / (p.K i * (p.rhomax - p.dB))

/-- The competition vector field: `B_i' = (uptake_i(A) - d_B) B_i` and
`A' = S_A - d_A A - ∑ i, γ_i uptake_i(A) B_i`. -/
noncomputable def field {n : ℕ} (p : Params n) (z : State n) : State n :=
  ((fun i => (uptake p z.2 i - p.dB) * z.1 i),
    p.SA - p.dA * z.2 - ∑ i, p.gamma i * uptake p z.2 i * z.1 i)

/-- A forward integral curve; at time zero the derivative is taken within `[0, ∞)`. -/
def IsSolution {n : ℕ} (p : Params n) (z : ℝ → State n) : Prop :=
  IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0)

/-- The single-clone equilibrium where only clone `1` (index `0`) survives, with
`A^* = A_1^*` and `B_1^* = (S_A - d_A A_1^*) / (γ_1 d_B)`. -/
noncomputable def singleClone {n : ℕ} (p : Params (n + 2)) : State (n + 2) :=
  ((fun i => if i = 0 then (p.SA - p.dA * breakEven p 0) / (p.gamma 0 * p.dB) else 0),
    breakEven p 0)

/-- **Germinal-center competitive affinity exclusion.** For `n + 2` clones indexed by
`Fin (n + 2)` (index `0` is clone `1`, the highest-affinity clone), with `ρ_max > d_B > 0`,
`S_A > 0`, `d_A > 0`, `γ_i > 0`, `K_i > 0` and strictly decreasing affinities
(`i < j → K_j < K_i`):

1. Break-even thresholds are positive and strictly increasing with the clone index, and no
equilibrium has two distinct clones simultaneously positive.
2. Every solution with positive initial data has bounded forward trajectory, antigen
`liminf` bounded away from zero, and every lower-affinity clone goes extinct.
3. A positive single-clone equilibrium with only clone `1` present exists if and only if
`A_1^* < S_A / d_A`; it is then unique with the displayed formulas.

The source's `n ≥ 2` is encoded as `n + 2`; boundedness is `Bornology.IsBounded` of the
forward trajectory image.

Sources: S. B. Hsu, S. Hubbell and P. Waltman, "A mathematical theory for single-nutrient
competition in continuous cultures of micro-organisms", SIAM Journal on Applied Mathematics
32(2) (1977), 366–383, https://doi.org/10.1137/0132030; H. L. Smith and P. Waltman, The Theory
of the Chemostat: Dynamics of Microbial Competition, Cambridge University Press (1995),
Chapter 2, https://doi.org/10.1017/CBO9780511530043; T. B. Kepler and A. S. Perelson,
"Somatic hypermutation in B cells: an optimal control treatment", Journal of Theoretical
Biology 164(1) (1993), 37–64, https://doi.org/10.1006/jtbi.1993.1139. -/
theorem_wanted competitive_exclusion (n : ℕ) (p : Params (n + 2))
    (hrho : p.dB < p.rhomax) (hdB : 0 < p.dB)
    (hSA : 0 < p.SA) (hdA : 0 < p.dA)
    (hgamma : ∀ i, 0 < p.gamma i)
    (hKpos : ∀ i, 0 < p.K i)
    (hKord : ∀ i j, i < j → p.K j < p.K i) :
    (∀ i, 0 < breakEven p i) ∧
    (∀ i j, i < j → breakEven p i < breakEven p j) ∧
    (∀ e, field p e = 0 → ∀ i j, 0 < e.1 i → 0 < e.1 j → i = j) ∧
    (∀ z : ℝ → State (n + 2), IsSolution p z →
      (∀ i, 0 < (z 0).1 i) → 0 < (z 0).2 →
        Bornology.IsBounded (z '' Set.Ici 0) ∧
        Filter.liminf (fun t => (z t).2) atTop > 0 ∧
        ∀ i, i ≠ 0 → Tendsto (fun t => (z t).1 i) atTop (𝓝 0)) ∧
    (field p (singleClone p) = 0 ∧
      (∀ i, i ≠ 0 → (singleClone p).1 i = 0) ∧
      (singleClone p).2 = breakEven p 0 ∧
      (singleClone p).1 0 = (p.SA - p.dA * breakEven p 0) / (p.gamma 0 * p.dB) ∧
      ((0 < (singleClone p).1 0 ∧ 0 < (singleClone p).2) ↔
        breakEven p 0 < p.SA / p.dA) ∧
      ∀ e, field p e = 0 → 0 < e.1 0 → (∀ i, i ≠ 0 → e.1 i = 0) → 0 < e.2 →
        e = singleClone p ∧ e.2 = breakEven p 0 ∧
        e.1 0 = (p.SA - p.dA * breakEven p 0) / (p.gamma 0 * p.dB))

end WantedExt.Biology.GerminalCenterAffinityExclusionWanted
