/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Persistence and one-species extinction in the obligate–facultative social parasite model

For host density `x₁` and parasite density `x₂`, with parasitism efficiency `a`, handling time `h`,
conversion efficiency `e` and parasite death rate `d` from searching and attacking hosts,

`x₁' = x₁ [r₁ (1 - x₁ / K₁) - a x₂ / (1 + h a x₁)]`,
`x₂' = x₂ [e a x₁ / (1 + h a x₁) - d + r₂ (1 - x₂ / K₂)]`

(`field`; `r₁, K₁, K₂, a, h, e > 0`, `r₂ ≥ 0`, `d ≥ 0`). The parasite is obligate if `d > r₂` and
facultative if `d < r₂`. Stability notions are relative to the closed quadrant and conditional on
forward integral curves; saddles are the library's hyperbolic saddles.

Source: Y. Kang and J. H. Fewell, "Co-evolutionary dynamics of a host-parasite interaction model:
obligate versus facultative social parasitism", arXiv:1505.04348 (2015),
<https://doi.org/10.48550/arXiv.1505.04348>, Proposition 3.1 and Theorems 3.1–3.3;
published version Natural Resource Modeling 28(4) (2015), 398–455,
<https://doi.org/10.1111/nrm.12078>; locators refer to the arXiv version.
-/

@[expose] public section

namespace WantedExt.Biology.SocialParasiteHostPersistenceWanted

open Filter Set Topology

/-- The parameters of the host–parasite model: the host growth rate `r₁` and capacity `K₁`, the
parasite growth rate `r₂` and capacity `K₂`, the parasitism efficiency `a`, the handling time `h`,
the conversion efficiency `e` and the parasite death rate `d`.

Source: Kang and Fewell (2015), the model of Section 2, <https://doi.org/10.48550/arXiv.1505.04348>.
-/
structure Params where
  /-- The host growth rate `r₁`. -/
  r₁ : ℝ
  /-- The host capacity `K₁`. -/
  K₁ : ℝ
  /-- The parasite growth rate `r₂`. -/
  r₂ : ℝ
  /-- The parasite capacity `K₂`. -/
  K₂ : ℝ
  /-- The parasitism efficiency `a`. -/
  a : ℝ
  /-- The handling time `h`. -/
  h : ℝ
  /-- The conversion efficiency `e`. -/
  e : ℝ
  /-- The parasite death rate `d`. -/
  d : ℝ

namespace Params

/-- `r₁, K₁, K₂, a, h, e > 0`, `r₂ ≥ 0` and `d ≥ 0`.

Source: Kang and Fewell (2015), the model of Section 2, <https://doi.org/10.48550/arXiv.1505.04348>.
-/
structure Admissible (P : Params) : Prop where
  r₁_pos : 0 < P.r₁
  K₁_pos : 0 < P.K₁
  K₂_pos : 0 < P.K₂
  a_pos : 0 < P.a
  h_pos : 0 < P.h
  e_pos : 0 < P.e
  r₂_nonneg : 0 ≤ P.r₂
  d_nonneg : 0 ≤ P.d

/-- The vector field on the state `(x₁, x₂)` (host, parasite):
`x₁' = x₁ [r₁ (1 - x₁ / K₁) - a x₂ / (1 + h a x₁)]`,
`x₂' = x₂ [e a x₁ / (1 + h a x₁) - d + r₂ (1 - x₂ / K₂)]`.

Source: Kang and Fewell (2015), the model of Section 2, <https://doi.org/10.48550/arXiv.1505.04348>.
-/
noncomputable def field (P : Params) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * (P.r₁ * (1 - x.1 / P.K₁) - P.a * x.2 / (1 + P.h * P.a * x.1)),
    x.2 * (P.e * P.a * x.1 / (1 + P.h * P.a * x.1) - P.d + P.r₂ * (1 - x.2 / P.K₂)))

/-- The closed quadrant `{x₁, x₂ ≥ 0}`.

Source: Kang and Fewell (2015), Section 3, <https://doi.org/10.48550/arXiv.1505.04348>. -/
def Quadrant : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2}

/-- The open quadrant `{x₁, x₂ > 0}`.

Source: Kang and Fewell (2015), Theorems 3.1–3.3, <https://doi.org/10.48550/arXiv.1505.04348>. -/
def OpenQuadrant : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 0 < x.2}

/-- The trivial equilibrium `E₀₀ = (0, 0)`.

Source: Kang and Fewell (2015), Section 3, <https://doi.org/10.48550/arXiv.1505.04348>. -/
def E00 : ℝ × ℝ := (0, 0)

/-- The host-only equilibrium `E₁₀ = (K₁, 0)`.

Source: Kang and Fewell (2015), Section 3, <https://doi.org/10.48550/arXiv.1505.04348>. -/
def E10 (P : Params) : ℝ × ℝ := (P.K₁, 0)

/-- The parasite-only equilibrium `E₀₁ = (0, K₂ (1 - d / r₂))` (a positive point when `r₂ > d`).

Source: Kang and Fewell (2015), Section 3, <https://doi.org/10.48550/arXiv.1505.04348>. -/
noncomputable def E01 (P : Params) : ℝ × ℝ := (0, P.K₂ * (1 - P.d / P.r₂))

/-- The parasite's invasion growth rate `e a K₁ / (1 + h a K₁) - d + r₂` at the host-only
equilibrium.

Source: Kang and Fewell (2015), Proposition 3.1, <https://doi.org/10.48550/arXiv.1505.04348>. -/
noncomputable def invasionRate (P : Params) : ℝ :=
  P.e * P.a * P.K₁ / (1 + P.h * P.a * P.K₁) - P.d + P.r₂

/-- The Jacobian matrix of the field at `x`.

Source: derived here from the model of Kang and Fewell (2015),
<https://doi.org/10.48550/arXiv.1505.04348>; not a statement of the source. -/
noncomputable def jacobian (P : Params) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(fderiv ℝ P.field x (1, 0)).1, (fderiv ℝ P.field x (0, 1)).1;
    (fderiv ℝ P.field x (1, 0)).2, (fderiv ℝ P.field x (0, 1)).2]

/-- A **source**: the Jacobian has positive trace and positive determinant.

Source: derived here from the model of Kang and Fewell (2015),
<https://doi.org/10.48550/arXiv.1505.04348>; not a statement of the source. -/
noncomputable def IsSource (P : Params) (x : ℝ × ℝ) : Prop :=
  0 < (P.jacobian x).trace ∧ 0 < (P.jacobian x).det

/-- An equilibrium `x` is **locally asymptotically stable** relative to the closed quadrant:
forward integral curves starting in the quadrant close enough to `x` stay arbitrarily close to it
and converge to it.

Source: derived here from the model of Kang and Fewell (2015),
<https://doi.org/10.48550/arXiv.1505.04348>; not a statement of the source. -/
def IsLocallyAsymptoticallyStable (P : Params) (x : ℝ × ℝ) : Prop :=
  (∀ ρ > 0, ∃ s > 0, ∀ y : ℝ → ℝ × ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Quadrant → dist (y 0) x < s →
      ∀ t, 0 ≤ t → dist (y t) x < ρ) ∧
  ∃ s > 0, ∀ y : ℝ → ℝ × ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Quadrant → dist (y 0) x < s →
      Tendsto y atTop (𝓝 x)

/-- The **host is uniformly persistent**: there is `δ > 0` such that along every solution
starting in the open quadrant the host density is eventually at least `δ`.

Source: introduced here; Theorem 3.1 of Kang and Fewell (2015),
<https://doi.org/10.48550/arXiv.1505.04348>, does not define persistence (uniform persistence in
the sense of V. Hutson, "A theorem on average Liapunov functions", Monatsh. Math. 98 (1984),
267–275, whose Theorem 2.5 the source cites, is used; that theorem is not stated or proved here). -/
def HostPersistent (P : Params) : Prop :=
  ∃ δ > 0, ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) →
    y 0 ∈ OpenQuadrant → ∀ᶠ t in atTop, δ ≤ (y t).1

/-- The **parasite is uniformly persistent**: there is `δ > 0` such that along every solution
starting in the open quadrant the parasite density is eventually at least `δ`.

Source: introduced here; Theorem 3.1 of Kang and Fewell (2015),
<https://doi.org/10.48550/arXiv.1505.04348>, does not define persistence (uniform persistence in
the sense of V. Hutson, "A theorem on average Liapunov functions", Monatsh. Math. 98 (1984),
267–275, whose Theorem 2.5 the source cites, is used; that theorem is not stated or proved here). -/
def ParasitePersistent (P : Params) : Prop :=
  ∃ δ > 0, ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) →
    y 0 ∈ OpenQuadrant → ∀ᶠ t in atTop, δ ≤ (y t).2

/-- The system is **permanent**: there are `0 < δ ≤ M` such that every solution starting in the
open quadrant is eventually in `[δ, M]²`.

Source: introduced here; Theorem 3.1 of Kang and Fewell (2015),
<https://doi.org/10.48550/arXiv.1505.04348>, does not define permanence. -/
def Permanent (P : Params) : Prop :=
  ∃ δ > 0, ∃ M : ℝ, ∀ y : ℝ → ℝ × ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ OpenQuadrant →
      ∀ᶠ t in atTop, δ ≤ (y t).1 ∧ (y t).1 ≤ M ∧ δ ≤ (y t).2 ∧ (y t).2 ≤ M

end Params

open Params

/-- **Persistence and one-species extinction in the obligate–facultative social parasite model**
(Kang and Fewell). For admissible parameters:

0. The trivial equilibrium is a saddle if `r₂ < d` and a source if `r₂ > d`. The host-only
   equilibrium is locally asymptotically stable if the invasion rate
   `e a K₁ / (1 + h a K₁) - d + r₂` is negative and a saddle if it is positive. If `r₂ > d`, the
   parasite-only equilibrium is locally asymptotically stable if `r₁ / a < K₂ (1 - d / r₂)` and a
   saddle if the inequality is reversed.
1. (Persistence, in the uniform sense defined here) The host is persistent if `d > r₂` or
   `d < r₂` and `r₁ / a > K₂ (1 - d / r₂)`; the parasite is persistent if the invasion rate is
   positive; the system is permanent if the invasion rate is positive and `d > r₂`, or `d < r₂` and
   `r₁ / a > K₂ (1 - d / r₂)`.
2. (Global extinction of one species) If the invasion rate is negative, the host-only equilibrium
   attracts every solution with positive host density. If `d < r₂`, `r₁ / a < K₂ (1 - d / r₂)`
   and one of the three conditions below holds, the parasite-only equilibrium attracts every
   solution with positive parasite density: `a² K₁ K₂ (h (r₂ - d) + e) > r₁ r₂ (1 + a h K₁)² / 3`;
   `K₁ < 1 / (a h)`; `K₁ > 1 / (a h)` and `r₁ (1 + a h K₁)² / (4 a² h K₁ K₂) < 1 - d / r₂`.
   The first condition is the criterion `c₁ > c₂² / (3 c₃)` that the source proves in Theorem 3.2,
   case 3(b); only its expansion in terms of the parameters in Theorem 3.3 and Table 2 is wrong.
   The source prints `a² r₂ K₁ K₂ (h + d / r₂ - e / r₂) > r₁ r₂ (1 + a h K₁)² / 3`, and Theorem 3.3
   is false under that printed condition: for `(r₁, K₁, r₂, K₂, a, h, e, d) =
   (1, 10, 1, 36/11, 1, 1, 1/10, 1/2)` one has `d < r₂`, `r₁ / a < K₂ (1 - d / r₂)` and the
   printed condition, the other two conditions fail, and the field vanishes at the interior point
   `(1, 9/5)`, so the parasite-only equilibrium does not attract every solution.
3. There are at most three interior equilibria.

The source supports the page's remark that bistability is possible only through numerical
simulations (the parasite-only equilibrium against an interior attractor); it is not stated. The
conditions `r₁ / a > K₂ (1 - d / r₂) > 0` of the source are written with `d < r₂` so that the
quotient is meaningful.

Source: Kang and Fewell (2015), Proposition 3.1 and Theorems 3.1–3.3,
<https://doi.org/10.48550/arXiv.1505.04348>. -/
theorem_wanted social_parasite_persistence_and_extinction (P : Params) (hP : P.Admissible) :
    (P.r₂ < P.d → MathlibExt.Analysis.ODE.PlanarFlowStability.IsSaddle P.field E00) ∧
    (P.d < P.r₂ → P.IsSource E00) ∧
    (P.invasionRate < 0 → P.IsLocallyAsymptoticallyStable P.E10) ∧
    (0 < P.invasionRate → MathlibExt.Analysis.ODE.PlanarFlowStability.IsSaddle P.field P.E10) ∧
    (P.d < P.r₂ → P.r₁ / P.a < P.K₂ * (1 - P.d / P.r₂) →
      P.IsLocallyAsymptoticallyStable P.E01) ∧
    (P.d < P.r₂ → P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a →
      MathlibExt.Analysis.ODE.PlanarFlowStability.IsSaddle P.field P.E01) ∧
    ((P.r₂ < P.d ∨ P.d < P.r₂ ∧ P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a) → P.HostPersistent) ∧
    (0 < P.invasionRate → P.ParasitePersistent) ∧
    ((0 < P.invasionRate ∧ P.r₂ < P.d ∨
        P.d < P.r₂ ∧ P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a) → P.Permanent) ∧
    (P.invasionRate < 0 → ∀ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → 0 < (y 0).1 → 0 ≤ (y 0).2 →
        Tendsto y atTop (𝓝 P.E10)) ∧
    (P.d < P.r₂ → P.r₁ / P.a < P.K₂ * (1 - P.d / P.r₂) →
      (P.a ^ 2 * P.K₁ * P.K₂ * (P.h * (P.r₂ - P.d) + P.e) >
          P.r₁ * P.r₂ * (1 + P.h * P.a * P.K₁) ^ 2 / 3 ∨
        P.K₁ < 1 / (P.a * P.h) ∨
        (1 / (P.a * P.h) < P.K₁ ∧
          P.r₁ * (1 + P.h * P.a * P.K₁) ^ 2 / (4 * P.a ^ 2 * P.h * P.K₁ * P.K₂) <
            1 - P.d / P.r₂)) →
      ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) →
        0 ≤ (y 0).1 → 0 < (y 0).2 → Tendsto y atTop (𝓝 P.E01)) ∧
    ({x | x ∈ OpenQuadrant ∧ P.field x = 0}.Finite ∧
      {x | x ∈ OpenQuadrant ∧ P.field x = 0}.ncard ≤ 3)

end WantedExt.Biology.SocialParasiteHostPersistenceWanted
