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
forward integral curves; saddles are the points where the Jacobian has negative determinant.

Source: Y. Kang and J. H. Fewell, "Co-evolutionary dynamics of a host-parasite interaction model:
obligate versus facultative social parasitism", arXiv:1505.04348 (2015),
<https://doi.org/10.48550/arXiv.1505.04348>, Lemma 3.1, Proposition 3.1 and Theorems 3.1–3.3;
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

Source: Kang and Fewell (2015), Lemma 3.1, <https://doi.org/10.48550/arXiv.1505.04348>. -/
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

/-- The parasite's invasion growth rate `r₂ + e a K₁ / (1 + h a K₁)` of the host-only
equilibrium (to be compared with `d`).

Source: Kang and Fewell (2015), Proposition 3.1, <https://doi.org/10.48550/arXiv.1505.04348>. -/
noncomputable def invasion (P : Params) : ℝ := P.r₂ + P.e * P.a * P.K₁ / (1 + P.h * P.a * P.K₁)

/-- The Jacobian matrix of the field at `x`.

Source: derived here from the model of Kang and Fewell (2015),
<https://doi.org/10.48550/arXiv.1505.04348>; not a statement of the source. -/
noncomputable def jacobian (P : Params) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(fderiv ℝ P.field x (1, 0)).1, (fderiv ℝ P.field x (0, 1)).1;
    (fderiv ℝ P.field x (1, 0)).2, (fderiv ℝ P.field x (0, 1)).2]

/-- A **saddle**: the Jacobian has negative determinant.

Source: derived here from the model of Kang and Fewell (2015),
<https://doi.org/10.48550/arXiv.1505.04348>; not a statement of the source. -/
noncomputable def IsSaddle (P : Params) (x : ℝ × ℝ) : Prop := (P.jacobian x).det < 0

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

/-- The **host is persistent**: along every solution starting in the open quadrant the host
density is eventually bounded below by a positive constant.

Source: Kang and Fewell (2015), Theorem 3.1, <https://doi.org/10.48550/arXiv.1505.04348>. -/
def HostPersistent (P : Params) : Prop :=
  ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ OpenQuadrant →
    ∃ δ > 0, ∀ᶠ t in atTop, δ ≤ (y t).1

/-- The **parasite is persistent**: along every solution starting in the open quadrant the parasite
density is eventually bounded below by a positive constant.

Source: Kang and Fewell (2015), Theorem 3.1, <https://doi.org/10.48550/arXiv.1505.04348>. -/
def ParasitePersistent (P : Params) : Prop :=
  ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ OpenQuadrant →
    ∃ δ > 0, ∀ᶠ t in atTop, δ ≤ (y t).2

/-- The system is **permanent**: there are `0 < δ ≤ M` such that every solution starting in the
open quadrant is eventually in `[δ, M]²`.

Source: Kang and Fewell (2015), Theorem 3.1, <https://doi.org/10.48550/arXiv.1505.04348>. -/
def Permanent (P : Params) : Prop :=
  ∃ δ > 0, ∃ M : ℝ, ∀ y : ℝ → ℝ × ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ OpenQuadrant →
      ∀ᶠ t in atTop, δ ≤ (y t).1 ∧ (y t).1 ≤ M ∧ δ ≤ (y t).2 ∧ (y t).2 ≤ M

end Params

open Params

/-- **Persistence and one-species extinction in the obligate–facultative social parasite model**
(Kang and Fewell). For admissible parameters:

0. The trivial equilibrium is a saddle if `r₂ < d` and a source if `r₂ > d`. The host-only
   equilibrium is locally asymptotically stable if `r₂ + e a K₁ / (1 + h a K₁) < d` and a saddle
   if the inequality is reversed. If `r₂ > d`, the parasite-only equilibrium is locally
   asymptotically stable if `r₁ / a < K₂ (1 - d / r₂)` and a saddle if the inequality is reversed.
1. (Persistence) The host is persistent if `d > r₂` or `r₁ / a > K₂ (1 - d / r₂) > 0`; the
   parasite is persistent if `r₂ + e a K₁ / (1 + h a K₁) > d`; the system is permanent if
   `r₂ + e a K₁ / (1 + h a K₁) > d > r₂` or `r₁ / a > K₂ (1 - d / r₂) > 0`.
2. (Global extinction of one species) If `d > r₂ + e a K₁ / (1 + h a K₁)`, the host-only
   equilibrium attracts every solution with positive host density. If
   `r₁ / a < K₂ (1 - d / r₂)` and one of the three conditions of the source
   (`a² r₂ K₁ K₂ (h + d / r₂ - e / r₂) > r₁ r₂ (1 + a h K₁)² / 3`; `K₁ < 1 / (a h)`;
   `K₁ > 1 / (a h)` and `r₁ (1 + a h K₁)² / (4 a² h K₁ K₂) < 1 - d / r₂`) holds, the
   parasite-only equilibrium attracts every solution with positive parasite density.
3. There are at most three interior equilibria.

The conditions `r₁ / a > K₂ (1 - d / r₂) > 0` of the source are written as `d < r₂` (so that the
quotient `d / r₂` is meaningful and `1 - d / r₂ > 0`) together with the inequality.

The page's remarks that a very large search death rate eliminates the parasite, that a facultative
parasite with very small `d` can drive the host extinct and that bistability is possible are
consequences and are not stated separately.

Source: Kang and Fewell (2015), Lemma 3.1, Proposition 3.1 and Theorems 3.1–3.3,
<https://doi.org/10.48550/arXiv.1505.04348>. -/
theorem_wanted social_parasite_persistence_and_extinction (P : Params) (hP : P.Admissible) :
    (P.r₂ < P.d → P.IsSaddle E00) ∧ (P.d < P.r₂ → P.IsSource E00) ∧
    (P.invasion < P.d → P.IsLocallyAsymptoticallyStable P.E10) ∧
    (P.d < P.invasion → P.IsSaddle P.E10) ∧
    (P.d < P.r₂ → P.r₁ / P.a < P.K₂ * (1 - P.d / P.r₂) →
      P.IsLocallyAsymptoticallyStable P.E01) ∧
    (P.d < P.r₂ → P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a → P.IsSaddle P.E01) ∧
    ((P.r₂ < P.d ∨ P.d < P.r₂ ∧ P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a) →
      P.HostPersistent) ∧
    (P.d < P.invasion → P.ParasitePersistent) ∧
    ((P.d < P.invasion ∧ P.r₂ < P.d ∨
        P.d < P.r₂ ∧ P.K₂ * (1 - P.d / P.r₂) < P.r₁ / P.a) → P.Permanent) ∧
    (P.invasion < P.d → ∀ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → 0 < (y 0).1 → 0 ≤ (y 0).2 →
        Tendsto y atTop (𝓝 P.E10)) ∧
    (P.d < P.r₂ → P.r₁ / P.a < P.K₂ * (1 - P.d / P.r₂) →
      (P.a ^ 2 * P.r₂ * P.K₁ * P.K₂ * (P.h + P.d / P.r₂ - P.e / P.r₂) >
          P.r₁ * P.r₂ * (P.h * P.a * P.K₁ + 1) ^ 2 / 3 ∨
        P.K₁ < 1 / (P.a * P.h) ∨
        (1 / (P.a * P.h) < P.K₁ ∧
          P.r₁ * (1 + P.h * P.a * P.K₁) ^ 2 / (4 * P.a ^ 2 * P.h * P.K₁ * P.K₂) <
            1 - P.d / P.r₂)) →
      ∀ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) →
        0 ≤ (y 0).1 → 0 < (y 0).2 → Tendsto y atTop (𝓝 P.E01)) ∧
    ({x | x ∈ OpenQuadrant ∧ P.field x = 0}.Finite ∧
      {x | x ∈ OpenQuadrant ∧ P.field x = 0}.ncard ≤ 3)

end WantedExt.Biology.SocialParasiteHostPersistenceWanted
