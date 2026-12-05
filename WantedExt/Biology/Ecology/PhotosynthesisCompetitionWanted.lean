/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Competition model of anoxygenic and oxygenic photosynthesis

Five-variable model of competition between anoxygenic photosynthetic bacteria (`x₁`) and
cyanobacteria (`x₂`) for phosphate (`y₂`), coupled to the supply of a reductant (`y₁`)
and to dioxygen (`z`). With rate constants scaled to one wherever that is possible
without loss of generality, the dynamics (Olejarz et al. 2021, Eq. (1)) are
`ẋ₁ = x₁ y₁ y₂ - x₁ + u₁`, `ẋ₂ = c x₂ y₂ - x₂ + u₂`,
`ẏ₁ = f₁ - y₁ - x₁ y₁ y₂ - y₁ z`, `ẏ₂ = f₂ - y₂ - x₁ y₁ y₂ - x₂ y₂` and
`ż = a x₂ y₂ - b z - y₁ z`, with positive parameters `c` (reproduction rate of
cyanobacteria), `f₁` and `f₂` (influxes of reductant and phosphate), `a` (biogenic
production of oxygen) and `b` (geochemical consumption of oxygen), and small migration
rates `u₁, u₂ ≥ 0` from refugia, taken to be negligible in the stability analysis.
Anoxygenic bacteria need both the reductant and phosphate to reproduce; cyanobacteria
need only phosphate, and produce oxygen, which oxidizes the reductant.

Recorded here: the parameter and state spaces and the vector field of Eq. (1). The
analysis of the change of stability of its fixed points is left to follow-up pages.

Sources: J. Olejarz, Y. Iwasa, A. H. Knoll, M. A. Nowak, "The Great Oxygenation Event as
a consequence of ecological dynamics modulated by planetary change", Nature Communications
12 (2021) 3985, Eq. (1), doi:10.1038/s41467-021-23286-7 (PMC8238953).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Biology.Ecology.PhotosynthesisCompetitionWanted

/-- **Parameters of the photosynthesis competition model.** Positive parameters `c`, `f₁`,
`f₂`, `a` and `b`, and migration rates `u₁, u₂ ≥ 0` from refugia. -/
structure Params where
  /-- Reproduction rate of cyanobacteria. -/
  c : ℝ
  /-- Influx of reductant. -/
  f₁ : ℝ
  /-- Influx of phosphate. -/
  f₂ : ℝ
  /-- Biogenic production of oxygen. -/
  a : ℝ
  /-- Geochemical consumption of oxygen. -/
  b : ℝ
  /-- Migration rate of anoxygenic bacteria from refugia. -/
  u₁ : ℝ
  /-- Migration rate of cyanobacteria from refugia. -/
  u₂ : ℝ
  /-- The reproduction rate of cyanobacteria is positive. -/
  c_pos : 0 < c
  /-- The influx of reductant is positive. -/
  f₁_pos : 0 < f₁
  /-- The influx of phosphate is positive. -/
  f₂_pos : 0 < f₂
  /-- The biogenic production of oxygen is positive. -/
  a_pos : 0 < a
  /-- The geochemical consumption of oxygen is positive. -/
  b_pos : 0 < b
  /-- The migration rate of anoxygenic bacteria is nonnegative. -/
  u₁_nonneg : 0 ≤ u₁
  /-- The migration rate of cyanobacteria is nonnegative. -/
  u₂_nonneg : 0 ≤ u₂

/-- **State of the photosynthesis competition model.** Abundances `x₁` (anoxygenic
photosynthetic bacteria) and `x₂` (cyanobacteria), concentrations `y₁` (reductant) and
`y₂` (phosphate), and concentration `z` (dioxygen). -/
structure State where
  /-- Abundance of anoxygenic photosynthetic bacteria. -/
  x₁ : ℝ
  /-- Abundance of cyanobacteria. -/
  x₂ : ℝ
  /-- Concentration of reductant. -/
  y₁ : ℝ
  /-- Concentration of phosphate. -/
  y₂ : ℝ
  /-- Concentration of dioxygen. -/
  z : ℝ

/-- **Nonnegative states.** All abundances and concentrations are nonnegative. -/
def IsNonneg (s : State) : Prop :=
  0 ≤ s.x₁ ∧ 0 ≤ s.x₂ ∧ 0 ≤ s.y₁ ∧ 0 ≤ s.y₂ ∧ 0 ≤ s.z

/-- **Competition model of anoxygenic and oxygenic photosynthesis.** The vector field of
Olejarz et al. (2021), Eq. (1): at state `(x₁, x₂, y₁, y₂, z)` with parameters `p`, the
rates of change are `x₁ y₁ y₂ - x₁ + u₁`, `c x₂ y₂ - x₂ + u₂`,
`f₁ - y₁ - x₁ y₁ y₂ - y₁ z`, `f₂ - y₂ - x₁ y₁ y₂ - x₂ y₂` and
`a x₂ y₂ - b z - y₁ z`. The stability analysis takes migration to be negligible
(`u₁ = u₂ = 0`).

Source: J. Olejarz, Y. Iwasa, A. H. Knoll, M. A. Nowak, "The Great Oxygenation Event as
a consequence of ecological dynamics modulated by planetary change", Nature Communications
12 (2021) 3985, Eq. (1), doi:10.1038/s41467-021-23286-7 (PMC8238953). -/
public def_wanted photosynthesisField (p : Params) :
    { F : State → State // ∀ s : State, F s =
      ⟨s.x₁ * s.y₁ * s.y₂ - s.x₁ + p.u₁,
        p.c * s.x₂ * s.y₂ - s.x₂ + p.u₂,
        p.f₁ - s.y₁ - s.x₁ * s.y₁ * s.y₂ - s.y₁ * s.z,
        p.f₂ - s.y₂ - s.x₁ * s.y₁ * s.y₂ - s.x₂ * s.y₂,
        p.a * s.x₂ * s.y₂ - p.b * s.z - s.y₁ * s.z⟩ }

end WantedExt.Biology.Ecology.PhotosynthesisCompetitionWanted
