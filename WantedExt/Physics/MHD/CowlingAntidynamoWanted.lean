/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Cowling's antidynamo theorem -/

open Filter Topology Asymptotics MeasureTheory

namespace WantedExt.Physics.MHD

open WantedExt.Physics.AstrophysicalFluids

@[expose] public section

/-- Rotation of `ℝ³` by angle `α` about the `z`-axis:
`(x, y, z) ↦ (x cos α - y sin α, x sin α + y cos α, z)`. -/
noncomputable def mhdRotZ (α : ℝ) (x : fluidE3) : fluidE3 :=
  WithLp.toLp 2 ![x 0 * Real.cos α - x 1 * Real.sin α, x 0 * Real.sin α + x 1 * Real.cos α, x 2]

/-- A vector field `F` on `ℝ³` is axisymmetric about the `z`-axis: `F (R_α x) = R_α (F x)` for
every rotation `R_α = mhdRotZ α` and every `x`. -/
def mhdAxisymmetric (F : fluidE3 → fluidE3) : Prop :=
  ∀ (α : ℝ) (x : fluidE3), F (mhdRotZ α x) = mhdRotZ α (F x)

end

/-- **Cowling's antidynamo theorem.** Let `V ⊂ ℝ³` be a bounded open region, invariant under
rotations about the `z`-axis, filled with a conductor of magnetic diffusivity `η > 0` and
surrounded by an insulator. Let `u` be a smooth, bounded, axisymmetric velocity field vanishing
outside `V` (in particular `u · n = 0` on `∂V`), and let `B` be continuous on `ℝ³` for `t ≥ 0`,
`C²` in `V` and outside `closure V`, axisymmetric at all times, with

* `∂ₜB = ∇ × (u × B) + η∇²B`, `∇ · B = 0` in `V` (`mhdInductionOn`);
* `∇ × B = 0`, `∇ · B = 0` outside `closure V` (potential field in the insulator);
* `|B(t, x)| = O(|x|⁻³)` as `|x| → ∞`, for each `t`.

Then the magnetic energy `∫ |B(t, ·)|²` tends to `0` as `t → ∞`; in particular a nonzero
axisymmetric field can be neither steady nor growing. (The proof writes `B = ∇ × (Aφ̂) + B_φφ̂`;
`χ = sA` obeys the source-free equation `∂ₜχ + u_p · ∇χ = η(∇²χ - (2/s)∂_sχ)`.)

Sources: T. G. Cowling, "The magnetic field of sunspots", Monthly Notices of the Royal
Astronomical Society 94 (1933), 39–48, doi:10.1093/mnras/94.1.39; G. Backus, "The axisymmetric
self-excited fluid dynamo", The Astrophysical Journal 125 (1957), 500–524; H. K. Moffatt,
*Magnetic Field Generation in Electrically Conducting Fluids*, Cambridge University Press
(1978), ISBN 0-521-21640-0. -/
public theorem_wanted cowling_antidynamo (η : ℝ) (hη : 0 < η) (V : Set fluidE3)
    (hVo : IsOpen V) (hVb : Bornology.IsBounded V) (hVsym : ∀ α : ℝ, ∀ x ∈ V, mhdRotZ α x ∈ V)
    (u B : ℝ → fluidE3 → fluidE3)
    (hu : ContDiff ℝ 2 (fun z : ℝ × fluidE3 => u z.1 z.2))
    (hub : ∃ C : ℝ, ∀ t x, ‖u t x‖ ≤ C) (hu0 : ∀ t, ∀ x ∉ V, u t x = 0)
    (hdiv : ∀ t x, fluidDiv (u t) x = 0)
    (husym : ∀ t, mhdAxisymmetric (u t))
    (hBc : ContinuousOn (fun z : ℝ × fluidE3 => B z.1 z.2) (Set.Ici 0 ×ˢ Set.univ))
    (hBin : ContDiffOn ℝ 2 (fun z : ℝ × fluidE3 => B z.1 z.2) (Set.Ioi 0 ×ˢ V))
    (hBout : ContDiffOn ℝ 2 (fun z : ℝ × fluidE3 => B z.1 z.2) (Set.Ioi 0 ×ˢ (closure V)ᶜ))
    (hBsym : ∀ t, mhdAxisymmetric (B t))
    (hind : mhdInductionOn η u B V (Set.Ioi 0))
    (hpot : ∀ t, 0 < t → ∀ x ∉ closure V, fluidCurl (B t) x = 0 ∧ fluidDiv (B t) x = 0)
    (hdecay : ∀ t, 0 ≤ t → (B t) =O[Bornology.cobounded fluidE3] (fun x => ‖x‖ ^ (-3 : ℤ))) :
    Tendsto (fun t => ∫ x, ‖B t x‖ ^ 2) atTop (𝓝 0) ∧
    ((∀ t, 0 ≤ t → B t = B 0) → B 0 = 0)

end WantedExt.Physics.MHD
