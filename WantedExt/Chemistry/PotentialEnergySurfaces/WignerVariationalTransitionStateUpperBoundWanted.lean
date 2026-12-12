/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Wigner's variational transition-state theory upper bound -/

@[expose] public section

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology MeasureTheory
open scoped ENNReal

/-- Classical phase space `Γ = ℝ^f × ℝ^f` with coordinates `(q, p)`. -/
abbrev PhaseSpace (f : ℕ) := (Fin f → ℝ) × (Fin f → ℝ)

/-- The Hamiltonian vector field `(∂H/∂p, -∂H/∂q)` of `H` at `z = (q, p)`, with partial
derivatives taken as Fréchet derivatives of `H` along the coordinate directions. -/
noncomputable def hamiltonVectorField {f : ℕ} (H : PhaseSpace f → ℝ) (z : PhaseSpace f) :
    PhaseSpace f :=
  (fun i => fderiv ℝ H z (0, Pi.single i 1), fun i => -fderiv ℝ H z (Pi.single i 1, 0))

/-- The rate of change `ṡ = ∇s(q) · ∂H/∂p(q, p)` of the reaction coordinate `s` along the
Hamiltonian flow at `z = (q, p)`. -/
noncomputable def reactionCoordinateRate {f : ℕ} (H : PhaseSpace f → ℝ)
    (s : (Fin f → ℝ) → ℝ) (z : PhaseSpace f) : ℝ :=
  ∑ i, fderiv ℝ s z.1 (Pi.single i 1) * fderiv ℝ H z (0, Pi.single i 1)

/-- The smeared one-way flux through `S = {q ∈ Ω | s q = 0}` with a nonnegative weight `Ψ`:
`(2ε)⁻¹ ∫⁻_{q ∈ Ω, |s(q)| < ε} Ψ(z) (ṡ)₊ e^{-βH(z)} dq dp`, a lower Lebesgue integral in `[0, ∞]`,
so a divergent flux is `∞` rather than a junk value. As `ε → 0⁺` it converges, by the coarea
formula, to `∫⁻ δ(s(q)) Ψ (ṡ)₊ e^{-βH} dq dp`, where `δ(s(q)) dq` is the measure `|∇s|⁻¹ dσ` on
`S`. -/
noncomputable def smearedOneWayFlux {f : ℕ} (Ω : Set (Fin f → ℝ)) (H : PhaseSpace f → ℝ)
    (s : (Fin f → ℝ) → ℝ) (β : ℝ) (Ψ : PhaseSpace f → ℝ≥0∞) (ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * ε)⁻¹ * ∫⁻ z in {z : PhaseSpace f | z.1 ∈ Ω ∧ |s z.1| < ε},
    Ψ z * ENNReal.ofReal (max (reactionCoordinateRate H s z) 0 * Real.exp (-β * H z))

/-- The starting times of reactive segments along the trajectory `t ↦ φ t z`: times `a` such
that `q(φ_a z) ∈ R`, and for some `b > a`, `q(φ_b z) ∈ P` while `q(φ_t z) ∉ R ∪ P` for
`a < t < b` (the trajectory leaves `R` at `a` and next enters `P` without returning to `R`). -/
def reactiveSegmentStarts {f : ℕ} (φ : ℝ → PhaseSpace f → PhaseSpace f)
    (R P : Set (Fin f → ℝ)) (z : PhaseSpace f) : Set ℝ :=
  {a | (φ a z).1 ∈ R ∧ ∃ b, a < b ∧ (φ b z).1 ∈ P ∧
    ∀ t ∈ Set.Ioo a b, (φ t z).1 ∉ R ∧ (φ t z).1 ∉ P}

/-- The exact reactive flux times `Q_R`: the expected number of reactive segments starting in a
unit time window,
`∫_{Ω × ℝ^f} #{a ∈ [0, 1) : a starts a reactive segment of t ↦ φ_t z} e^{-βH(z)} dz`.
By invariance of `e^{-βH} dq dp` under the flow this is the number of reactive segments per
unit time in the stationary measure; it does not depend on the dividing surface. -/
noncomputable def reactiveFlux {f : ℕ} (H : PhaseSpace f → ℝ)
    (φ : ℝ → PhaseSpace f → PhaseSpace f) (Ω R P : Set (Fin f → ℝ)) (β : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ω ×ˢ (Set.univ : Set (Fin f → ℝ)),
    ((reactiveSegmentStarts φ R P z ∩ Set.Ico 0 1).encard : ℝ≥0∞) *
    ENNReal.ofReal (Real.exp (-β * H z))

/-- The trajectory through `z` crosses `S = {s = 0}` exactly once within its reactive segment
through time `0`: there are times `a < 0 < b` with `q(φ_a z) ∈ R`, `q(φ_b z) ∈ P`,
`q(φ_t z) ∉ R ∪ P` for `a < t < b`, and a single time `t₀ ∈ (a, b)` at which `s(q(φ_t z)) = 0`.
The condition is local to that segment, so later reactive segments of the same trajectory (for
example on a periodic orbit) are allowed; for points near `S` the time-`0` segment is the one
whose crossing is being counted, and the condition is unchanged along that segment. -/
def CrossesOnceFromReactantToProduct {f : ℕ} (φ : ℝ → PhaseSpace f → PhaseSpace f)
    (R P : Set (Fin f → ℝ)) (s : (Fin f → ℝ) → ℝ) (z : PhaseSpace f) : Prop :=
  ∃ a b t₀ : ℝ, a < 0 ∧ 0 < b ∧ a < t₀ ∧ t₀ < b ∧ (φ a z).1 ∈ R ∧ (φ b z).1 ∈ P ∧
    (∀ t ∈ Set.Ioo a b, (φ t z).1 ∉ R ∧ (φ t z).1 ∉ P) ∧
    ∀ t ∈ Set.Ioo a b, s (φ t z).1 = 0 ↔ t = t₀

open Classical in
/-- Wigner's variational upper bound. Let `Ω ⊆ ℝ^f` be open, `H` of class `C²` on the phase space
`Ω × ℝ^f` with complete Hamiltonian flow `φ` (`d/dt φ_t z = X_H(φ_t z)`, staying in `Ω × ℝ^f`),
`R, P ⊆ Ω` disjoint closed reactant and product regions, `β > 0`, and
`Q_R = ∫_{R × ℝ^f} e^{-βH} ∈ (0, ∞)`. Let `S = {s = 0}` be a dividing surface: `s` of class `C¹`
on `Ω`, `s < 0` on `R`, `s > 0` on `P`, `∇s ≠ 0` on `S`. Let
`k_TST(S) = Q_R⁻¹ ∫⁻ δ(s(q)) (ṡ)₊ e^{-βH} dq dp ∈ [0, ∞]`, the canonical one-way flux through `S`
(the limit of the smeared flux, possibly `∞`), and `k_exact = Q_R⁻¹ × (reactive flux) ∈ [0, ∞]`.
Then `k_exact ≤ k_TST(S)`; since `S` is arbitrary, `k_exact ≤ inf_S k_TST(S)`. When both are
finite, equality holds iff there is no recrossing: the phase points whose trajectory does not
cross `S` exactly once within its reactive segment from `R` to `P` carry zero one-way flux.

Sources: E. Wigner, *Calculation of the Rate of Elementary Association Reactions*, The Journal
of Chemical Physics 5 (1937) 720–725, <https://doi.org/10.1063/1.1750107>; James C. Keck,
*Variational Theory of Reaction Rates*, Advances in Chemical Physics (1967) 85–121,
<https://doi.org/10.1002/9780470140154.ch5>. -/
public theorem_wanted wigner_tst_upper_bound {f : ℕ} (Ω : Set (Fin f → ℝ)) (hΩ : IsOpen Ω)
    (H : PhaseSpace f → ℝ) (hH : ContDiffOn ℝ 2 H (Ω ×ˢ Set.univ))
    (φ : ℝ → PhaseSpace f → PhaseSpace f)
    (hflow : ∀ z ∈ Ω ×ˢ (Set.univ : Set (Fin f → ℝ)), φ 0 z = z ∧ ∀ t : ℝ,
      φ t z ∈ Ω ×ˢ (Set.univ : Set (Fin f → ℝ)) ∧
        HasDerivAt (fun τ => φ τ z) (hamiltonVectorField H (φ t z)) t)
    (R P : Set (Fin f → ℝ)) (hR : IsClosed R) (hP : IsClosed P) (hRΩ : R ⊆ Ω) (hPΩ : P ⊆ Ω)
    (hRP : Disjoint R P) (β : ℝ) (hβ : 0 < β)
    (hint : IntegrableOn (fun z => Real.exp (-β * H z)) (R ×ˢ Set.univ))
    (hQR : 0 < ∫ z in R ×ˢ (Set.univ : Set (Fin f → ℝ)), Real.exp (-β * H z))
    (s : (Fin f → ℝ) → ℝ) (hs : ContDiffOn ℝ 1 s Ω) (hsR : ∀ q ∈ R, s q < 0)
    (hsP : ∀ q ∈ P, 0 < s q) (hsS : ∀ q ∈ Ω, s q = 0 → fderiv ℝ s q ≠ 0)
    (kTST : ℝ≥0∞)
    (hTST : Tendsto (smearedOneWayFlux Ω H s β (fun _ => 1)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (∫ z in R ×ˢ (Set.univ : Set (Fin f → ℝ)),
        Real.exp (-β * H z)) * kTST))) :
    reactiveFlux H φ Ω R P β /
        ENNReal.ofReal (∫ z in R ×ˢ (Set.univ : Set (Fin f → ℝ)), Real.exp (-β * H z)) ≤
      kTST ∧
    (reactiveFlux H φ Ω R P β ≠ ⊤ → kTST ≠ ⊤ →
      (reactiveFlux H φ Ω R P β /
          ENNReal.ofReal (∫ z in R ×ˢ (Set.univ : Set (Fin f → ℝ)), Real.exp (-β * H z)) =
        kTST ↔
        Tendsto (smearedOneWayFlux Ω H s β (fun z =>
            if CrossesOnceFromReactantToProduct φ R P s z then 0 else 1)) (𝓝[>] 0) (𝓝 0)))

end WantedExt.Chemistry.PotentialEnergySurfaces
