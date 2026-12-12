/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace WantedExt.Physics

open scoped BigOperators

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => ℝ × Space

/-- Material derivative `∂ₜf + v·∇ₓf` of a specific scalar quantity `f` in the
barycentric frame with velocity `v`: the time derivative at fixed position plus the
convective term, the inner product of `v` with the spatial gradient `∇ₓf`. -/
public noncomputable def entropyMaterialDeriv (velocity : Event → Space) (f : Event → ℝ)
    (z : Event) : ℝ :=
  deriv (fun t => f (t, z.2)) z.1 +
    inner ℝ (velocity z) (gradient (fun x => f (z.1, x)) z.2)

/-- Spatial divergence `Σᵢ ∂ᵢFᵢ` of a vector field `F` in an orthonormal Cartesian
frame, at fixed time: the sum over `i : Fin 3` of the `i`-th component of the Fréchet
derivative in the `i`-th basis direction. -/
public noncomputable def entropyDivergence (F : Event → Space) (z : Event) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ (fun x => F (z.1, x)) z.2 (EuclideanSpace.single i 1)) i

/-- Viscous power per unit volume `Σᵢⱼ Πᵢⱼ ∂ⱼvᵢ` at fixed time: the contraction of
the viscous stress tensor `Π` with the velocity gradient, summing `stress i j` times
the velocity-gradient entry `∂ⱼ velocityᵢ` over `i j : Fin 3`. -/
public noncomputable def entropyViscousPower (velocity : Event → Space)
    (stress : Event → Fin 3 → Fin 3 → ℝ) (z : Event) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    stress z i j * (fderiv ℝ (fun x => velocity (z.1, x)) z.2 (EuclideanSpace.single j 1)) i

/-- Local entropy balance and bilinear entropy production for a nonreacting finite-component
fluid in three-dimensional Euclidean space, from continuity, the species and internal-energy
balances, and the Gibbs relation along trajectories at the event. `velocity` is barycentric
velocity; `e`, `s`, `1 / ρ`, and `μ α` are specific internal energy, entropy, volume, and
chemical potentials. The species and internal-energy balances have no reaction or external
source terms. The specific Gibbs relation is assumed along fluid trajectories.

The conclusion gives the volume identity implied by mass conservation, the conservative entropy
balance with diffusive entropy flux `Js`, and production `σs` as heat and diffusion flux-force
products plus the viscous stress contraction. In this decomposition, the heat and diffusion
forces are `Xq` and `Xdiff`; this defines the forces used here but does not establish their
status in the literature.
All derivatives are spatial at fixed time except the time derivative in the material derivative
and in the conservative balances. Differentiability at the arbitrary event `z` is sufficient;
a smooth fluid satisfies these local hypotheses. `K > 0` makes the component family nonempty.
No momentum equation, no constitutive flux law (no Fick law), and no nonnegativity of entropy
production are asserted; Fick's laws are related reading, not hypotheses.

Sources: S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962;
Dover, 1984), Chapter III, Sections 2–3, Eqs. (15)–(23); I. Prigogine, *Introduction to
Thermodynamics of Irreversible Processes*, 3rd ed. (Interscience, 1967), Chapter III;
H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed.
(Wiley, 1985), Chapter 14. -/
public theorem_wanted local_entropy_balance
    (K : ℕ) (hK : 0 < K) (z : Event)
    (ρ e s T P : Event → ℝ) (velocity : Event → Space)
    (c μ : Fin K → Event → ℝ) (J : Fin K → Event → Space) (Jq : Event → Space)
    (stress : Event → Fin 3 → Fin 3 → ℝ)
    (hρ : 0 < ρ z) (hT : 0 < T z)
    (hρ_diff : DifferentiableAt ℝ ρ z)
    (he_diff : DifferentiableAt ℝ e z)
    (hs_diff : DifferentiableAt ℝ s z)
    (hT_diff : DifferentiableAt ℝ T z)
    (hP_diff : DifferentiableAt ℝ P z)
    (hvelocity_diff : DifferentiableAt ℝ velocity z)
    (hc_diff : ∀ α, DifferentiableAt ℝ (c α) z)
    (hμ_diff : ∀ α, DifferentiableAt ℝ (μ α) z)
    (hJ_diff : ∀ α, DifferentiableAt ℝ (J α) z)
    (hJq_diff : DifferentiableAt ℝ Jq z)
    (hstress_diff : DifferentiableAt ℝ stress z)
    (hc_sum : ∑ α : Fin K, c α z = 1)
    (hJ_sum : ∑ α : Fin K, J α z = 0)
    (hmass : deriv (fun t => ρ (t, z.2)) z.1 +
      entropyDivergence (fun w => ρ w • velocity w) z = 0)
    (hspecies : ∀ α, ρ z * entropyMaterialDeriv velocity (c α) z =
      -entropyDivergence (J α) z)
    (henergy : ρ z * entropyMaterialDeriv velocity e z =
      -entropyDivergence Jq z - P z * entropyDivergence velocity z +
        entropyViscousPower velocity stress z)
    (hgibbs : T z * entropyMaterialDeriv velocity s z =
      entropyMaterialDeriv velocity e z +
        P z * entropyMaterialDeriv velocity (fun w => 1 / ρ w) z -
        ∑ α : Fin K, μ α z * entropyMaterialDeriv velocity (c α) z) :
    let v : Event → ℝ := fun w => 1 / ρ w
    let Js : Event → Space := fun w =>
      (1 / T w) • (Jq w - ∑ α : Fin K, μ α w • J α w)
    let Xq : Event → Space := fun w => gradient (fun x => 1 / T (w.1, x)) w.2
    let Xdiff : Fin K → Event → Space := fun α w =>
      -gradient (fun x => μ α (w.1, x) / T (w.1, x)) w.2
    let σs : Event → ℝ := fun w =>
      inner ℝ (Jq w) (gradient (fun x => 1 / T (w.1, x)) w.2) -
        (∑ α : Fin K,
          inner ℝ (J α w) (gradient (fun x => μ α (w.1, x) / T (w.1, x)) w.2)) +
        (1 / T w) * entropyViscousPower velocity stress w
    ρ z * entropyMaterialDeriv velocity v z = entropyDivergence velocity z ∧
    deriv (fun t => ρ (t, z.2) * s (t, z.2)) z.1 +
      entropyDivergence (fun w => (ρ w * s w) • velocity w + Js w) z = σs z ∧
    σs z = inner ℝ (Jq z) (Xq z) +
      (∑ α : Fin K, inner ℝ (J α z) (Xdiff α z)) +
      (1 / T z) * entropyViscousPower velocity stress z

end WantedExt.Physics
