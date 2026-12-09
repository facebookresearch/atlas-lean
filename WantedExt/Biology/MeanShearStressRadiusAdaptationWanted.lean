/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section

namespace WantedExt.Biology.MeanShearStressRadiusAdaptationWanted

/-- **Mean-shear-stress adaptation model for two parallel vessels.** For real parameters
$r_{\min}$, $Q$, $C$, $\bar\tau$ and a conductance–radius function $\kappa$, a model of two
unit-length vessels $i = 1, 2$ between the same two nodes, with radii $r = (r_1, r_2)$, fixes:

- the mean wall shear stress $\tau_i(r) = Q r_i / \bigl(2(\kappa(r_1) + \kappa(r_2))\bigr)$;
- the radius-adaptation vector field $C\,(\tau_i(r) - \bar\tau)(r_i - r_{\min})$;
- the admissible solutions on a set $s$ of times: radii with $r_i(t) \ge r_{\min}$ for $t \in s$
  whose derivative within $s$ equals the vector field;
- the symmetric equilibria: radii $r^* > r_{\min}$ with $\tau_1 = \tau_2 = \bar\tau$ at
  $r_1 = r_2 = r^*$.

The structure accepts arbitrary real parameters and any function $\kappa$, and any set of
times, though solutions are usually taken on an interval; the hypotheses $r_{\min} > 0$,
$\kappa > 0$ on positive radii, $Q > 0$ and $C \ne 0$ belong to
`meanShearStressRadiusAdaptation`. Qi et al. (2024, Materials and Methods, Eqs. 4–5, and
Results) state the model for the parallel network of two unit-length vessels with constant
inflow $Q$, one common target $\bar\tau$, and $r_{\min} = R/2$, where $R$ is the volumetric
radius of an undeformed red blood cell. -/
structure Model (rMin Q C target : ℝ) (κ : ℝ → ℝ) where
  /-- Mean wall shear stress of each vessel at a radius configuration. -/
  shearStress : (Fin 2 → ℝ) → Fin 2 → ℝ
  shearStress_eq : ∀ (r : Fin 2 → ℝ) (i : Fin 2),
    shearStress r i = Q * r i / (2 * (κ (r 0) + κ (r 1)))
  /-- The autonomous radius-adaptation vector field. -/
  field : (Fin 2 → ℝ) → Fin 2 → ℝ
  field_eq : ∀ (r : Fin 2 → ℝ) (i : Fin 2),
    field r i = C * (shearStress r i - target) * (r i - rMin)
  /-- Admissible solutions on a specified time domain. -/
  IsSolution : (ℝ → Fin 2 → ℝ) → Set ℝ → Prop
  isSolution_iff : ∀ (r : ℝ → Fin 2 → ℝ) (s : Set ℝ),
    IsSolution r s ↔ (∀ t ∈ s, ∀ i, rMin ≤ r t i) ∧
      IsIntegralCurveOn r (fun _ => field) s
  /-- Common interior radii at which both vessels attain the target shear stress. -/
  IsSymmetricEquilibrium : ℝ → Prop
  isSymmetricEquilibrium_iff : ∀ rStar : ℝ,
    IsSymmetricEquilibrium rStar ↔ rMin < rStar ∧
      ∀ i : Fin 2, shearStress (fun _ => rStar) i = target

/-- **Mean-shear-stress radius adaptation in a parallel two-vessel loop.**
For two unit-length vessels between the same two nodes, fix a positive minimum radius,
a common conductance–radius function positive on positive radii, a positive constant total
inflow, a nonzero constant adaptation rate, and one common target mean shear stress.
The requested model has shear stress `Q rᵢ / (2 (κ(r₁) + κ(r₂)))`, admissible solutions
`rᵢ ≥ rMin` of `rᵢ' = C (τᵢ - target) (rᵢ - rMin)`, and symmetric equilibria given by
`r₁ = r₂ = rStar > rMin` with both shear stresses equal to `target`.
The restriction `C ≠ 0` belongs to this definition's convention; the source does not
impose it. The target has no positivity restriction, and no regularity of `κ` is assumed.

Source: Y. Qi et al., "Hemodynamic regulation allows stable growth of microvascular networks",
*Proceedings of the National Academy of Sciences* 121(9) (2024), e2310993121,
Materials and Methods, Eqs. 4–5, and Results, the parallel two-vessel network;
https://doi.org/10.1073/pnas.2310993121;
https://pmc.ncbi.nlm.nih.gov/articles/PMC10907248/. -/
def_wanted meanShearStressRadiusAdaptation (rMin Q C target : ℝ) (κ : ℝ → ℝ)
    (hrMin : 0 < rMin) (hκ : ∀ r : ℝ, 0 < r → 0 < κ r)
    (hQ : 0 < Q) (hC : C ≠ 0) : Model rMin Q C target κ

end WantedExt.Biology.MeanShearStressRadiusAdaptationWanted
