/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.MembraneCable
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace WantedExt.Biology

open MathlibExt.Biology.Biophysics.MembraneCable

/-- The constant-field membrane ion-transport model for a single ion species of
nonzero integer valence `z`, with positive thickness `a`, constants `R`, `T`, `F`,
diffusion coefficient `D`, partition coefficient `β`, nonnegative aqueous
concentrations `CIn`, `COut`, and inside-minus-outside voltage `V`.
The data record a pair `(c, J)` and its associated outward electric current density `I`.
The profile `c` is continuously differentiable on `[0, a]`, with derivatives taken
within that interval, and satisfies surface partitioning and constant outward
Nernst–Planck flux `J` in the linear potential `φ x = V * (1 - x / a)`.
Permeability is `P = D * β / a > 0`, reduced voltage is `w = z * F * V / (R * T)`,
and current density is `I = z * F * J`.

Source: O. Alvarez and R. Latorre, "The enduring legacy of the 'constant-field
equation' in membrane ion transport", Journal of General Physiology 149(10)
(2017), 911–920, https://doi.org/10.1085/jgp.201711839, sections "The Goldman
current equation" and "The Goldman equation for zero-current potential", and
Appendix A, Eqs. (A1)–(A10). -/
public def_wanted constant_field_membrane_ion_transport_model
    (a R T F D β CIn COut V : ℝ) (z : ℤ)
    (ha : 0 < a) (hR : 0 < R) (hT : 0 < T) (hF : 0 < F)
    (hz : z ≠ 0) (hD : 0 < D) (hβ : 0 < β)
    (hCIn : 0 ≤ CIn) (hCOut : 0 ≤ COut) :
    let P := D * β / a
    let w := (z : ℝ) * F * V / (R * T)
    let φ : ℝ → ℝ := fun x => V * (1 - x / a)
    let s := Set.Icc 0 a
    { model : ((ℝ → ℝ) × ℝ) × ℝ //
      let c := model.1.1
      let J := model.1.2
      let I := model.2
      0 < P ∧
      ContDiffOn ℝ 1 c s ∧
      φ 0 = V ∧ φ a = 0 ∧
      (∀ x ∈ s, HasDerivWithinAt φ (-V / a) s x ∧
        -derivWithin φ s x = V / a) ∧
      c 0 = β * CIn ∧ c a = β * COut ∧
      (∀ x ∈ s,
        J = nernstPlanckFlux D R T (z : ℝ) F (c x)
          (derivWithin c s x) (derivWithin φ s x) ∧
        J = -D * (derivWithin c s x - w / a * c x)) ∧
      I = (z : ℝ) * F * J }

end WantedExt.Biology
