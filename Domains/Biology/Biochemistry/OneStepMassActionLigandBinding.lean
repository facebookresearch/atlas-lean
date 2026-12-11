/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-! # One-step mass-action ligand binding

Equilibrium and time-dependent predicates for a single class of receptor sites.
-/

namespace WantedExt.Biology.OneStepMassActionLigandBindingWanted

/-- Predicates and derived quantities of a one-step ligand-binding model. -/
structure ModelData where
  isBindingEquilibrium : ℝ → ℝ → ℝ → Prop
  associationConstant : ℝ
  occupancy : ℝ → ℝ
  isClosedEquilibrium : ℝ → ℝ → ℝ → ℝ → Prop
  depletion : ℝ → ℝ → ℝ
  isKineticSolution : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  isClampedSolution : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → Prop
  obsRelaxationRate : ℝ → ℝ

/-- **One-step mass-action ligand-binding model.** Ideal reversible 1:1 binding `R + L ⇌ RL`
of a ligand to a single uniform class of independent receptor sites (counted per site): an
equilibrium model of binding states, a kinetic model of binding trajectories, and the
clamped-ligand specialization. Total receptor site concentration `RT > 0`, equilibrium
dissociation constant `Kd > 0` (equivalently, association constant `K = 1 / Kd`), association
rate `kon > 0` and dissociation rate `koff > 0`, with `Kd = koff / kon`.

Nonnegative concentrations `r = [R]` (free receptor), `l = [L]` (free ligand) and
`rl = [RL]` (complex) form a binding equilibrium (`isBindingEquilibrium`) when
`Kd * rl = r * l` and `r + rl = RT`. The fractional occupancy of receptor sites is
`occupancy rl = rl / RT`. With a prescribed total ligand concentration `LT ≥ 0`, the
closed-system (depletion) equilibrium (`isClosedEquilibrium`) is a binding equilibrium
with ligand conservation `l + rl = LT`; for `LT > 0` the ligand depletion is
`depletion LT rl = rl / LT`.

Under one-step mass-action kinetics, trajectories `r l rl : ℝ → ℝ` form a kinetic solution
(`isKineticSolution`) when receptor conservation `r t = RT - rl t` holds and the complex
concentration satisfies `d[RL]/dt = kon * r t * l t - koff * rl t` for `t ≥ 0`. Under the
clamped-ligand (pseudo-first-order) assumption (`isClampedSolution`), free ligand is held
identically constant at `l t = c` with `c ≥ 0` for all `t ≥ 0`, and `rl` satisfies the
constant-input linear relaxation equation
`d[RL]/dt = kon * c * RT - (kon * c + koff) * rl t` for `t ≥ 0`, with observed relaxation
rate `obsRelaxationRate c = kon * c + koff`.

Derivatives are within `Set.Ici 0` (`HasDerivWithinAt`), the right-sided derivative at
`t = 0` and the ordinary derivative at `t > 0`. Receptor conservation is imposed for
`t ≥ 0`, the domain on which the kinetic model is posed. The positivity consequences
`0 < associationConstant` and `0 < obsRelaxationRate c` (for `0 ≤ c`) follow from the
hypotheses and are not restated as conditions. The proof arguments specify this physical
parameter regime; the fields themselves are given by the same formulas regardless of the proofs.

Sources: E. C. Hulme and M. A. Trevethick, "Ligand binding assays at equilibrium:
validation and interpretation", British Journal of Pharmacology 161(6) (2010), 1219–1237,
https://doi.org/10.1111/j.1476-5381.2009.00604.x ("Saturation binding studies",
"Time-course of binding and dissociation", "The effect of radioligand depletion on tracer
association and equilibrium binding"); I. Jarmoskaite, I. AlSadhan, P. P. Vaidyanathan and
D. Herschlag, "How to measure and evaluate binding affinities", eLife 9 (2020), e57264,
https://doi.org/10.7554/eLife.57264 ("Vary incubation time to test for equilibration",
"Avoid the titration regime", Appendix 1). -/
noncomputable def oneStepMassActionLigandBinding (RT Kd kon koff : ℝ)
    (_hRT : 0 < RT) (_hKd : 0 < Kd) (_hkon : 0 < kon) (_hkoff : 0 < koff)
    (_hKd_eq : Kd = koff / kon) :
    { M : ModelData //
      (∀ r l rl : ℝ, M.isBindingEquilibrium r l rl ↔
        0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ rl ∧ Kd * rl = r * l ∧ r + rl = RT) ∧
      (M.associationConstant = 1 / Kd) ∧
      (∀ rl : ℝ, M.occupancy rl = rl / RT) ∧
      (∀ LT r l rl : ℝ, M.isClosedEquilibrium LT r l rl ↔
        0 ≤ LT ∧ M.isBindingEquilibrium r l rl ∧ l + rl = LT) ∧
      (∀ LT rl : ℝ, 0 < LT → M.depletion LT rl = rl / LT) ∧
      (∀ r l rl : ℝ → ℝ, M.isKineticSolution r l rl ↔
        (∀ t : ℝ, 0 ≤ t → r t = RT - rl t) ∧
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt rl (kon * r t * l t - koff * rl t) (Set.Ici 0) t) ∧
      (∀ c : ℝ, ∀ l rl : ℝ → ℝ, M.isClampedSolution c l rl ↔
        0 ≤ c ∧ (∀ t : ℝ, 0 ≤ t → l t = c) ∧
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt rl (kon * c * RT - (kon * c + koff) * rl t)
            (Set.Ici 0) t) ∧
      ∀ c : ℝ, M.obsRelaxationRate c = kon * c + koff } := by
  let bindingEquilibrium (r l rl : ℝ) : Prop :=
    0 ≤ r ∧ 0 ≤ l ∧ 0 ≤ rl ∧ Kd * rl = r * l ∧ r + rl = RT
  refine ⟨{
    isBindingEquilibrium := bindingEquilibrium
    associationConstant := 1 / Kd
    occupancy := fun rl => rl / RT
    isClosedEquilibrium := fun LT r l rl => 0 ≤ LT ∧ bindingEquilibrium r l rl ∧ l + rl = LT
    depletion := fun LT rl => rl / LT
    isKineticSolution := fun r l rl =>
      (∀ t : ℝ, 0 ≤ t → r t = RT - rl t) ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt rl (kon * r t * l t - koff * rl t) (Set.Ici 0) t
    isClampedSolution := fun c l rl =>
      0 ≤ c ∧ (∀ t : ℝ, 0 ≤ t → l t = c) ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt rl (kon * c * RT - (kon * c + koff) * rl t) (Set.Ici 0) t
    obsRelaxationRate := fun c => kon * c + koff }, ?_⟩
  exact ⟨fun _ _ _ => Iff.rfl, rfl, fun _ => rfl, fun _ _ _ _ => Iff.rfl,
    fun _ _ _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ => rfl⟩

end WantedExt.Biology.OneStepMassActionLigandBindingWanted
