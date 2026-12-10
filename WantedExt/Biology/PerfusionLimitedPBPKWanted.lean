/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.WithBot

@[expose] public section

namespace WantedExt.Biology.PerfusionLimitedPBPKWanted

/-- Perfusion-limited organ rate: the time derivative of the tissue concentration `Ci` in an
organ of volume `V`, blood flow `Q`, tissue-to-blood partition coefficient `Kp`, intrinsic
clearance `CLint` and unbound blood fraction `fu`, at blood concentration `Cb`, namely
`(Q * (Cb - Ci / Kp) - fu * CLint * (Ci / Kp)) / V`. Under well-stirred (perfusion-limited)
tissue equilibration the venous effluent leaving the organ has concentration `Ci / Kp`, so
`Q * (Cb - Ci / Kp)` is the net convective uptake and `fu * CLint * (Ci / Kp)` the intrinsic
elimination; in the model `V > 0`, so this is the source balance
`V * dCi/dt = Q * (Cb - Ci / Kp) - fu * CLint * (Ci / Kp)` divided by `V`. -/
noncomputable def organRate (Q Kp CLint fu V Cb Ci : ℝ) : ℝ :=
  (Q * (Cb - Ci / Kp) - fu * CLint * (Ci / Kp)) / V

/-- Perfusion-limited central-blood rate: the time derivative of the blood concentration `Cb`
in a blood pool of volume `Vb`, with cardiac output `Qco`, direct blood elimination clearance
`CLb`, intravenous input rate `u` and venous return `venous` (the summed organ effluents
`∑ i, Q i * (Ci / Kp i)`), namely `(u + venous - Qco * Cb - CLb * Cb) / Vb`. In the model
`Vb > 0`, so this is the source balance
`Vb * dCb/dt = u + venous - Qco * Cb - CLb * Cb` divided by `Vb`. -/
noncomputable def bloodRate (Qco CLb Vb u venous Cb : ℝ) : ℝ :=
  (u + venous - Qco * Cb - CLb * Cb) / Vb

/-- **Perfusion-limited physiologically-based pharmacokinetic (PBPK) model.** The body is a
closed circulatory network of `m ≥ 1` parallel organ compartments of volumes `V i > 0`, blood
flows `Q i > 0` summing to cardiac output `Qco = ∑ i, Q i`, tissue-to-blood partition
coefficients `Kp i > 0` and intrinsic clearances `CLint i ≥ 0`, perfused by a single central
blood pool of volume `Vb > 0` and concentration `Cb` (lumping pulmonary transit), with unbound
blood fraction `fu ∈ (0, 1]`, direct blood elimination clearance `CLb ≥ 0` and continuous
intravenous input rate `u t ≥ 0` into blood. Under perfusion-limited (well-stirred) tissue
equilibration the venous effluent leaving organ `i` has concentration `C i t / Kp i`, and the
linear PBPK mass-balance ODE system is, for each organ `i`,
`V i * d(C i)/dt = Q i * (Cb - C i / Kp i) - fu * CLint i * (C i / Kp i)` and for blood
`Vb * dCb/dt = u + ∑ i, Q i * (C i / Kp i) - Qco * Cb - CLb * Cb`.

`IsSolution C Cb τ` holds exactly when `τ` is an end time strictly after `t₀` (possibly `⊤`)
and the `m` organ concentrations and the blood concentration satisfy the organ and blood ODEs,
with right-hand sides `organRate` and `bloodRate`, at every time of `[t₀, τ)`. The derivative
at `t₀` is taken within `Set.Ici t₀`, hence one-sided, so nothing before the initial time is
constrained. This specifies the model equations; it states no initial conditions and no
existence, uniqueness or positivity claim.

Sources: K. B. Bischoff and R. G. Brown, "Drug distribution in mammals", Chemical Engineering
Progress Symposium Series 62(66) (1966), 33–45; modern review in M. Rowland, C. Peck and
G. Tucker, "Physiologically-based pharmacokinetics in drug development and regulatory
science", Annual Review of Pharmacology and Toxicology 51 (2011), 45–73,
https://doi.org/10.1146/annurev-pharmtox-010510-100540; I. Nestorov, "Whole body
pharmacokinetic models", Clinical Pharmacokinetics 42(10) (2003), 883–908
(perfusion-limited PBPK mass balances),
https://doi.org/10.2165/00003088-200342100-00002. -/
public def_wanted perfusion_limited_pbpk
    (m : ℕ)
    (V Q Kp CLint : Fin m → ℝ) (Vb Qco CLb fu : ℝ) (u : ℝ → ℝ) (t₀ : ℝ)
    (hm : 1 ≤ m)
    (hV : ∀ i, 0 < V i) (hQ : ∀ i, 0 < Q i)
    (hQco : Qco = ∑ i, Q i)
    (hKp : ∀ i, 0 < Kp i)
    (hCLint : ∀ i, 0 ≤ CLint i)
    (hfu : 0 < fu) (hfu1 : fu ≤ 1)
    (hVb : 0 < Vb) (hCLb : 0 ≤ CLb)
    (hu : Continuous u) (hu_nonneg : ∀ t, 0 ≤ u t) :
    { IsSolution : (Fin m → ℝ → ℝ) → (ℝ → ℝ) → WithTop ℝ → Prop //
      ∀ (C : Fin m → ℝ → ℝ) (Cb : ℝ → ℝ) (τ : WithTop ℝ), IsSolution C Cb τ ↔
        ((t₀ : WithTop ℝ) < τ) ∧
        ∀ t : ℝ, t₀ ≤ t → (t : WithTop ℝ) < τ →
          (∀ i, HasDerivWithinAt (C i)
            (organRate (Q i) (Kp i) (CLint i) fu (V i) (Cb t) (C i t))
            (Set.Ici t₀) t) ∧
          HasDerivWithinAt Cb
            (bloodRate Qco CLb Vb (u t) (∑ i, Q i * (C i t / Kp i)) (Cb t))
            (Set.Ici t₀) t }

end WantedExt.Biology.PerfusionLimitedPBPKWanted
