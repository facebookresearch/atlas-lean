/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Perfect
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Xia–Xue resolution of the Painlevé conjecture -/

open Filter Topology

namespace WantedExt.Physics.CelestialMechanics

open WantedExt.Physics.AstrophysicalFluids

/-- **Painlevé, Xia and Xue on non-collision singularities.** A solution `q` of the Newtonian
`N`-body problem (`cmNBodySolves`) on `[0, t*)`, `t* < ∞`, has a non-collision singularity at
`t*` if `q(t)` has no limit as `t → t*⁻`.

* (Painlevé) For `N = 3` in `ℝ³` there are none: every solution on `[0, t*)` has a limit.
* (Xia) For every `N ≥ 5` in `ℝ³` there are masses and a solution with a non-collision
  singularity.
* (Xue) For `N = 4` in `ℝ²` there are masses and a Cantor set (nonempty, compact, perfect,
  totally disconnected) of initial positions and velocities whose solutions all have a
  non-collision singularity with moment of inertia `I(q(t)) → ∞` as `t → t*⁻`.

`N ≥ 4` is necessary (Painlevé); the constructions stated here cover `N ≥ 5` in `ℝ³` and `N = 4`
in `ℝ²`.

Sources: Z. Xia, "The existence of noncollision singularities in Newtonian systems", Annals of
Mathematics 135 (1992), 411–468; J. Xue, "Noncollision singularities in a planar four-body
problem", Acta Mathematica 224 (2020), 253–388, doi:10.4310/ACTA.2020.v224.n2.a2; R. McGehee,
"Von Zeipel's theorem on singularities in celestial mechanics", Expositiones Mathematicae 4
(1986), 335–345. -/
public theorem_wanted xia_xue_noncollision_singularities (G : ℝ) (hG : 0 < G) :
    -- Painlevé: no non-collision singularity for three bodies
    (∀ (m : Fin 3 → ℝ), (∀ i, 0 < m i) → ∀ (tstar : ℝ) (q : ℝ → Fin 3 → fluidE3),
      0 < tstar → cmNBodySolves G m q (Set.Ico 0 tstar) →
      ∃ L : Fin 3 → fluidE3, Tendsto q (𝓝[<] tstar) (𝓝 L)) ∧
    -- Xia: spatial problem with `N ≥ 5` bodies
    (∀ N : ℕ, 5 ≤ N → ∃ (m : Fin N → ℝ) (tstar : ℝ) (q : ℝ → Fin N → fluidE3),
      (∀ i, 0 < m i) ∧ 0 < tstar ∧ cmNBodySolves G m q (Set.Ico 0 tstar) ∧
      ¬ ∃ L : Fin N → fluidE3, Tendsto q (𝓝[<] tstar) (𝓝 L)) ∧
    -- Xue: planar four-body problem, Cantor set of initial data
    ∃ (m : Fin 4 → ℝ) (S : Set ((Fin 4 → cmPlane) ×
        (Fin 4 → cmPlane))),
      (∀ i, 0 < m i) ∧ S.Nonempty ∧ IsCompact S ∧ Perfect S ∧ IsTotallyDisconnected S ∧
      ∀ z ∈ S, ∃ (tstar : ℝ) (q : ℝ → Fin 4 → cmPlane),
        0 < tstar ∧ cmNBodySolves G m q (Set.Ico 0 tstar) ∧ q 0 = z.1 ∧
        (fun i => deriv (fun s => q s i) 0) = z.2 ∧
        (¬ ∃ L : Fin 4 → cmPlane, Tendsto q (𝓝[<] tstar) (𝓝 L)) ∧
        Tendsto (fun t => cmMomentOfInertia m (q t)) (𝓝[<] tstar) atTop

end WantedExt.Physics.CelestialMechanics
