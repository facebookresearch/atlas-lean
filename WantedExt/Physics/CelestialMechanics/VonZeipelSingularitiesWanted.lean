/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

/-! # von Zeipel's theorem on non-collision singularities -/

open Filter Topology

namespace WantedExt.Physics.CelestialMechanics

open WantedExt.Physics.AstrophysicalFluids

/-- **von Zeipel's theorem.** Let `d ∈ {1, 2, 3}`, `G > 0`, masses `mᵢ > 0`, and let `q` solve the
Newtonian `N`-body problem in `ℝᵈ` (`cmNBodySolves`) on `[0, t*)`, `t* < ∞`, maximally: no
solution on `[0, t* + ε)` agrees with it. Then `q(t)` has a limit in `(ℝᵈ)ᴺ` as `t → t*⁻` (a
collision singularity) iff the moment of inertia `I = ∑ mᵢ|qᵢ|²` (`cmMomentOfInertia`) stays
bounded on `[0, t*)`. Consequently at a non-collision singularity `I(t) → +∞` as `t → t*⁻`.

Sources: H. von Zeipel, "Sur les singularités du problème des n corps", Arkiv för Matematik,
Astronomi och Fysik 4 (1908), 1–4; R. McGehee, "Von Zeipel's theorem on singularities in
celestial mechanics", Expositiones Mathematicae 4 (1986), 335–345. -/
public theorem_wanted von_zeipel_singularities (d N : ℕ) (hd : 1 ≤ d) (hd3 : d ≤ 3) (G : ℝ)
    (hG : 0 < G) (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (tstar : ℝ) (htstar : 0 < tstar)
    (q : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (hq : cmNBodySolves G m q (Set.Ico 0 tstar))
    (hmax : ∀ (ε : ℝ) (q' : ℝ → Fin N → EuclideanSpace ℝ (Fin d)), 0 < ε →
      ¬ (cmNBodySolves G m q' (Set.Ico 0 (tstar + ε)) ∧ ∀ t ∈ Set.Ico 0 tstar, q' t = q t)) :
    ((∃ L : Fin N → EuclideanSpace ℝ (Fin d), Tendsto q (𝓝[<] tstar) (𝓝 L)) ↔
      BddAbove ((fun t => cmMomentOfInertia m (q t)) '' Set.Ico 0 tstar)) ∧
    ((¬ ∃ L : Fin N → EuclideanSpace ℝ (Fin d), Tendsto q (𝓝[<] tstar) (𝓝 L)) →
      Tendsto (fun t => cmMomentOfInertia m (q t)) (𝓝[<] tstar) atTop)

end WantedExt.Physics.CelestialMechanics
