/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FixedPotentialFba

open Matrix MathlibExt.Biology.Dynamics.SystemsBiology
open WantedExt.Biology.ThermodynamicallyFeasibleFluxWanted WantedExt.Biology.FixedPotentialFbaWanted

/-- An internal reaction with positive Gibbs energy keeps its lower bound and has its upper bound
capped at zero. -/
example : tightenedUpper (1 : Matrix (Fin 1) (Fin 1) ℝ) Set.univ ![1] ![5] 0 = 0 := by
  simp [tightenedUpper, Matrix.mulVec, dotProduct]

/-- An exchange reaction keeps both bounds. -/
example : tightenedLower (1 : Matrix (Fin 1) (Fin 1) ℝ) ∅ ![1] ![-5] 0 = -5 := by
  simp [tightenedLower]

/-- A positive Gibbs energy with a positive lower bound makes the tightened problem infeasible. -/
example (b : Fin 1 → ℝ) :
    fbaFeasible (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (tightenedLower 1 Set.univ ![1] ![1]) (tightenedUpper 1 Set.univ ![1] ![5]) b = ∅ :=
  (fixedPotentialFba_spec 1 Set.univ ![1] ![1] ![5] 0 b).2.2.2.2.2 0 (Set.mem_univ 0)
    (by simp [Matrix.mulVec, dotProduct]) (by simp)

/-- Thermodynamically feasible fluxes for fixed potentials are the fluxes within the tightened
bounds. -/
example {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) (I : Set (Fin n)) (μ : Fin m → ℝ)
    (l u c : Fin n → ℝ) (b : Fin m → ℝ) (v : Fin n → ℝ)
    (hv : v ∈ fbaFeasible S (tightenedLower S I μ l) (tightenedUpper S I μ u) b) :
    IsThermodynamicallyFeasibleFor S I μ v := by
  rw [← (fixedPotentialFba_spec S I μ l u c b).1] at hv
  exact hv.2
