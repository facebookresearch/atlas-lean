/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.LandModel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-!
# Tests for the Land model of human cardiac active tension

* With no bound crossbridges the active tension is zero.
* A trajectory that is constant in time satisfies the dynamic relation at a time exactly when its
  stretch, calcium concentration and state are admissible, the six right-hand sides vanish at zero
  stretch rate, and its tension is the active tension. So every calibration steady state, held
  constant with its active tension, satisfies the dynamic relation at every time.
* For one set of parameters, the stretch `1`, the calcium concentration `1` and the state
  `CaTRPN = 1/2`, `B = W = S = 1/4`, `ζw = ζs = 0` form a calibration steady state, with duty
  ratio `1/3` and active tension `3/4`. Both relations are therefore satisfiable, and the dynamic
  relation rejects every other constant tension for that constant trajectory.
* With the same parameters, the stretch `1 + s`, the calcium concentration `1`, the distortions
  `ζw = ζs = s` with the other states held at that steady state, and the tension `3/4` satisfy the
  dynamic relation at time `0`, where the stretch rate is `1`.
-/

open WantedExt.Biology.LandModelWanted

namespace DomainsTest.Biology.Physiology.LandModel

/-- With no bound crossbridges, `W = S = 0`, the active tension is zero. -/
example (p : Parameters) (stretch : ℝ) (x : State) (hW : x.W = 0) (hS : x.S = 0) :
    activeTension p stretch x = 0 := by
  simp [activeTension, hW, hS]

/-- A trajectory that is constant in time satisfies the dynamic relation at time `t` exactly when
its stretch, calcium concentration and state are admissible, the six right-hand sides vanish at
zero stretch rate, and its tension is the active tension. -/
theorem landModel_dynamic_const_iff (p : Parameters) (stretch Ca Ta t : ℝ) (x : State) :
    (landModel p).1.1 (fun _ => stretch) (fun _ => Ca) (fun _ => x) (fun _ => Ta) t ↔
      0 < p.nTRPN ∧ 0 < p.rs ∧ 0 < stretch ∧ 0 ≤ Ca ∧
        0 < calciumSensitivity p stretch ∧ 0 < x.CaTRPN ∧ x.CaTRPN ≤ 1 ∧
        (rates p stretch 0 Ca x).CaTRPN = 0 ∧ (rates p stretch 0 Ca x).B = 0 ∧
        (rates p stretch 0 Ca x).W = 0 ∧ (rates p stretch 0 Ca x).S = 0 ∧
        (rates p stretch 0 Ca x).ζw = 0 ∧ (rates p stretch 0 Ca x).ζs = 0 ∧
        Ta = activeTension p stretch x := by
  have hconst (c v : ℝ) : HasDerivAt (fun _ : ℝ => c) v t ↔ v = 0 :=
    ⟨fun h => h.unique (hasDerivAt_const t c), fun h => h ▸ hasDerivAt_const t c⟩
  rw [(landModel p).2.1]
  simp only [deriv_const, hconst, true_and]

/-- Every calibration steady state, held constant in time with its active tension, satisfies the
dynamic relation at every time. -/
example (p : Parameters) (stretch Ca t : ℝ) (x : State) (h : (landModel p).1.2 stretch Ca x) :
    (landModel p).1.1 (fun _ => stretch) (fun _ => Ca) (fun _ => x)
      (fun _ => activeTension p stretch x) t := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, -, -⟩ :=
    ((landModel p).2.2 stretch Ca x).1 h
  exact (landModel_dynamic_const_iff p stretch Ca _ t x).2
    ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, rfl⟩

/-- Parameters with an explicit calibration steady state. -/
noncomputable def steadyParameters : Parameters where
  nTRPN := 1
  nTm := 2
  kTRPN := 1
  kb := 1
  ku := 4
  kuw := 2
  kwu := 1
  kws := 1
  ksu := 1
  Aw := 1
  As := 1
  cw := 1
  cs := 1
  γw := 1
  γs := 1
  CaT50ref := 1
  β0 := 1
  β1 := 1
  Tref := 1
  rs := 1 / 3

/-- The state of that calibration steady state. -/
noncomputable def steadyState : State where
  CaTRPN := 1 / 2
  B := 1 / 4
  W := 1 / 4
  S := 1 / 4
  ζw := 0
  ζs := 0

/-- The stretch `1`, the calcium concentration `1` and `steadyState` form a calibration steady
state of the model with parameters `steadyParameters`. -/
theorem steady_calibration : (landModel steadyParameters).1.2 1 1 steadyState := by
  rw [(landModel steadyParameters).2.2]
  norm_num [steadyParameters, steadyState, rates, unblocked, calciumSensitivity, unbindingW,
    unbindingS]

/-- The active tension of that steady state is `3/4`. -/
theorem steady_activeTension : activeTension steadyParameters 1 steadyState = 3 / 4 := by
  norm_num [activeTension, lengthFactor, hPrime, steadyParameters, steadyState]

/-- The steady state, held constant in time, satisfies the dynamic relation at every time with
tension `3/4`, and with no other constant tension. -/
example (t Ta : ℝ) :
    (landModel steadyParameters).1.1 (fun _ => 1) (fun _ => 1) (fun _ => steadyState)
      (fun _ => Ta) t ↔ Ta = 3 / 4 := by
  rw [landModel_dynamic_const_iff, steady_activeTension]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, -, -⟩ :=
    ((landModel steadyParameters).2.2 1 1 steadyState).1 steady_calibration
  exact ⟨fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.2,
    fun h => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h⟩⟩

/-- At time `0`, the stretch `1 + s`, the constant calcium concentration `1` and the state
`steadyState` with distortions `ζw = ζs = s` satisfy the dynamic relation with tension `3/4`;
the stretch rate there is `1`. -/
example :
    (landModel steadyParameters).1.1 (fun s => 1 + s) (fun _ => 1)
      (fun s => { steadyState with ζw := s, ζs := s }) (fun _ => 3 / 4) 0 := by
  have hstretch : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 1
  rw [(landModel steadyParameters).2.1, hstretch.deriv]
  refine ⟨?_, ?_, ?_, hstretch, ?_⟩
  all_goals norm_num [steadyParameters, steadyState, rates, unblocked, calciumSensitivity,
    unbindingW, unbindingS, activeTension, lengthFactor, hPrime, hasDerivAt_const, hasDerivAt_id']

end DomainsTest.Biology.Physiology.LandModel
