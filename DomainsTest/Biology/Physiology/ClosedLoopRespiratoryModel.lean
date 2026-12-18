/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.ClosedLoopRespiratoryModel
import Mathlib.Tactic.NormNum

/-!
# Tests of the closed-loop respiratory model

The parameter restrictions are satisfiable, the specification of the closed-loop vector field
determines it at every state with positive lung volume and arterial oxygen pressure, alveolar
mixing stops while the lungs do not expand, and the membrane potential is at rest when it equals
every reversal potential.
-/

namespace DomainsTest.Biology.Physiology.ClosedLoopRespiratoryModel

open WantedExt.Biology.ClosedLoopRespiratoryModelWanted

/-- Parameters with every restricted constant equal to `1`, unit slopes, and every threshold,
reversal potential and the inspired pressure equal to `0`: the restrictions can be met. -/
private noncomputable def unitParameters : Parameters where
  C := 1
  gK := 1
  gNaP := 1
  gNa := 1
  gL := 1
  ra := 1
  rd := 1
  Tmax := 1
  Kp := 1
  E₁ := 1
  E₂ := 1
  vol₀ := 1
  τLB := 1
  ζ := 1
  η := 1
  β := 1
  M := 1
  φ := 1
  σg := 1
  R := 1
  Tbody := 1
  K := 1
  c := 1
  τn := 1
  τh := 1
  EK := 0
  ENa := 0
  EL := 0
  Etonic := 0
  VT := 0
  Pext := 0
  θg := 0
  θn := 0
  θh := 0
  θp := 0
  θm := 0
  σn := 1
  σh := 1
  σp := 1
  σm := 1
  positive := by simp
  slopes_ne_zero := by simp

-- At the unit parameters, motor activation `1` and lung volume `2` give a zero volume derivative.
example : ((closedLoopRespiratoryField unitParameters).1 ⟨0, 0, 0, 1, 2, 0, 1⟩).volL = 0 := by
  norm_num [closedLoopRespiratoryField, unitParameters]

-- Every field meeting the specification agrees with `closedLoopRespiratoryField p` at each state
-- with positive lung volume and arterial oxygen pressure.
example (p : Parameters) (G : type_of% (closedLoopRespiratoryField p)) (s : State)
    (hv : 0 < s.volL) (hP : 0 < s.Pa) : G.1 s = (closedLoopRespiratoryField p).1 s := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := G.2 s hv hP
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := (closedLoopRespiratoryField p).2 s hv hP
  have hC : p.C ≠ 0 := (p.positive p.C (by simp)).ne'
  have hvol : (G.1 s).volL = ((closedLoopRespiratoryField p).1 s).volL := g5.trans f5.symm
  have hPA : (G.1 s).PA = ((closedLoopRespiratoryField p).1 s).PA := by rw [g6, f6, hvol]
  have key : ∀ a b : State, a.V = b.V → a.n = b.n → a.h = b.h → a.α = b.α →
      a.volL = b.volL → a.PA = b.PA → a.Pa = b.Pa → a = b := by
    rintro ⟨⟩ ⟨⟩ hV hn hh hα hvl hA ha
    simp_all
  exact key _ _ (mul_left_cancel₀ hC (g1.trans f1.symm)) (g2.trans f2.symm) (g3.trans f3.symm)
    (g4.trans f4.symm) hvol hPA (g7.trans f7.symm)

-- While the lung volume does not grow, the alveolar pressure only exchanges with the blood.
example (p : Parameters) (s : State) (h : p.E₁ * s.α - p.E₂ * (s.volL - p.vol₀) ≤ 0) :
    ((closedLoopRespiratoryField p).1 s).PA = -((s.PA - s.Pa) / p.τLB) := by
  change (p.Pext - s.PA) / s.volL * max (p.E₁ * s.α - p.E₂ * (s.volL - p.vol₀)) 0 -
    (s.PA - s.Pa) / p.τLB = _
  rw [max_eq_right h, mul_zero, zero_sub]

-- When the membrane potential equals every reversal potential, no current flows.
example (p : Parameters) (s : State) (hK : p.EK = s.V) (hNa : p.ENa = s.V) (hL : p.EL = s.V)
    (ht : p.Etonic = s.V) : ((closedLoopRespiratoryField p).1 s).V = 0 := by
  simp [closedLoopRespiratoryField, hK, hNa, hL, ht]

end DomainsTest.Biology.Physiology.ClosedLoopRespiratoryModel
