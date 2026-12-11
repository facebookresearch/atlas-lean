/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.GouyChapman
import Domains.Physics.DebyeScreening
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Numerical checks for Debye screening near a charged plane

The examples in `DomainsTest.Physics.DebyeScreening` instantiate
`WantedExt.Physics.debye_screening` at bulk densities `n₀ = 1`, charge `qₑ = 1`,
temperature `T = 1`, Boltzmann constant `k = 1`, permittivity `ε = 2` and surface charge
`σ = 3`, where the Debye length is `debye 1 2 1 1 1 = 1`. They check the Debye-length value,
that the nonlinear right-hand side agrees up to sign at `±1`, both directions of the
general-solution characterization (the forward direction on an abstract solution, the backward on a
non-degenerate profile), both directions of the boundedness characterization on non-degenerate
profiles, uniqueness of the boundary value solution at the plane, and that `v / D²` is the
linearization of the nonlinear right-hand side. A second instance at `ε = 8` has Debye length
`debye 1 8 1 1 1 = 2`; its existence clause shows that the screened potential there solves the
boundary value problem, with derivative the negated screened field, and its uniqueness
conclusion gives an abstract boundary value solution `φ 0 = 3 / 4`, `φ 2 = 3 / 4 * exp (-1)` and
`-φ' 2 = 3 / 8 * exp (-1)`. These check the potential amplitude and the decay rate of both
potential and field away from the plane.
The theorem also gives joint decay of the two distinct profiles.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 7-4, Eqs. (7.30)–(7.39),
https://www.feynmanlectures.caltech.edu/II_07.html.
-/

namespace DomainsTest.Physics.DebyeScreening

open Filter Set Topology
open WantedExt.Physics
open WantedExt.Biology.Biophysics.GouyChapmanWanted

/-- The screened system at `n₀ = qₑ = T = k = 1`, `ε = 2`, `σ = 3`. -/
private theorem inst :
    let D := debye (1 : ℝ) 2 1 1 1
    let rhs : ℝ → ℝ := fun v =>
      -(1 * 1 / 2) * (Real.exp (-1 * v / (1 * 1)) - Real.exp (1 * v / (1 * 1)))
    let Sol : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun φ φ' =>
      ContDiffOn ℝ 2 φ (Ici 0) ∧
        (∀ x ≥ 0, HasDerivWithinAt φ (φ' x) (Ici 0) x) ∧
        (∀ x ≥ 0, HasDerivWithinAt φ' (φ x / D ^ 2) (Ici 0) x)
    let Bounded : (ℝ → ℝ) → Prop := fun φ => ∃ M : ℝ, ∀ x ≥ 0, |φ x| ≤ M
    let profile : ℝ → ℝ → ℝ → ℝ := fun A B x =>
      A * Real.exp (-x / D) + B * Real.exp (x / D)
    let potential : ℝ → ℝ := fun x => 3 * D / 2 * Real.exp (-x / D)
    let field : ℝ → ℝ := fun x => 3 / 2 * Real.exp (-x / D)
    let BVP : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun φ φ' =>
      Sol φ φ' ∧ Bounded φ ∧ -φ' 0 = 3 / 2
    (0 < D ∧ D ^ 2 = 2 * 1 * 1 / (2 * 1 * 1 ^ 2)) ∧
    (∀ v : ℝ, rhs v = 2 * 1 * 1 / 2 * Real.sinh (1 * v / (1 * 1))) ∧
    ((fun v : ℝ => rhs v - v / D ^ 2) =O[𝓝 0] fun v : ℝ => v ^ 3) ∧
    (∀ φ : ℝ → ℝ, (∃ φ', Sol φ φ') ↔ ∃ A B : ℝ, EqOn φ (profile A B) (Ici 0)) ∧
    (∀ A B : ℝ, Bounded (profile A B) ↔ B = 0) ∧
    BVP potential (fun x => -field x) ∧
    (∀ φ φ' : ℝ → ℝ, BVP φ φ' →
      EqOn φ potential (Ici 0) ∧ EqOn (fun x => -φ' x) field (Ici 0)) ∧
    Tendsto potential atTop (𝓝 0) ∧ Tendsto field atTop (𝓝 0) :=
  debye_screening (n₀ := 1) (qₑ := 1) (T := 1) (k := 1) (ε := 2) (σ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The screened system at `n₀ = qₑ = T = k = 1`, `ε = 8`, `σ = 3` (Debye length `2`). -/
private theorem instTwo :
    let D := debye (1 : ℝ) 8 1 1 1
    let rhs : ℝ → ℝ := fun v =>
      -(1 * 1 / 8) * (Real.exp (-1 * v / (1 * 1)) - Real.exp (1 * v / (1 * 1)))
    let Sol : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun φ φ' =>
      ContDiffOn ℝ 2 φ (Ici 0) ∧
        (∀ x ≥ 0, HasDerivWithinAt φ (φ' x) (Ici 0) x) ∧
        (∀ x ≥ 0, HasDerivWithinAt φ' (φ x / D ^ 2) (Ici 0) x)
    let Bounded : (ℝ → ℝ) → Prop := fun φ => ∃ M : ℝ, ∀ x ≥ 0, |φ x| ≤ M
    let profile : ℝ → ℝ → ℝ → ℝ := fun A B x =>
      A * Real.exp (-x / D) + B * Real.exp (x / D)
    let potential : ℝ → ℝ := fun x => 3 * D / 8 * Real.exp (-x / D)
    let field : ℝ → ℝ := fun x => 3 / 8 * Real.exp (-x / D)
    let BVP : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun φ φ' =>
      Sol φ φ' ∧ Bounded φ ∧ -φ' 0 = 3 / 8
    (0 < D ∧ D ^ 2 = 8 * 1 * 1 / (2 * 1 * 1 ^ 2)) ∧
    (∀ v : ℝ, rhs v = 2 * 1 * 1 / 8 * Real.sinh (1 * v / (1 * 1))) ∧
    ((fun v : ℝ => rhs v - v / D ^ 2) =O[𝓝 0] fun v : ℝ => v ^ 3) ∧
    (∀ φ : ℝ → ℝ, (∃ φ', Sol φ φ') ↔ ∃ A B : ℝ, EqOn φ (profile A B) (Ici 0)) ∧
    (∀ A B : ℝ, Bounded (profile A B) ↔ B = 0) ∧
    BVP potential (fun x => -field x) ∧
    (∀ φ φ' : ℝ → ℝ, BVP φ φ' →
      EqOn φ potential (Ici 0) ∧ EqOn (fun x => -φ' x) field (Ici 0)) ∧
    Tendsto potential atTop (𝓝 0) ∧ Tendsto field atTop (𝓝 0) :=
  debye_screening (n₀ := 1) (qₑ := 1) (T := 1) (k := 1) (ε := 8) (σ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- At unit parameters with `ε = 2`, the Debye length is `1`. -/
private theorem debye_unit : debye 1 2 1 1 1 = 1 := by
  unfold debye
  norm_num [Real.sqrt_one]

/-- At unit parameters with `ε = 8`, the Debye length is `2`. -/
private theorem debye_two : debye 1 8 1 1 1 = 2 := by
  unfold debye
  have h4 : (8 * 1 * 1 : ℝ) / (2 * 1 ^ 2 * 1) = 4 := by norm_num
  rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Non-degenerate profile with both coefficients nonzero. -/
private noncomputable def prof23 : ℝ → ℝ := fun x =>
  2 * Real.exp (-x / debye 1 2 1 1 1) + 3 * Real.exp (x / debye 1 2 1 1 1)

/-- Bounded profile: nonzero decaying coefficient, zero growing coefficient. -/
private noncomputable def prof50 : ℝ → ℝ := fun x =>
  5 * Real.exp (-x / debye 1 2 1 1 1) + 0 * Real.exp (x / debye 1 2 1 1 1)

/-- Unbounded profile: nonzero growing coefficient. -/
private noncomputable def prof57 : ℝ → ℝ := fun x =>
  5 * Real.exp (-x / debye 1 2 1 1 1) + 7 * Real.exp (x / debye 1 2 1 1 1)

/-- Screened potential at `σ = 3`, `ε = 8` (Debye length `2`). -/
private noncomputable def pot8 : ℝ → ℝ := fun x =>
  3 * debye 1 8 1 1 1 / 8 * Real.exp (-x / debye 1 8 1 1 1)

/-- Screened field at `σ = 3`, `ε = 8` (Debye length `2`). -/
private noncomputable def fld8 : ℝ → ℝ := fun x =>
  3 / 8 * Real.exp (-x / debye 1 8 1 1 1)

-- The Debye length is `1` and satisfies the stated square formula.
example : debye 1 2 1 1 1 = 1 ∧
    (debye 1 2 1 1 1) ^ 2 = 2 * 1 * 1 / (2 * 1 * 1 ^ 2) :=
  ⟨debye_unit, inst.1.2⟩

-- The nonlinear right-hand side agrees up to sign at `±1`.
example : (-(1 * 1 / 2) * (Real.exp (-1 * -1 / (1 * 1)) - Real.exp (1 * -1 / (1 * 1))))
    = -(-(1 * 1 / 2) * (Real.exp (-1 * 1 / (1 * 1)) - Real.exp (1 * 1 / (1 * 1)))) := by
  have e1 : (-(1 * 1 / 2) * (Real.exp (-1 * -1 / (1 * 1)) - Real.exp (1 * -1 / (1 * 1))))
      = 2 * 1 * 1 / 2 * Real.sinh (1 * -1 / (1 * 1)) := inst.2.1 (-1)
  have e2 : (-(1 * 1 / 2) * (Real.exp (-1 * 1 / (1 * 1)) - Real.exp (1 * 1 / (1 * 1))))
      = 2 * 1 * 1 / 2 * Real.sinh (1 * 1 / (1 * 1)) := inst.2.1 1
  have harg : (1 : ℝ) * -1 / (1 * 1) = -(1 * 1 / (1 * 1)) := by ring
  rw [e1, e2, harg, Real.sinh_neg]
  ring

-- Every profile satisfies the linearized equation, including with both terms present.
example : ∃ φ' : ℝ → ℝ, ContDiffOn ℝ 2 prof23 (Ici 0) ∧
    (∀ x ≥ 0, HasDerivWithinAt prof23 (φ' x) (Ici 0) x) ∧
    (∀ x ≥ 0, HasDerivWithinAt φ' (prof23 x / (debye 1 2 1 1 1) ^ 2) (Ici 0) x) :=
  (inst.2.2.2.1 prof23).mpr ⟨2, 3, fun _ _ => rfl⟩

-- Every abstract solution of the linearized equation is a profile on the half-line.
example (φ φ' : ℝ → ℝ)
    (hC : ContDiffOn ℝ 2 φ (Ici 0))
    (h1 : ∀ x ≥ 0, HasDerivWithinAt φ (φ' x) (Ici 0) x)
    (h2 : ∀ x ≥ 0, HasDerivWithinAt φ' (φ x / (debye 1 2 1 1 1) ^ 2) (Ici 0) x) :
    ∃ A B : ℝ, EqOn φ
      (fun x => A * Real.exp (-x / debye 1 2 1 1 1) + B * Real.exp (x / debye 1 2 1 1 1))
      (Ici 0) :=
  (inst.2.2.2.1 φ).mp ⟨φ', hC, h1, h2⟩

-- With zero growing coefficient and nonzero decaying coefficient, the profile is bounded.
example : (∃ M : ℝ, ∀ x ≥ 0, |prof50 x| ≤ M) :=
  (inst.2.2.2.2.1 5 0).mpr rfl

-- With nonzero growing coefficient, the profile is unbounded.
example : ¬(∃ M : ℝ, ∀ x ≥ 0, |prof57 x| ≤ M) := by
  intro hB
  have hB' : ∃ M : ℝ, ∀ x ≥ 0, |prof57 x| ≤ M := hB
  have h7 := (inst.2.2.2.2.1 5 7).mp hB'
  norm_num at h7

-- Any solution of the boundary value problem agrees with the screened potential at the plane.
example (φ φ' : ℝ → ℝ)
    (hC : ContDiffOn ℝ 2 φ (Ici 0))
    (h1 : ∀ x ≥ 0, HasDerivWithinAt φ (φ' x) (Ici 0) x)
    (h2 : ∀ x ≥ 0, HasDerivWithinAt φ' (φ x / (debye 1 2 1 1 1) ^ 2) (Ici 0) x)
    (hBd : ∃ M : ℝ, ∀ x ≥ 0, |φ x| ≤ M)
    (hbc : -φ' 0 = 3 / 2) :
    φ 0 = 3 / 2 := by
  have hU := inst.2.2.2.2.2.2.1 φ φ' ⟨⟨hC, h1, h2⟩, hBd, hbc⟩
  have hmem : (0 : ℝ) ∈ Ici 0 := by norm_num
  have hEq0 := hU.1 hmem
  calc φ 0 = 3 * debye 1 2 1 1 1 / 2 * Real.exp (-0 / debye 1 2 1 1 1) := hEq0
    _ = 3 / 2 := by rw [debye_unit]; norm_num [Real.exp_zero]

-- At `D = 2`, the screened potential solves the boundary value problem: its derivative at `2` is
-- the negated screened field, it is bounded, and it meets Gauss's boundary condition.
example : HasDerivWithinAt pot8 (-fld8 2) (Ici 0) 2 ∧ (∃ M : ℝ, ∀ x ≥ 0, |pot8 x| ≤ M) ∧
    -(-fld8 0) = 3 / 8 :=
  ⟨instTwo.2.2.2.2.2.1.1.2.1 2 (by norm_num), instTwo.2.2.2.2.2.1.2.1,
    instTwo.2.2.2.2.2.1.2.2⟩

-- At `D = 2`, uniqueness gives the amplitude and the decay of both potential and field.
example (φ φ' : ℝ → ℝ)
    (hC : ContDiffOn ℝ 2 φ (Ici 0))
    (h1 : ∀ x ≥ 0, HasDerivWithinAt φ (φ' x) (Ici 0) x)
    (h2 : ∀ x ≥ 0, HasDerivWithinAt φ' (φ x / (debye 1 8 1 1 1) ^ 2) (Ici 0) x)
    (hBd : ∃ M : ℝ, ∀ x ≥ 0, |φ x| ≤ M)
    (hbc : -φ' 0 = 3 / 8) :
    φ 0 = 3 / 4 ∧ φ 2 = 3 / 4 * Real.exp (-1) ∧
      -φ' 2 = 3 / 8 * Real.exp (-1) := by
  have hU := instTwo.2.2.2.2.2.2.1 φ φ' ⟨⟨hC, h1, h2⟩, hBd, hbc⟩
  have hpot0 := hU.1 (show (0 : ℝ) ∈ Ici 0 from by norm_num)
  have hpot2 := hU.1 (show (2 : ℝ) ∈ Ici 0 from by norm_num)
  have hfld2 := hU.2 (show (2 : ℝ) ∈ Ici 0 from by norm_num)
  norm_num [debye_two, Real.exp_zero] at hpot0 hpot2 hfld2
  exact ⟨hpot0, hpot2, hfld2⟩

-- At `D = 2` the distinct potential and field decay jointly: their difference tends to zero.
example : Tendsto (fun x => pot8 x - fld8 x) atTop (𝓝 0) := by
  have h8 : Tendsto pot8 atTop (𝓝 0) := instTwo.2.2.2.2.2.2.2.1
  have h9 : Tendsto fld8 atTop (𝓝 0) := instTwo.2.2.2.2.2.2.2.2
  have h := h8.sub h9
  simpa using h

-- The cubic remainder is little-o of the identity: `v / D²` is the linearization.
example : (fun v : ℝ => (-(1 * 1 / 2) * (Real.exp (-1 * v / (1 * 1)) -
    Real.exp (1 * v / (1 * 1)))) - v) =o[𝓝 0] fun v : ℝ => v := by
  have hD2 : (debye (1 : ℝ) 2 1 1 1) ^ 2 = 1 := by rw [debye_unit]; norm_num
  have hO := inst.2.2.1
  simp only [hD2, div_one] at hO
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 3))

end DomainsTest.Physics.DebyeScreening
