/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The Hall coefficient of the Drude model

## 1. Steady-state transport for a single carrier species

The proof uses the signed carrier charge and the right-handed cross product. The declaration
keeps its original namespace for users of the legacy import.
-/

namespace WantedExt.Physics

open Matrix

-- The original statement assumes a positive mass; the algebra does not use its sign.
set_option linter.unusedVariables false in
/-- Let carriers of charge `q ≠ 0`, mass `m > 0` and number density `n > 0` obey the Drude equation
of motion `m * dv/dt = q * (E + v × B) - (m / τ) * v`, with relaxation time `τ > 0`, in uniform
fields `E : Fin 3 → ℝ` and `B = b * e_z`, `B = ![0, 0, b]`, with current density `j = n * q * v`. In
a steady state, `dv/dt = 0`, so `q * (E + v × B) - (m / τ) * v = 0`. Then
`E = (m / (n * q ^ 2 * τ)) * j - (1 / (n * q)) * (j × B)`. In particular, if `j = j_x * e_x` with
`j_x ≠ 0`, then `E_x = ρ * j_x` with `ρ = m / (n * q ^ 2 * τ)` independent of `b`, `E_z = 0` and
`E_y = j_x * b / (n * q)`, so for `b ≠ 0` the Hall coefficient `R_H = E_y / (j_x * b)` is
`1 / (n * q)`. Hence `R_H` has the sign of `q` and `n = 1 / (|q| * |R_H|)`.

The components are indexed `0, 1, 2` for `x, y, z`.

Sources: TU Delft, *Open Solid State Notes*, chapter "Drude model", section on the Hall effect;
P. Drude, *Zur Elektronentheorie der Metalle*, Annalen der Physik 306 (1900), 566–613, for the
model; P. Drude, *Zur Elektronentheorie der Metalle; II. Teil. Galvanomagnetische und
thermomagnetische Effecte*, Annalen der Physik 308 (1900), 369–402, §2, eq. (18), for the Hall
field. -/
public theorem drude_hall_coefficient {q m n τ b : ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (hn : 0 < n) (hτ : 0 < τ) {E v : Fin 3 → ℝ}
    (hSteady : q • (E + v ⨯₃ ![0, 0, b]) - (m / τ) • v = 0) :
    let j : Fin 3 → ℝ := (n * q) • v
    E = (m / (n * q ^ 2 * τ)) • j - (1 / (n * q)) • (j ⨯₃ ![0, 0, b]) ∧
    ∀ jₓ : ℝ, jₓ ≠ 0 → j = ![jₓ, 0, 0] →
      E 0 = m / (n * q ^ 2 * τ) * jₓ ∧ E 2 = 0 ∧ E 1 = jₓ * b / (n * q) ∧
      (b ≠ 0 → E 1 / (jₓ * b) = 1 / (n * q) ∧ (0 < E 1 / (jₓ * b) ↔ 0 < q) ∧
        n = 1 / (|q| * |E 1 / (jₓ * b)|)) := by
  let B : Fin 3 → ℝ := ![0, 0, b]
  let j : Fin 3 → ℝ := (n * q) • v
  have hCross : j ⨯₃ B = (n * q) • (v ⨯₃ B) := by
    change crossProduct ((n * q) • v) B = _
    rw [map_smul, LinearMap.smul_apply]
  have hE : E = (m / (n * q ^ 2 * τ)) • j - (1 / (n * q)) • (j ⨯₃ B) := by
    funext i
    have hi := congrFun hSteady i
    change (q • (E + v ⨯₃ B)) i - ((m / τ) • v) i = 0 at hi
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
    have hEi : E i = ((m / τ) * v i) / q - (v ⨯₃ B) i := by
      apply eq_sub_of_add_eq
      exact (eq_div_iff hq).2 (by rw [mul_comm]; exact sub_eq_zero.mp hi)
    rw [hCross]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, j]
    rw [hEi]
    field_simp [hq, hn.ne', hτ.ne']
  refine ⟨hE, ?_⟩
  intro jₓ hjₓ hj
  change j = ![jₓ, 0, 0] at hj
  have hCrossX : ![jₓ, 0, 0] ⨯₃ B = ![0, -(jₓ * b), 0] := by
    simp [cross_apply, B]
  rw [hj, hCrossX] at hE
  have hx : E 0 = m / (n * q ^ 2 * τ) * jₓ := by
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hE 0
  have hz : E 2 = 0 := by
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using congrFun hE 2
  have hy : E 1 = jₓ * b / (n * q) := by
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using congrFun hE 1
  refine ⟨hx, hz, hy, ?_⟩
  intro hb
  have hHall : E 1 / (jₓ * b) = 1 / (n * q) := by
    rw [hy]
    field_simp [mul_ne_zero hjₓ hb, mul_ne_zero hn.ne' hq]
  refine ⟨hHall, ?_, ?_⟩
  · rw [hHall, one_div_pos, mul_pos_iff_of_pos_left hn]
  · rw [hHall, abs_div, abs_one, abs_mul, abs_of_pos hn]
    field_simp [abs_ne_zero.mpr hq, hn.ne']

end WantedExt.Physics
