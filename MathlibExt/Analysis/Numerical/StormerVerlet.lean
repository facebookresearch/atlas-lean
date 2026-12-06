/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Störmer–Verlet method

For the second-order equation `q'' = f q`, the explicit Störmer–Verlet step updates
velocity by a half kick, position by a drift, and velocity by a second half kick at the
new position. Combining the half kicks at a common position gives staggered leapfrog.
The positions of consecutive steps satisfy the two-step Störmer recurrence without any
restriction on the real step size. An invertible mass matrix changes the velocity version
into the corresponding momentum version for a supplied potential gradient.

## References

* C. Størmer, *Sur les trajectoires des corpuscules électrisés dans l'espace sous l'action du
  magnétisme terrestre avec application aux aurores boréales*, Archives des sciences physiques
  et naturelles 24 (1907).
* L. Verlet, *Computer "Experiments" on Classical Fluids. I. Thermodynamical Properties of
  Lennard-Jones Molecules*, Phys. Rev. 159 (1967), 98–103.
  <https://doi.org/10.1103/PhysRev.159.98>
* E. Hairer, C. Lubich, and G. Wanner, *Geometric numerical integration illustrated by the
  Störmer–Verlet method*, Acta Numerica 12 (2003), 399–450, §§1.1–1.2 and §2.2, for the
  velocity, staggered and momentum formulations. <https://hal.science/hal-04957214>
-/

@[expose] public section

open scoped Matrix

namespace MathlibExt.Analysis.Numerical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Velocity at the half step.** At position `q` and velocity `v`, the half kick is
`v + (h / 2) • f q`, where `f` is the acceleration and `h` the real step size. -/
noncomputable def verletHalfVelocity (f : E → E) (h : ℝ) (q v : E) : E :=
  v + (h / 2) • f q

/-- **Velocity Störmer–Verlet step.** In a real vector space, put
`vHalf = v + (h / 2) • f q` and `qNext = q + h • vHalf`. The step sends `(q, v)` to
`(qNext, vHalf + (h / 2) • f qNext)`. The acceleration `f` need not be linear,
and the real step `h` can be zero. -/
noncomputable def stormerVerlet (f : E → E) (h : ℝ) (z : E × E) : E × E :=
  let vHalf := verletHalfVelocity f h z.1 z.2
  let qNext := z.1 + h • vHalf
  (qNext, verletHalfVelocity f h qNext vHalf)

/-- **Staggered leapfrog step.** At position `q`, the incoming half-step velocity `w`
becomes `wNext = w + h • f q` after a full kick. The step returns
`(q + h • wNext, wNext)`, the next position and outgoing half-step velocity. -/
def staggeredLeapfrog (f : E → E) (h : ℝ) (z : E × E) : E × E :=
  let vHalf := z.2 + h • f z.1
  (z.1 + h • vHalf, vHalf)

private theorem two_half_kicks (f : E → E) (h : ℝ) (q v : E) :
    verletHalfVelocity f h q (verletHalfVelocity f h q v) = v + h • f q := by
  rw [verletHalfVelocity, verletHalfVelocity, add_assoc, ← add_smul,
    show h / 2 + h / 2 = h by ring]

/-- **Staggered form of consecutive Verlet steps.** If `z₁` is the ordinary Verlet
successor of `z`, then taking the incoming half-step velocity from the step out of `z`
and applying a staggered leapfrog step at `z₁.1` yields the next position and the next
half-step velocity. This joins the two half kicks at `z₁.1` into one full kick. -/
theorem staggeredLeapfrog_eq_stormerVerlet (f : E → E) (h : ℝ) (z : E × E) :
    let z₁ := stormerVerlet f h z
    staggeredLeapfrog f h (z₁.1, verletHalfVelocity f h z.1 z.2) =
      ((stormerVerlet f h z₁).1, verletHalfVelocity f h z₁.1 z₁.2) := by
  let v := verletHalfVelocity f h z.1 z.2
  let q := z.1 + h • v
  change (q + h • (v + h • f q), v + h • f q) =
    (q + h • verletHalfVelocity f h q (verletHalfVelocity f h q v),
      verletHalfVelocity f h q (verletHalfVelocity f h q v))
  rw [two_half_kicks]

/-- **Position recurrence for two consecutive Verlet steps.** For the ordinary Verlet
successors `z₁` and `z₂`, the positions satisfy `q₂ - 2 • q₁ + q₀ = h² • f q₁`.
No division by `h` is used in eliminating the velocities. -/
theorem stormerVerlet_position_recurrence (f : E → E) (h : ℝ) (z : E × E) :
    let z₁ := stormerVerlet f h z
    let z₂ := stormerVerlet f h z₁
    z₂.1 - (2 : ℝ) • z₁.1 + z.1 = h ^ 2 • f z₁.1 := by
  let v := verletHalfVelocity f h z.1 z.2
  let q := z.1 + h • v
  change (q + h • verletHalfVelocity f h q (verletHalfVelocity f h q v)) -
    (2 : ℝ) • q + z.1 = h ^ 2 • f q
  rw [two_half_kicks, smul_add, smul_smul, sq, two_smul]
  dsimp only [q]
  abel

/-- **Störmer recurrence along a numerical trajectory.** If each state is the ordinary
Verlet successor of the previous state and `q n` is its position, then
`q (n + 2) - (2 : ℝ) • q (n + 1) + q n = h ^ 2 • f (q (n + 1))` for every `n : ℕ`. -/
theorem stormerVerlet_trajectory_position_recurrence (f : E → E) (h : ℝ)
    (z : ℕ → E × E) (hz : ∀ n, z (n + 1) = stormerVerlet f h (z n)) (n : ℕ) :
    (z (n + 2)).1 - (2 : ℝ) • (z (n + 1)).1 + (z n).1 =
      h ^ 2 • f (z (n + 1)).1 := by
  rw [show n + 2 = (n + 1) + 1 by rfl, hz (n + 1), hz n]
  exact stormerVerlet_position_recurrence f h (z n)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Momentum Störmer–Verlet step.** For a mass matrix `M`, use the force `-gradU`:
apply a half kick in momentum, drift by `h • (M⁻¹ *ᵥ pHalf)`, and apply a half kick at
the new position. The map `gradU` can be arbitrary; in the Hamiltonian application it
is the gradient of the potential. For invertible `M`, `M⁻¹ *ᵥ pHalf` is the unique velocity
`v` satisfying `M *ᵥ v = pHalf`. For singular `M`, Mathlib's inverse is zero, so the step
is `(q, p - h • gradU q)`: no drift and one full kick. -/
noncomputable def stormerVerletMomentum (M : Matrix ι ι ℝ) (gradU : (ι → ℝ) → (ι → ℝ))
    (h : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  let pHalf := z.2 - (h / 2) • gradU z.1
  let qNext := z.1 + h • (M⁻¹ *ᵥ pHalf)
  (qNext, pHalf - (h / 2) • gradU qNext)

/-- **Momentum step with a singular mass.** With the totalized inverse, the drift
is zero and the two half kicks at the same position give a single full kick. -/
theorem stormerVerletMomentum_of_not_isUnit_det (M : Matrix ι ι ℝ) (hM : ¬IsUnit M.det)
    (gradU : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (q p : ι → ℝ) :
    stormerVerletMomentum M gradU h (q, p) = (q, p - h • gradU q) := by
  simp only [stormerVerletMomentum, Matrix.nonsing_inv_apply_not_isUnit M hM,
    Matrix.zero_mulVec, smul_zero, add_zero, sub_sub, ← add_smul, add_halves]

/-- **Change from velocity to momentum.** For an invertible real mass matrix `M`, the
momentum step at `(q, M *ᵥ v)` agrees with the velocity step for acceleration
`q ↦ -(M⁻¹ *ᵥ gradU q)`, with its output velocity multiplied by `M`. -/
theorem stormerVerletMomentum_eq (M : Matrix ι ι ℝ) (hM : IsUnit M.det)
    (gradU : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (q v : ι → ℝ) :
    let z := stormerVerlet (fun x ↦ -(M⁻¹ *ᵥ gradU x)) h (q, v)
    stormerVerletMomentum M gradU h (q, M *ᵥ v) = (z.1, M *ᵥ z.2) := by
  let f := fun x ↦ -(M⁻¹ *ᵥ gradU x)
  let vHalf := verletHalfVelocity f h q v
  let pHalf := M *ᵥ v - (h / 2) • gradU q
  have hm (x : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  have hv (a : ι → ℝ) : M⁻¹ *ᵥ (M *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have hkick (x a : ι → ℝ) :
      M *ᵥ verletHalfVelocity f h x a = M *ᵥ a - (h / 2) • gradU x := by
    simp only [verletHalfVelocity, f, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg,
      hm, smul_neg, sub_eq_add_neg]
  have hhalf : M *ᵥ vHalf = pHalf := hkick q v
  have hstep : M⁻¹ *ᵥ pHalf = vHalf := by rw [← hhalf, hv]
  change (q + h • (M⁻¹ *ᵥ pHalf), pHalf - (h / 2) • gradU (q + h • (M⁻¹ *ᵥ pHalf))) =
    (q + h • vHalf, M *ᵥ verletHalfVelocity f h (q + h • vHalf) vHalf)
  rw [hstep, hkick, hhalf]

/-- **Momentum change for a positive definite mass matrix.** Positive definiteness of
`M` suffices for the velocity-to-momentum identity for the separable Hamiltonian step
with supplied potential gradient `gradU`. -/
theorem stormerVerletMomentum_eq_of_posDef (M : Matrix ι ι ℝ) (hM : M.PosDef)
    (gradU : (ι → ℝ) → (ι → ℝ)) (h : ℝ) (q v : ι → ℝ) :
    let z := stormerVerlet (fun x ↦ -(M⁻¹ *ᵥ gradU x)) h (q, v)
    stormerVerletMomentum M gradU h (q, M *ᵥ v) = (z.1, M *ᵥ z.2) :=
  stormerVerletMomentum_eq M (M.isUnit_iff_isUnit_det.mp hM.isUnit) gradU h q v

end MathlibExt.Analysis.Numerical
