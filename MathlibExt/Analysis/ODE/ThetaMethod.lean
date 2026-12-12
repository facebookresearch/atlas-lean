/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Inv

/-!
# The θ-method for ordinary differential equations

`IsThetaMethodRun` describes the classical scalar method on a forward uniform mesh, with
`θ ∈ [0, 1]` and a prescribed initial state. It uses the more general algebraic relation
`IsThetaStep` at each consecutive pair of states. The cases `θ = 0`, `θ = 1` and `θ = 1/2`
give explicit Euler, implicit Euler and the trapezium rule. Neither predicate asserts that
an implicit equation has a solution or that its solution is unique.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, Mathematical Institute,
  University of Oxford, 2 March 2022, §2.1, equations (14)–(17) and the remarks following (17).
  <https://people.maths.ox.ac.uk/suli/nsodes.pdf>.
-/

@[expose] public section

namespace MetaMathlibExt.ODE

section Module

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- For an additive commutative monoid `E` with an ℝ-module structure and a field
`f : ℝ → E → E`, this relates `y` at time `t` to `yNext` at time `t + h`. The relation
allows any `θ` and `h`, without the classical bounds on `θ` or a forward mesh. It requires
`yNext = y + h • ((1 - θ) • f t y + θ • f (t + h) yNext)`.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, (16)
for the scalar recurrence; the real-module relation with arbitrary `θ` and `h` is defined here. -/
def IsThetaStep (f : ℝ → E → E) (θ t h : ℝ) (y yNext : E) : Prop :=
  yNext = y + h • ((1 - θ) • f t y + θ • f (t + h) yNext)

/-- For an additive commutative monoid `E` with an ℝ-module structure and a field
`f : ℝ → E → E`, the θ-step at `θ = 0` is the explicit Euler update. This is an algebraic
identity for any step size `h`, not a requirement that the step lie on a forward mesh.

Source: Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, for the scalar
Euler special case. The real-module equivalence is derived here. -/
lemma isThetaStep_zero_iff {f : ℝ → E → E} {t h : ℝ} {y yNext : E} :
    IsThetaStep f 0 t h y yNext ↔ yNext = y + h • f t y := by
  simp [IsThetaStep]

/-- For an additive commutative monoid `E` with an ℝ-module structure and a field
`f : ℝ → E → E`, the θ-step at `θ = 1` is the implicit Euler update, using the field at
the next time and state. The identity allows any step size `h` and asserts no solvability.

Source: Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, for the scalar
implicit Euler special case. The real-module equivalence is derived here. -/
lemma isThetaStep_one_iff {f : ℝ → E → E} {t h : ℝ} {y yNext : E} :
    IsThetaStep f 1 t h y yNext ↔ yNext = y + h • f (t + h) yNext := by
  simp [IsThetaStep]

/-- For an additive commutative monoid `E` with an ℝ-module structure and a field
`f : ℝ → E → E`, the θ-step at `θ = 1/2` is the trapezium rule, with equal weights at
the two endpoints. The identity places no forward-mesh restriction on the step size `h`.

Source: Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, for the scalar
trapezium special case. The real-module equivalence is derived here. -/
lemma isThetaStep_half_iff {f : ℝ → E → E} {t h : ℝ} {y yNext : E} :
    IsThetaStep f (1 / 2) t h y yNext ↔
      yNext = y + (h / 2) • (f t y + f (t + h) yNext) := by
  rw [IsThetaStep, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add, smul_smul, mul_one_div]

/-- For an additive commutative monoid `E` with an ℝ-module structure and a field `f : ℝ → E → E`,
the initialized θ-steps on a uniform grid are equivalent to the recurrence
`u (n + 1) = u n + h ((1 - θ) f(tₙ, u n) + θ f(tₙ₊₁, u (n + 1)))` for `n < N` at mesh times
`tₙ = t₀ + n * h` and `tₙ₊₁ = t₀ + (n + 1) * h`, with `h = (tEnd - t₀) / N`. Both sides prescribe
`u 0 = y₀` and a condition for each `n : Fin N`. Unlike the classical method, the equivalence does
not require `θ ∈ [0, 1]`, `t₀ < tEnd` or `0 < N`; when `N = 0` there are no steps.

Source: Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, (16),
for the scalar recurrence. The real-module equivalence, including `N = 0`, is derived here. -/
lemma thetaMethod_uniformGrid_iff (f : ℝ → E → E) (θ t₀ tEnd : ℝ) (N : ℕ)
    (y₀ : E) (u : Fin (N + 1) → E) :
    let h := (tEnd - t₀) / (N : ℝ)
    let t : Fin (N + 1) → ℝ := fun n ↦ t₀ + (n.val : ℝ) * h
    (u 0 = y₀ ∧ ∀ n : Fin N, IsThetaStep f θ (t n.castSucc) h (u n.castSucc) (u n.succ)) ↔
      u 0 = y₀ ∧ ∀ n : Fin N, u n.succ = u n.castSucc + h •
        ((1 - θ) • f (t n.castSucc) (u n.castSucc) + θ • f (t n.succ) (u n.succ)) := by
  intro h t
  have ht (n : Fin N) : t n.castSucc + h = t n.succ := by
    simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_assoc]
  simp only [IsThetaStep, ht]

end Module

/-- A sequence `u : Fin (N + 1) → ℝ` is a classical scalar θ-method run for the field
`f : ℝ → ℝ → ℝ` exactly when `0 ≤ θ ≤ 1`, `t₀ < tEnd`, `0 < N`, `u 0 = y₀`, and for every
`n : Fin N` the consecutive states satisfy `IsThetaStep` at time `t₀ + n * h` with step `h`,
where `h = (tEnd - t₀) / N`. This specifies which sequences are runs without asserting
existence or uniqueness.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*, §2.1, (16)
and the prescribed initial value; the finite-state encoding is defined here. -/
def IsThetaMethodRun (f : ℝ → ℝ → ℝ) (θ t₀ tEnd : ℝ) (N : ℕ) (y₀ : ℝ)
    (u : Fin (N + 1) → ℝ) : Prop :=
  0 ≤ θ ∧ θ ≤ 1 ∧ t₀ < tEnd ∧ 0 < N ∧ u 0 = y₀ ∧
    let h := (tEnd - t₀) / (N : ℝ)
    ∀ n : Fin N, IsThetaStep f θ (t₀ + (n.val : ℝ) * h) h (u n.castSucc) (u n.succ)

end MetaMathlibExt.ODE
