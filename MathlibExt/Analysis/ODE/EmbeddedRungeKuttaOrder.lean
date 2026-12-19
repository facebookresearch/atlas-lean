/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.EmbeddedRungeKutta
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Orders of embedded Runge–Kutta pairs

`MathlibExt.Analysis.ODE.EmbeddedRungeKutta` defines embedded pairs, their shared-stage
candidates, the error estimate, its defect bounds against a supplied reference value
(`EmbeddedPair.HasLocalOrdersAt`), the step-size predictions and the adaptive trial. This file
adds the orders of a pair in their usual meaning, for all smooth vector fields, and connects
them to that reference interface.

## Main definitions

* `HasLocalOrder rk p`: the local error of `rk` is `O(h^(p+1))` along solutions of smooth
  vector fields on finite-dimensional real normed spaces.
* `IsEmbeddedPair P p`: the lower and higher methods of `P` have orders `p` and `p + 1`.

## Main results

* `HasLocalOrder.mono`: an order is also every smaller order.
* `IsEmbeddedPair.hasLocalOrdersAt`: along a solution, an embedded pair of orders `p` and
  `p + 1` has the local orders of `EmbeddedPair.HasLocalOrdersAt` against the exact values.
* `IsEmbeddedPair.errorEstimate_isBigO` and `IsEmbeddedPair.errorEstimate_sub_defect_isBigO`:
  along a solution, the error estimate is `O(h^(p+1))` and differs from the norm of the local
  error of the lower method by `O(h^(p+2))`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.ODE.RungeKutta

open Filter Topology Asymptotics
open scoped ContDiff

/-- **Local order of an explicit Runge–Kutta method.** An explicit Runge–Kutta method has order
$p$ when its local error is $O(h^{p+1})$ for smooth vector fields: for every finite-dimensional
real normed space $E$, every smooth vector field $f : \mathbb{R} \times E \to E$, every
$y : \mathbb{R} \to E$ that solves $y' = f(t, y)$ on a neighbourhood of a time $t$, and step
sizes $h \to 0$, the exact value $y(t + h)$ differs from one step of size $h$ from $y(t)$ at
time $t$ by $O(h^{p+1})$.

Source: T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition,
https://fncbook.com/adaptive-rk, Section 6.5.1 (the behaviour of the local truncation error
as $h \to 0$). -/
def HasLocalOrder {s : ℕ} (rk : ExplicitRK s) (p : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : ℝ → E → E), ContDiff ℝ ∞ (Function.uncurry f) →
    ∀ (y : ℝ → E) (t : ℝ), (∀ᶠ τ in 𝓝 t, HasDerivAt y (f τ (y τ)) τ) →
      (fun h : ℝ => y (t + h) - rkStep rk f t (y t) h) =O[𝓝 0] fun h : ℝ => h ^ (p + 1)

/-- **Lower orders.** A method of order $p$ also has every order $q \le p$, since
$h^{p+1} = O(h^{q+1})$ as $h \to 0$.

Source: derived here. -/
theorem HasLocalOrder.mono {s : ℕ} {rk : ExplicitRK s} {p q : ℕ} (h : HasLocalOrder rk p)
    (hqp : q ≤ p) : HasLocalOrder rk q := by
  intro E _ _ _ f hf y t hy
  refine (h E f hf y t hy).trans ?_
  rcases hqp.lt_or_eq with hlt | heq
  · exact (isLittleO_pow_pow (Nat.succ_lt_succ hlt)).isBigO
  · rw [heq]; exact isBigO_refl _ _

/-- **Embedded pair of orders $p$ and $p + 1$.** An embedded Runge–Kutta pair of orders $p$ and
$p + 1$ consists of one strictly lower-triangular matrix $A$ and nodes $c$ shared by two
explicit Runge–Kutta methods with weights $b$ and $\tilde b$, of orders $p$ and $p + 1$
respectively, order having its usual meaning, a local error $O(h^{p+1})$ for smooth vector
fields (`HasLocalOrder`). In Lean the pair is an `EmbeddedPair`, whose `lower` method carries
$A$ and $b$ and whose `higher` method uses $A$ with the weights $\tilde b$.

Source: T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition,
https://fncbook.com/adaptive-rk, Sections 6.5.1–6.5.2. -/
def IsEmbeddedPair {s : ℕ} (P : EmbeddedPair s) (p : ℕ) : Prop :=
  HasLocalOrder P.lower p ∧ HasLocalOrder P.higher (p + 1)

namespace IsEmbeddedPair

variable {s : ℕ} {P : EmbeddedPair s} {p : ℕ} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : ℝ → E → E} {y : ℝ → E} {t : ℝ}

/-- **Local orders along a solution.** If $P$ is an embedded pair of orders $p$ and $p + 1$,
$f$ is a smooth vector field on a finite-dimensional real normed space and $y$ solves
$y' = f(t, y)$ near $t$, then from $y(t)$ the lower candidate has local error $O(h^{p+1})$ and
the higher candidate local error $O(h^{p+2})$ against the exact values $y(t + h)$, as positive
steps $h$ tend to $0$ (`EmbeddedPair.HasLocalOrdersAt`).

Source: derived here. -/
theorem hasLocalOrdersAt (hP : IsEmbeddedPair P p) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hy : ∀ᶠ τ in 𝓝 t, HasDerivAt y (f τ (y τ)) τ) :
    P.HasLocalOrdersAt f t (y t) p fun δ => y (t + δ) := by
  simp only [EmbeddedPair.HasLocalOrdersAt, EmbeddedPair.candidates_eq_steps]
  refine ⟨(hP.1 E f hf y t hy).mono nhdsWithin_le_nhds, ?_⟩
  have h := (hP.2 E f hf y t hy).neg_left.mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simpa only [neg_sub] using h

/-- **The error estimate along a solution.** For an embedded pair of orders $p$ and $p + 1$, a
smooth vector field on a finite-dimensional real normed space and a solution $y$ near $t$, the
error estimate $E(h)$ from $y(t)$ is $O(h^{p+1})$ as positive steps $h$ tend to $0$.

Source: derived here. -/
theorem errorEstimate_isBigO (hP : IsEmbeddedPair P p) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hy : ∀ᶠ τ in 𝓝 t, HasDerivAt y (f τ (y τ)) τ) :
    (fun δ => P.errorEstimate f t (y t) δ) =O[𝓝[>] 0] fun δ => δ ^ (p + 1) :=
  P.errorEstimate_isBigO f t (y t) p _ (hP.hasLocalOrdersAt hf hy)

/-- **The error estimate estimates the local error of the order-$p$ method.** For an embedded
pair of orders $p$ and $p + 1$, a smooth vector field on a finite-dimensional real normed space
and a solution $y$ near $t$, the error estimate $E(h)$ from $y(t)$ differs from the norm
$\lVert y(t + h) - u_{i+1} \rVert$ of the local error of the lower candidate by $O(h^{p+2})$ as
positive steps $h$ tend to $0$.

Source: derived here, for T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical
Computation*, online edition, https://fncbook.com/adaptive-rk, Section 6.5.1, (6.5.1). -/
theorem errorEstimate_sub_defect_isBigO (hP : IsEmbeddedPair P p)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hy : ∀ᶠ τ in 𝓝 t, HasDerivAt y (f τ (y τ)) τ) :
    (fun δ => P.errorEstimate f t (y t) δ - ‖y (t + δ) - (P.candidates f t (y t) δ).1‖)
      =O[𝓝[>] 0] fun δ => δ ^ (p + 2) :=
  P.errorEstimate_sub_defect_isBigO f t (y t) p _ (hP.hasLocalOrdersAt hf hy)

end IsEmbeddedPair

end MathlibExt.Analysis.ODE.RungeKutta
