/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Interval.Set.OrdConnected

/-! # Probability current and continuity in an electromagnetic field -/

open scoped BigOperators

namespace WantedExt.Physics

namespace ProbabilityCurrentContinuity

/-- **Time derivative at fixed position.**
At $(t,x)$ this is the derivative of $s\mapsto f(s,x)$ at $s=t$, or zero if that derivative
does not exist. -/
public noncomputable def timePartial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ × (Fin d → ℝ) → E) (p : ℝ × (Fin d → ℝ)) : E :=
  deriv (fun t => f (t, p.2)) p.1

/-- **Spatial derivative along a coordinate axis at fixed time.**
For the $j$th unit vector $e_j$, this is the derivative of $s\mapsto f(t,x+s e_j)$ at
$s=0$, or zero if that derivative does not exist. -/
public noncomputable def spatialPartial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ × (Fin d → ℝ) → E) (j : Fin d)
    (p : ℝ × (Fin d → ℝ)) : E :=
  lineDeriv ℝ (fun x => f (p.1, x)) p.2 (Pi.single j 1)

/-- **Expanded square of the minimally coupled momentum.**
For a real vector potential $A$ and complex field $\psi$, its value is

$$
-\hbar^2\sum_j\partial_j^2\psi+i\hbar q\sum_j\partial_j(A_j\psi)
+i\hbar q\sum_j A_j\partial_j\psi+q^2(\sum_j A_j^2)\psi.
$$

All terms are evaluated at the same point; a coordinate derivative is zero when undefined. -/
public noncomputable def kineticOperator {d : ℕ} (ℏ q : ℝ)
    (A : ℝ × (Fin d → ℝ) → Fin d → ℝ) (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) : ℂ :=
  -((ℏ : ℂ) ^ 2) * (∑ j, spatialPartial (spatialPartial ψ j) j p) +
    Complex.I * ((ℏ * q : ℝ) : ℂ) *
      (∑ j, spatialPartial (fun r => (A r j : ℂ) * ψ r) j p) +
    Complex.I * ((ℏ * q : ℝ) : ℂ) * (∑ j, (A p j : ℂ) * spatialPartial ψ j p) +
    ((q ^ 2 * (∑ j, A p j ^ 2) : ℝ) : ℂ) * ψ p

/-- **Probability density of a wavefunction.**
At $(t,x)$ the density is $\rho(t,x)=|\psi(t,x)|^2$. -/
public noncomputable def density {d : ℕ} (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) : ℝ :=
  Complex.normSq (ψ p)

/-- **Probability current in kinetic-momentum form.**
The $j$th component at $(t,x)$ is
$J_j=m^{-1}\operatorname{Re}(\overline\psi\,[-i\hbar\partial_j\psi-qA_j\psi])$,
with all fields evaluated at $(t,x)$. The value at $m=0$ is zero. -/
public noncomputable def current {d : ℕ} (m ℏ q : ℝ)
    (A : ℝ × (Fin d → ℝ) → Fin d → ℝ) (ψ : ℝ × (Fin d → ℝ) → ℂ)
    (p : ℝ × (Fin d → ℝ)) (j : Fin d) : ℝ :=
  (starRingEnd ℂ (ψ p) *
    (-Complex.I * (ℏ : ℂ) * spatialPartial ψ j p - ((q * A p j : ℝ) : ℂ) * ψ p)).re / m

end ProbabilityCurrentContinuity

open ProbabilityCurrentContinuity

/-- **Local conservation of probability for a charged Schrödinger field.**
Let $I$ be an open time interval and $U\subseteq\mathbb R^3$ open, and let
$m,\hbar>0$ and $q\in\mathbb R$. On $I\times U$ the real scalar potential $\varphi$ and
real vector potential $A$ are continuous, and all first spatial partials of $A$ are continuous.
The complex field $\psi$ has continuous first time, first spatial and second spatial partials.
Suppose $i\hbar\partial_t\psi=(2m)^{-1}D\cdot D\psi+q\varphi\psi$, where
$D=-i\hbar\nabla-qA$. With $\rho=|\psi|^2$ and the current
$J=m^{-1}\operatorname{Re}(\overline\psi D\psi)$, $\partial_t\rho+\nabla\cdot J=0$ on $I\times U$.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, §§21-1–21-3, equations (21.3), (21.7), (21.11)–(21.12);
§21-2: "Equation (21.11) shows that the probability is conserved locally." This statement
assumes in addition the continuity and differentiability hypotheses on $\varphi$, $A$ and
$\psi$ stated above, which the source leaves implicit. -/
public theorem_wanted probability_current_continuity
    (U : Set (Fin 3 → ℝ)) (hU : IsOpen U) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ)
    (φ : ℝ × (Fin 3 → ℝ) → ℝ) (A : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (ψ : ℝ × (Fin 3 → ℝ) → ℂ)
    (hφ : ContinuousOn φ (I ×ˢ U)) (hA : ContinuousOn A (I ×ˢ U))
    (hASpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => A (p.1, x)) (spatialPartial A j p) p.2 (Pi.single j 1))
    (hASpaceCont : ∀ j, ContinuousOn (spatialPartial A j) (I ×ˢ U))
    (hψTime : ∀ p ∈ I ×ˢ U,
      HasDerivAt (fun t => ψ (t, p.2)) (timePartial ψ p) p.1)
    (hψTimeCont : ContinuousOn (timePartial ψ) (I ×ˢ U))
    (hψSpace : ∀ j p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => ψ (p.1, x)) (spatialPartial ψ j p) p.2 (Pi.single j 1))
    (hψSpaceCont : ∀ j, ContinuousOn (spatialPartial ψ j) (I ×ˢ U))
    (hψSpaceSpace : ∀ j k p, p ∈ I ×ˢ U →
      HasLineDerivAt ℝ (fun x => spatialPartial ψ k (p.1, x))
        (spatialPartial (spatialPartial ψ k) j p) p.2 (Pi.single j 1))
    (hψSpaceSpaceCont : ∀ j k,
      ContinuousOn (spatialPartial (spatialPartial ψ k) j) (I ×ˢ U))
    (hSchrodinger : ∀ p ∈ I ×ˢ U,
      Complex.I * (ℏ : ℂ) * timePartial ψ p =
        kineticOperator ℏ q A ψ p / ((2 * m : ℝ) : ℂ) + ((q * φ p : ℝ) : ℂ) * ψ p) :
    let ρ := density ψ
    let J := current m ℏ q A ψ
    let divJ := fun p => ∑ j, spatialPartial (fun r => J r j) j p
    ∀ p ∈ I ×ˢ U, timePartial ρ p + divJ p = 0

end WantedExt.Physics
