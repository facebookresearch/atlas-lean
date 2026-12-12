/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Dynamics.EquilibriumStability

@[expose] public section

namespace WantedExt.Biology.QuinticHopfWanted

open Filter Topology
open MathlibExt.Dynamics.EquilibriumStability

/-- The quintic radial field $g(r) = -r^5 + \lambda r^3 + \beta r$, with shape parameter
$\lambda$ and bifurcation parameter $\beta$. -/
def radialField (lam β r : ℝ) : ℝ := -r ^ 5 + lam * r ^ 3 + β * r

/-- The derivative $-5r^4 + 3\lambda r^2 + \beta$ of the quintic radial field with respect to
the amplitude $r$. -/
def radialSlope (lam β r : ℝ) : ℝ := -5 * r ^ 4 + 3 * lam * r ^ 2 + β

/-- The candidate squared amplitudes $(\lambda \pm \sqrt{\lambda^2 + 4\beta})/2$, with $+$ for the
outer one; when $\lambda^2 + 4\beta \ge 0$ they are the roots in $r^2$ of
$r^4 - \lambda r^2 - \beta = 0$. The square root of a negative number is taken to be $0$. -/
noncomputable def squaredAmplitude (lam β : ℝ) (outer : Bool) : ℝ :=
  (lam + (if outer then 1 else -1) * Real.sqrt (lam ^ 2 + 4 * β)) / 2

/-- The square root of the outer or inner candidate squared amplitude, the square root of a
negative number being taken to be $0$. -/
noncomputable def amplitude (lam β : ℝ) (outer : Bool) : ℝ :=
  Real.sqrt (squaredAmplitude lam β outer)

/-- A forward solution of $r' = f(r)$: $r'(t) = f(r(t))$ for every $t \ge 0$, with the right
derivative at $t = 0$. -/
def IsForwardSolution (f : ℝ → ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt r (f (r t)) (Set.Ici 0) t

/-- A radial equilibrium that is Lyapunov stable and attracts a relative neighborhood, for
solutions starting at amplitudes $r \ge 0$. -/
def IsAsymptoticallyStable (f : ℝ → ℝ) (a : ℝ) : Prop :=
  f a = 0 ∧ IsLyapunovStable (IsForwardSolution f) a (Set.Ici 0) ∧
    ∃ δ > 0, IsGloballyAttracting (IsForwardSolution f) a {r | 0 ≤ r ∧ |r - a| < δ}

/-- Bistability of the quintic radial field with parameters $\lambda$ and $\beta$: the origin and
some positive equilibrium are both asymptotically stable. -/
def IsBistable (lam β : ℝ) : Prop :=
  IsAsymptoticallyStable (radialField lam β) 0 ∧
    ∃ a > 0, IsAsymptoticallyStable (radialField lam β) a

/-- The planar field $\dot z = ((\beta + \lambda |z|^2 - |z|^4) + i\omega_0) z$ on the complex
plane, with constant angular velocity $\omega_0$. -/
noncomputable def planarField (lam β ω₀ : ℝ) (z : ℂ) : ℂ :=
  ((β + lam * ‖z‖ ^ 2 - ‖z‖ ^ 4 : ℝ) + ω₀ * Complex.I) * z

/-- The planar trajectory $z(t) = r(t) e^{i(\omega_0 t + \varphi_0)}$ of an amplitude $r$ with a
uniformly rotating phase. -/
noncomputable def polarTrajectory (r : ℝ → ℝ) (ω₀ φ₀ t : ℝ) : ℂ :=
  (r t : ℂ) * Complex.exp (((ω₀ * t + φ₀ : ℝ) : ℂ) * Complex.I)

/-- The cubic radial field $\lambda r^3 + \beta r$: the quintic field without its $-r^5$
term. -/
def cubicField (lam β r : ℝ) : ℝ := lam * r ^ 3 + β * r

/-- **Quintic Hopf normal form and its bistable window.** Let $\omega_0 \ne 0$, and for
parameters $\lambda, \beta$ let $g(r) = -r^5 + \lambda r^3 + \beta r$ be the quintic radial field,
$\dot z = ((\beta + \lambda |z|^2 - |z|^4) + i\omega_0) z$ the planar field, and
$a_\pm = \sqrt{(\lambda \pm \sqrt{\lambda^2 + 4\beta})/2}$ the outer ($+$) and inner ($-$)
candidate amplitudes, the square root of a negative number being taken to be $0$. Stability
refers to forward solutions $r(t) \ge 0$ of $\dot r = g(r)$. Then:

* The origin is an equilibrium of both fields. Every $r_0 \ge 0$ has a unique forward solution
  of $\dot r = g(r)$; it stays nonnegative, stays positive if $r_0 > 0$, and is bounded; and
  $r(t) e^{i(\omega_0 t + \varphi_0)}$ solves the planar system.
* A positive $a$ is an equilibrium of $g$ exactly when $a^4 - \lambda a^2 - \beta = 0$, that is,
  when $\lambda^2 + 4\beta \ge 0$ and $a^2$ is one of the two candidate squared amplitudes; when
  $\lambda^2 + 4\beta \ge 0$, a positive candidate squared amplitude gives a positive equilibrium
  $a_\pm$. The derivative of
  $g$ is $-5r^4 + 3\lambda r^2 + \beta$. Positive equilibria are isolated and give circular
  periodic orbits $a e^{i(\omega_0 t + \varphi_0)}$ of period $2\pi / |\omega_0|$, which are not
  constant.
* Supercritical case. If $\lambda < 0$ and $\beta \le 0$, the origin is globally stable. For
  every $\lambda$ and $\beta > 0$, the only positive equilibrium is $a_+$, with $g'(a_+) < 0$; it
  attracts every positive initial amplitude, and the origin is unstable. For $\lambda < 0$,
  $a_+ \to 0$ and $a_+^2 / (\beta / |\lambda|) \to 1$ as $\beta \to 0^+$.
* Subcritical case, $\lambda > 0$. If $\beta < -\lambda^2/4$, the origin is globally stable and
  there is no positive equilibrium. The system is bistable (asymptotically stable origin and an
  asymptotically stable positive equilibrium) exactly when $\lambda > 0$ and
  $-\lambda^2/4 < \beta < 0$. There $0 < a_- < a_+$ are equilibria with $g'(a_-) > 0$ and
  $g'(a_+) < 0$; the origin and $a_+$ are asymptotically stable and $a_-$ is unstable; a
  solution tends to $0$ exactly when $r_0 < a_-$, tends to $a_+$ exactly when $r_0 > a_-$, and
  stays at $a_-$ when $r_0 = a_-$.
* Fold at $\beta = -\lambda^2/4$, $\lambda > 0$: both candidate amplitudes equal
  $a = \sqrt{\lambda/2} > 0$, the only positive equilibrium, with $g'(a) = 0$, nonzero second
  derivative $-4\lambda a$ and $\partial g / \partial \beta = a$ at $a$; both branches tend to
  $a$ as $\beta$ decreases to the fold; the origin is stable; solutions with $r_0 < a$ tend to
  $0$ and those with $r_0 \ge a$ tend to $a$.
* At $\beta = 0$, $\lambda > 0$: $a_- = 0$ and $a_+ = \sqrt{\lambda}$, the limits of the two
  branches as $\beta \to 0^-$; the origin is unstable and $\sqrt{\lambda}$ attracts every
  positive initial amplitude.
* Example $\lambda = 4$: bistability holds exactly for $-4 < \beta < 0$; at $\beta = -2$,
  $a_- = \sqrt{2 - \sqrt 2} \in (0.765, 0.775)$ and $a_+ = \sqrt{2 + \sqrt 2} \in (1.845, 1.855)$.
* For $\beta > 0$, the outer amplitude is continuous in $\lambda$, with value $\beta^{1/4}$ at
  $\lambda = 0$.
* Cubic comparison, $h(r) = \lambda r^3 + \beta r$: for $\lambda > 0$ every positive equilibrium
  $a$ of $h$ has $h'(a) = 2\lambda a^2 > 0$ and is unstable; for $\lambda < 0 < \beta$ the
  equilibrium $\sqrt{-\beta/\lambda}$ attracts every positive initial amplitude, and it tends to
  $\infty$ as $\lambda \to 0^-$.

Source: F. Freyer, J. A. Roberts, P. Ritter and M. Breakspear, "A canonical model of
multistability and scale-invariance in biological systems", PLoS Computational Biology
8 (2012), Results, "Bifurcations of a normal form model", Eqs. (1)–(2), Figs. 2–3,
https://doi.org/10.1371/journal.pcbi.1002634, for the normal form, its bistable window
$-\lambda^2/4 < \beta < 0$ for $\lambda > 0$, and the comparison with the cubic form. -/
theorem_wanted quintic_hopf_phase_portrait (ω₀ : ℝ) (hω₀ : ω₀ ≠ 0) :
    (∀ lam β : ℝ, radialField lam β 0 = 0 ∧ planarField lam β ω₀ 0 = 0) ∧
    (∀ lam β r₀ : ℝ, 0 ≤ r₀ →
      (∃ r : ℝ → ℝ, IsForwardSolution (radialField lam β) r ∧ r 0 = r₀) ∧
      (∀ r s : ℝ → ℝ, IsForwardSolution (radialField lam β) r →
        IsForwardSolution (radialField lam β) s → r 0 = r₀ → s 0 = r₀ →
          ∀ t : ℝ, 0 ≤ t → r t = s t) ∧
      (∀ r : ℝ → ℝ, IsForwardSolution (radialField lam β) r → r 0 = r₀ →
        (∀ t : ℝ, 0 ≤ t → 0 ≤ r t ∧ (0 < r₀ → 0 < r t)) ∧
        (∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → r t ≤ M) ∧
        ∀ φ₀ t : ℝ, 0 ≤ t → HasDerivWithinAt (polarTrajectory r ω₀ φ₀)
          (planarField lam β ω₀ (polarTrajectory r ω₀ φ₀ t)) (Set.Ici 0) t)) ∧
    (∀ lam β a : ℝ, 0 < a →
      (radialField lam β a = 0 ↔ a ^ 4 - lam * a ^ 2 - β = 0) ∧
      (radialField lam β a = 0 ↔ 0 ≤ lam ^ 2 + 4 * β ∧
        (a ^ 2 = squaredAmplitude lam β true ∨ a ^ 2 = squaredAmplitude lam β false))) ∧
    (∀ lam β : ℝ, ∀ outer : Bool,
      0 ≤ lam ^ 2 + 4 * β → 0 < squaredAmplitude lam β outer →
        0 < amplitude lam β outer ∧
        amplitude lam β outer ^ 2 = squaredAmplitude lam β outer ∧
        radialField lam β (amplitude lam β outer) = 0) ∧
    (∀ lam β a : ℝ, HasDerivAt (radialField lam β) (radialSlope lam β a) a) ∧
    (∀ lam β a : ℝ, 0 < a → radialField lam β a = 0 →
      (∃ δ > 0, ∀ b : ℝ, 0 < b → |b - a| < δ → radialField lam β b = 0 → b = a) ∧
      ∀ φ₀ : ℝ,
        (∀ t : ℝ, HasDerivAt (polarTrajectory (fun _ => a) ω₀ φ₀)
          (planarField lam β ω₀ (polarTrajectory (fun _ => a) ω₀ φ₀ t)) t) ∧
        Function.Periodic (polarTrajectory (fun _ => a) ω₀ φ₀) (2 * Real.pi / |ω₀|) ∧
        (∃ s t : ℝ, polarTrajectory (fun _ => a) ω₀ φ₀ s ≠
          polarTrajectory (fun _ => a) ω₀ φ₀ t)) ∧
    (∀ lam β : ℝ, lam < 0 → β ≤ 0 →
      IsGloballyStable (IsForwardSolution (radialField lam β)) 0 (Set.Ici 0)) ∧
    (∀ lam β : ℝ, 0 < β →
      (∀ a : ℝ, 0 < a → (radialField lam β a = 0 ↔ a = amplitude lam β true)) ∧
      0 < amplitude lam β true ∧
      radialSlope lam β (amplitude lam β true) < 0 ∧
      IsGloballyStable (IsForwardSolution (radialField lam β))
        (amplitude lam β true) (Set.Ioi 0) ∧
      ¬IsLyapunovStable (IsForwardSolution (radialField lam β)) 0 (Set.Ici 0)) ∧
    (∀ lam : ℝ, lam < 0 →
      Tendsto (fun β : ℝ => amplitude lam β true) (𝓝[Set.Ioi 0] 0) (𝓝 0) ∧
      Tendsto (fun β : ℝ => amplitude lam β true ^ 2 / (β / |lam|))
        (𝓝[Set.Ioi 0] 0) (𝓝 1)) ∧
    (∀ lam β : ℝ, 0 < lam → β < -(lam ^ 2) / 4 →
      IsGloballyStable (IsForwardSolution (radialField lam β)) 0 (Set.Ici 0) ∧
      ∀ a : ℝ, 0 < a → radialField lam β a ≠ 0) ∧
    (∀ lam β : ℝ, IsBistable lam β ↔ 0 < lam ∧ -(lam ^ 2) / 4 < β ∧ β < 0) ∧
    (∀ lam β : ℝ, 0 < lam → -(lam ^ 2) / 4 < β → β < 0 →
      0 < amplitude lam β false ∧ amplitude lam β false < amplitude lam β true ∧
      radialField lam β (amplitude lam β false) = 0 ∧
      radialField lam β (amplitude lam β true) = 0 ∧
      radialSlope lam β (amplitude lam β false) > 0 ∧
      radialSlope lam β (amplitude lam β true) < 0 ∧
      IsAsymptoticallyStable (radialField lam β) 0 ∧
      IsAsymptoticallyStable (radialField lam β) (amplitude lam β true) ∧
      ¬IsLyapunovStable (IsForwardSolution (radialField lam β))
        (amplitude lam β false) (Set.Ici 0) ∧
      ∀ r : ℝ → ℝ, IsForwardSolution (radialField lam β) r → 0 ≤ r 0 →
        (Tendsto r atTop (𝓝 0) ↔ r 0 < amplitude lam β false) ∧
        (Tendsto r atTop (𝓝 (amplitude lam β true)) ↔ amplitude lam β false < r 0) ∧
        (r 0 = amplitude lam β false → ∀ t : ℝ, 0 ≤ t → r t = amplitude lam β false)) ∧
    (∀ lam : ℝ, 0 < lam →
      let β := -(lam ^ 2) / 4
      let a := Real.sqrt (lam / 2)
      0 < a ∧ amplitude lam β false = a ∧ amplitude lam β true = a ∧
      (∀ b : ℝ, 0 < b → (radialField lam β b = 0 ↔ b = a)) ∧
      radialSlope lam β a = 0 ∧
      HasDerivAt (radialSlope lam β) (-4 * lam * a) a ∧ -4 * lam * a ≠ 0 ∧
      HasDerivAt (fun b : ℝ => radialField lam b a) a β ∧
      Tendsto (fun b : ℝ => amplitude lam b false) (𝓝[Set.Ioi β] β) (𝓝 a) ∧
      Tendsto (fun b : ℝ => amplitude lam b true) (𝓝[Set.Ioi β] β) (𝓝 a) ∧
      IsLyapunovStable (IsForwardSolution (radialField lam β)) 0 (Set.Ici 0) ∧
      ∀ r : ℝ → ℝ, IsForwardSolution (radialField lam β) r → 0 ≤ r 0 →
        (r 0 < a → Tendsto r atTop (𝓝 0)) ∧
        (a ≤ r 0 → Tendsto r atTop (𝓝 a))) ∧
    (∀ lam : ℝ, 0 < lam →
      amplitude lam 0 false = 0 ∧ amplitude lam 0 true = Real.sqrt lam ∧
      Tendsto (fun β : ℝ => amplitude lam β false) (𝓝[Set.Iio 0] 0) (𝓝 0) ∧
      Tendsto (fun β : ℝ => amplitude lam β true) (𝓝[Set.Iio 0] 0) (𝓝 (Real.sqrt lam)) ∧
      ¬IsLyapunovStable (IsForwardSolution (radialField lam 0)) 0 (Set.Ici 0) ∧
      IsGloballyStable (IsForwardSolution (radialField lam 0))
        (Real.sqrt lam) (Set.Ioi 0)) ∧
    (∀ β : ℝ, IsBistable 4 β ↔ -4 < β ∧ β < 0) ∧
    (amplitude 4 (-2) false = Real.sqrt (2 - Real.sqrt 2) ∧
      amplitude 4 (-2) true = Real.sqrt (2 + Real.sqrt 2) ∧
      (765 : ℝ) / 1000 < amplitude 4 (-2) false ∧
      amplitude 4 (-2) false < (775 : ℝ) / 1000 ∧
      (1845 : ℝ) / 1000 < amplitude 4 (-2) true ∧
      amplitude 4 (-2) true < (1855 : ℝ) / 1000) ∧
    (∀ β : ℝ, 0 < β →
      Continuous (fun lam : ℝ => amplitude lam β true) ∧
      amplitude 0 β true = Real.sqrt (Real.sqrt β)) ∧
    (∀ lam β a : ℝ, 0 < lam → 0 < a → cubicField lam β a = 0 →
      HasDerivAt (cubicField lam β) (2 * lam * a ^ 2) a ∧
      0 < 2 * lam * a ^ 2 ∧
      ¬IsLyapunovStable (IsForwardSolution (cubicField lam β)) a (Set.Ici 0)) ∧
    (∀ lam β : ℝ, lam < 0 → 0 < β →
      IsGloballyStable (IsForwardSolution (cubicField lam β))
        (Real.sqrt (-β / lam)) (Set.Ioi 0)) ∧
    (∀ β : ℝ, 0 < β →
      Tendsto (fun lam : ℝ => Real.sqrt (-β / lam)) (𝓝[Set.Iio 0] 0) atTop)

end WantedExt.Biology.QuinticHopfWanted
