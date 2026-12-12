/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HomeostaticProliferationHIV
public import MathlibExt.Algebra.Polynomial.CubicHopf
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Equilibria, stability and Hopf bifurcation of the HIV model with homeostatic proliferation

For the dimensionless within-host model of Pankavich, Neri and Shutt
(`Domains.Biology.Epidemiology.HomeostaticProliferationHIV`), this module states the three
results of the page: its only equilibria are the infection-free state $E_u = (R_0, 0, 0)$ and
the two infected states $E_i^\pm = (1, \bar V_\pm, \bar V_\pm)$ whose viral load solves
$\beta V^2 + bV + c = 0$; $E_u$ is locally asymptotically stable exactly when $R_0 < 1$,
$E_i^-$ is unstable wherever it is positive, and $E_i^+$ is locally asymptotically stable
exactly when

$$\frac{\alpha_1\alpha_2}{1 + \beta\bar V_+}\bigl[\beta\bar V_+^2 + R_0 - 1\bigr]
< (\alpha_1 + \alpha_2)R_0(\alpha_1 + \alpha_2 + R_0);$$

and, for $R_0 > 1$, a Hopf bifurcation occurs where the second Hurwitz determinant vanishes.

Stability is read through the linearization, as the source reads it: the stability statements
say that the Jacobian is Hurwitz, respectively has an eigenvalue of positive real part, which
is what its Routh–Hurwitz argument establishes, with the Hartman–Grobman theorem supplying the
nonlinear conclusion. The decay and instability of the nonlinear solutions then follow from
`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt` and
`MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt`, and one
statement below records the Hurwitz case in that form.

The Hopf statement gives the eigenvalue conditions of the Hopf bifurcation theorem, which is
what the source proves: at the critical parameter two eigenvalues are purely imaginary and
conjugate, the third is real and negative, and the complex pair crosses the imaginary axis
transversally. That a stable limit cycle branches off, which the source states as the
conclusion of the Hopf theorem, is not stated here: that needs the first Lyapunov coefficient,
which the source does not compute.

## References

* S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a refined
  model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B* 25
  (2020), 2867–2893, <https://doi.org/10.3934/dcdsb.2020044>; read in the preprint
  arXiv:1910.06280 (2019), <https://doi.org/10.48550/arXiv.1910.06280>, whose numbering the
  locators use: Theorem 3.1 (steady states), Theorem 4.1 (local
  stability) with Appendix C, Section 4.1 with Lemmas on $d_0 > 0$, the negative real root and
  the purely imaginary pair, and the Hopf theorem at the end of that section.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HomeostaticProliferationHIVWanted

open Domains.Biology.Epidemiology.HomeostaticProliferationHIV

/-! ### The steady states -/

/-- **The only steady states** (Pankavich, Neri and Shutt, Theorem 3.1). A state with
nonnegative components and a nonnegative viral load is a zero of the vector field exactly when
it is the infection-free state $E_u = (R_0, 0, 0)$, or it is $(1, \bar V, \bar V)$ for a
nonnegative $\bar V$ solving $\beta V^2 + (1 - R_m + \beta(1 - R_0))V + (1 - R_0) = 0$; the
roots of that quadratic are $\bar V_\pm$, which are real exactly when its discriminant is
nonnegative.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1 with the steady-state
system it solves, and the condition (E_real) for the roots to be real. -/
theorem_wanted field_eq_zero_iff (m : Params) (x : Fin 3 → ℝ) (hx : ∀ j, 0 ≤ x j) :
    m.field x = 0 ↔
      x = m.uninfected ∨
        (x 0 = 1 ∧ x 1 = x 2 ∧ m.quadA * x 2 ^ 2 + m.quadB * x 2 + m.quadC = 0)

/-- **The roots of the equilibrium quadratic** (Pankavich, Neri and Shutt, Theorem 3.1). When
the discriminant is nonnegative, $\bar V_\pm$ are exactly the real solutions of
$\beta V^2 + bV + c = 0$, so the infected equilibria are $E_i^\pm$.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1. -/
theorem_wanted quadratic_eq_zero_iff (m : Params) (h : 0 ≤ m.discriminant) (V : ℝ) :
    m.quadA * V ^ 2 + m.quadB * V + m.quadC = 0 ↔ V = m.viralPlus ∨ V = m.viralMinus

/-- **When the infected equilibria are positive** (Pankavich, Neri and Shutt, Theorem 3.1 and
the discussion of its region of existence). If $R_0 > 1$ then $c < 0$, so exactly one root is
positive, namely $\bar V_+$; if $R_0 < 1$ then both roots are positive exactly when the
discriminant is nonnegative and $b < 0$; at a vanishing discriminant the two coincide.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 3.1 and the positivity
conditions following it; that $R_0 > 1$ forces a positive discriminant is derived here from
$c < 0$. -/
theorem_wanted viral_pos_iff (m : Params) :
    (1 < m.R0 → 0 < m.discriminant ∧ 0 < m.viralPlus ∧ m.viralMinus ≤ 0) ∧
      (m.R0 < 1 → 0 ≤ m.discriminant →
        (0 < m.viralMinus ∧ 0 < m.viralPlus ↔ m.quadB < 0))

/-! ### Local stability -/

/-- **Stability of the infection-free state** (Pankavich, Neri and Shutt, Theorem 4.1, first
part). The Jacobian of the field at $E_u = (R_0, 0, 0)$ is Hurwitz when $R_0 < 1$, and has an
eigenvalue of positive real part when $R_0 > 1$: the infection-free state is locally
asymptotically stable below the threshold and unstable above it.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 4.1, first sentence,
with its proof in Appendix C. -/
theorem_wanted isHurwitz_jacobian_uninfected_iff (m : Params)
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : HasFDerivAt m.field (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
      m.uninfected) :
    (m.R0 < 1 → A.IsHurwitz) ∧
      (1 < m.R0 → ∃ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < z.re)

/-- **The decay of solutions near the infection-free state** (Pankavich, Neri and Shutt,
Theorem 4.1, first part, through the Hartman–Grobman theorem). For $R_0 < 1$ there are
$\delta, C, \alpha > 0$ such that every solution of the system on $[0, \infty)$ starting within
$\delta$ of $E_u$ stays within $C e^{-\alpha t}$ times its initial distance. This is
conditional on the solution being defined on all of $[0, \infty)$; it does not assert solution
existence.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 4.1, first sentence,
read through the linearization as its proof does. -/
theorem_wanted exists_decay_near_uninfected (m : Params) (hR0 : m.R0 < 1)
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : HasFDerivAt m.field (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
      m.uninfected) :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ x : ℝ → Fin 3 → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (m.field (x t)) t) → ‖x 0 - m.uninfected‖ < δ →
        ∀ t, 0 ≤ t → ‖x t - m.uninfected‖ ≤ C * Real.exp (-(α * t)) * ‖x 0 - m.uninfected‖

/-- **The Jacobian at an infected equilibrium is the derivative of the field** (Pankavich, Neri
and Shutt, Section 4.1). For a viral load $\bar V \ge 0$ solving the equilibrium quadratic, the
field is differentiable at $(1, \bar V, \bar V)$ with derivative the matrix
`jacobianInfected`, whose first entry uses that relation.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1, the display of
$\nabla f(E_i^+)$, with Appendix C where it is computed. -/
theorem_wanted hasFDerivAt_field_infected (m : Params) (V : ℝ) (hV : 0 ≤ V)
    (hquad : m.quadA * V ^ 2 + m.quadB * V + m.quadC = 0) :
    HasFDerivAt m.field
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (m.jacobianInfected V))) ![1, V, V]

/-- **The characteristic polynomial at an infected equilibrium** (Pankavich, Neri and Shutt,
Section 4.1). For a viral load $\bar V > 0$ solving the equilibrium quadratic, the
characteristic polynomial of the Jacobian at $(1, \bar V, \bar V)$ is
$\eta^3 + d_2\eta^2 + d_1\eta + d_0$, with $d_0$, $d_1$ and $d_2$ as defined in the model.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1, Eq. (charpoly) with
the displayed $d_0$, $d_1$, $d_2$ and the rewriting (d0) that uses the quadratic. -/
theorem_wanted charpoly_jacobianInfected (m : Params) (V : ℝ) (hV : 0 < V)
    (hquad : m.quadA * V ^ 2 + m.quadB * V + m.quadC = 0) (z : ℂ) :
    ((m.jacobianInfected V).map (algebraMap ℝ ℂ)).charpoly.eval z =
      z ^ 3 + (m.charCoeff2 : ℂ) * z ^ 2 + (m.charCoeff1 : ℂ) * z + (m.charCoeff0 V : ℂ)

/-- **The constant coefficient is positive at the larger root** (Pankavich, Neri and Shutt,
Lemma on $d_0$). Wherever $E_i^+$ exists with positive viral load,
$\beta\bar V_+^2 + R_0 - 1 > 0$, hence $d_0 > 0$.

The source's region of existence is $b^2 \ge 4ac$, which includes the saddle-node boundary
$b^2 = 4ac$; there $\bar V_+ = \bar V_-$ and $\beta\bar V_+^2 + R_0 - 1 = 0$, so the lemma
holds with the strict inequality $b^2 > 4ac$ assumed here, as the three statements that use it
also assume.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1, the lemma stating
$\beta\bar V_+^2 + R_0 - 1 > 0$, proved in Appendix B. -/
theorem_wanted charCoeff0_pos (m : Params) (h : 0 < m.discriminant) (hV : 0 < m.viralPlus) :
    0 < m.β * m.viralPlus ^ 2 + m.R0 - 1 ∧ 0 < m.charCoeff0 m.viralPlus

/-- **Instability of the smaller infected equilibrium** (Pankavich, Neri and Shutt,
Theorem 4.1, second part). Wherever $E_i^-$ has positive components, the Jacobian there has an
eigenvalue of positive real part, so that equilibrium is unstable.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 4.1, second sentence,
with its proof in Appendix C ($d_0 < 0$ at the smaller root); the saddle-node boundary
$b^2 = 4ac$, where the two infected states coincide and $d_0 = 0$, is excluded. -/
theorem_wanted exists_re_pos_jacobian_infectedMinus (m : Params) (h : 0 < m.discriminant)
    (hV : 0 < m.viralMinus) :
    ∃ z ∈ spectrum ℂ ((m.jacobianInfected m.viralMinus).map (algebraMap ℝ ℂ)), 0 < z.re

/-- **Stability of the larger infected equilibrium** (Pankavich, Neri and Shutt, Theorem 4.1,
third part). Wherever $E_i^+$ has positive viral load, the Jacobian there is Hurwitz exactly
when

$$\frac{\alpha_1\alpha_2}{1 + \beta\bar V_+}\bigl[\beta\bar V_+^2 + R_0 - 1\bigr]
< (\alpha_1 + \alpha_2)R_0(\alpha_1 + \alpha_2 + R_0),$$

that is, exactly when the second Hurwitz determinant is positive. When that determinant is
strictly negative the Jacobian has an eigenvalue of positive real part, so $E_i^+$ is then
unstable; that is the source's "and otherwise unstable", read with the strict inequality, the
remaining case $D_2 = 0$ being the Hopf boundary where the pair is purely imaginary.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Theorem 4.1, Eq.
(stabilitycondition), with its proof in Appendix C; the saddle-node boundary $b^2 = 4ac$,
where $d_0 = 0$ and the Jacobian has the eigenvalue $0$, is excluded. -/
theorem_wanted isHurwitz_jacobianInfected_plus_iff (m : Params) (h : 0 < m.discriminant)
    (hV : 0 < m.viralPlus) :
    ((m.jacobianInfected m.viralPlus).IsHurwitz ↔
        m.charCoeff0 m.viralPlus < m.charCoeff1 * m.charCoeff2) ∧
      (m.charCoeff1 * m.charCoeff2 < m.charCoeff0 m.viralPlus →
        ∃ z ∈ spectrum ℂ ((m.jacobianInfected m.viralPlus).map (algebraMap ℝ ℂ)), 0 < z.re)

/-! ### The Hopf bifurcation -/

/-- **The eigenvalues at the Hopf boundary** (Pankavich, Neri and Shutt, the lemma preceding
their Hopf theorem). At a parameter where the second Hurwitz determinant vanishes, with $E_i^+$
positive, the Jacobian has the real eigenvalue $-(\alpha_1 + \alpha_2 + R_0)$ and the purely
imaginary conjugate pair $\pm i\sqrt{(\alpha_1 + \alpha_2)R_0}$.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1, the lemma that at
$R_m = R_m^*$ two eigenvalues are purely imaginary and conjugate and the third is real and
negative; the saddle-node boundary $b^2 = 4ac$ is excluded, as in the stability statements. -/
theorem_wanted spectrum_jacobianInfected_at_boundary (m : Params) (h : 0 < m.discriminant)
    (hV : 0 < m.viralPlus) (hD : m.hurwitzDet2 m.viralPlus = 0) :
    spectrum ℂ ((m.jacobianInfected m.viralPlus).map (algebraMap ℝ ℂ)) =
      {((-m.charCoeff2 : ℝ) : ℂ),
       Complex.I * ((Real.sqrt m.charCoeff1 : ℝ) : ℂ),
       -(Complex.I * ((Real.sqrt m.charCoeff1 : ℝ) : ℂ))}

/-- **The Hopf bifurcation in the proliferation reproduction number** (Pankavich, Neri and
Shutt, the Hopf theorem). Fix $\alpha_1$, $\alpha_2$, $\beta$ and $R_0 > 1$, and vary $R_m$. At
a critical value $R_m^*$ where the second Hurwitz determinant vanishes and $E_i^+$ is positive,
one eigenvalue of the Jacobian is the negative real number $-(\alpha_1 + \alpha_2 + R_0)$, two
are the purely imaginary pair $\pm i\omega$ with $\omega = \sqrt{(\alpha_1 + \alpha_2)R_0}$, and
the eigenvalue through $i\omega$ follows a curve, differentiable at $R_m^*$, whose real part has
derivative $d_0'(R_m^*)/(2(d_1 + d_2^2))$ there. The source computes $d_0' > 0$ for $R_0 > 1$,
so that derivative is positive: the complex pair crosses the imaginary axis from left to right,
which is the transversality condition of the Hopf bifurcation theorem and the direction in
which $E_i^+$ loses stability. That a stable limit cycle branches off, which the source states
as the conclusion of that theorem, needs the first Lyapunov coefficient, which the source does
not compute, and is not asserted here; neither is the existence of the branch of periodic
orbits that the Hopf theorem gives from these conditions. The positivity of the discriminant
and of $\bar V_+$ at $R_m^*$ follow from $R_0 > 1$.

Source: S. Pankavich, N. Neri and D. Shutt, "Bistable dynamics and Hopf bifurcation in a
refined model of early stage HIV infection", *Discrete and Continuous Dynamical Systems - B*
25 (2020), 2867–2893, read in the preprint arXiv:1910.06280, whose numbering is used
here, Section 4.1, the Hopf theorem
and the transversality computation in its proof. -/
theorem_wanted exists_hopf_root_curve (α₁ α₂ β R0 : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hβ : 0 < β) (hR0 : 1 < R0) (par : ℝ → Params)
    (hpar : ∀ r, 0 < r → (par r).α₁ = α₁ ∧ (par r).α₂ = α₂ ∧ (par r).β = β ∧
      (par r).R0 = R0 ∧ (par r).Rm = r)
    (Rstar : ℝ) (hRstar : 0 < Rstar)
    (hD : (par Rstar).hurwitzDet2 (par Rstar).viralPlus = 0) :
    0 < deriv (fun r => (par r).charCoeff0 (par r).viralPlus) Rstar ∧
      ∃ η : ℝ → ℂ, η Rstar = Complex.I * ((Real.sqrt ((α₁ + α₂) * R0) : ℝ) : ℂ) ∧
        (∀ r, (η r) ^ 3 + ((par r).charCoeff2 : ℂ) * (η r) ^ 2 +
          ((par r).charCoeff1 : ℂ) * η r + ((par r).charCoeff0 (par r).viralPlus : ℂ) = 0) ∧
        HasDerivAt (fun r => (η r).re)
          (deriv (fun r => (par r).charCoeff0 (par r).viralPlus) Rstar /
            (2 * ((par Rstar).charCoeff1 + (par Rstar).charCoeff2 ^ 2))) Rstar ∧
        0 < deriv (fun r => (η r).re) Rstar

end WantedExt.Biology.Epidemiology.HomeostaticProliferationHIVWanted
