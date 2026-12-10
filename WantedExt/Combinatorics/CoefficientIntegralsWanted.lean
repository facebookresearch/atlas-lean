/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Logic.Function.Iterate
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import MathlibExt.Analysis.Complex.WeierstrassPreparation

/-! # Coefficient integrals on a local algebraic branch -/

@[expose] public noncomputable section

open scoped BigOperators

namespace MathlibExt.Combinatorics.CoefficientIntegralsWanted

def branchHypersurface (d : ℕ) (P : MvPolynomial (Option (Fin d)) ℂ) :
    Set ((Fin d → ℂ) × ℂ) :=
  {p | MvPolynomial.eval (fun i => i.elim p.2 p.1) P = 0}

def branchCoefficient (d : ℕ) (f : (Fin d → ℂ) → ℂ) (n : Fin d → ℕ) : ℂ :=
  ((List.finRange d).foldr (fun j g =>
    Nat.iterate (fun h : (Fin d → ℂ) → ℂ =>
      fun z => fderiv ℂ h z (Pi.single j 1)) (n j) g) f) 0 /
    ∏ j, (Nat.factorial (n j) : ℂ)

/-- **Coefficient integrals on a local algebraic branch.** Let
$P \in \mathbb{C}[z_1,\ldots,z_d,y]$, with $d \ge 1$, and let $c$ be a simple root of
$P(0,y)$. There are open neighbourhoods $V$ of $(0,c)$ and $U$ of $0$ such that projection
from $V \cap \{P=0\}$ onto $U$ is a homeomorphism with analytic inverse
$z \mapsto (z,f(z))$, where $f(0)=c$. Thus the projection is biholomorphic in these graph
coordinates. The variable `none` represents $y$ and `some j` represents $z_j$.

For every positive radius vector $r$ whose closed polydisk is contained in $U$ and every
multi-index $n \in \mathbb{N}^d$, the lifted torus $C$ is parametrized by
$\theta \mapsto (z(\theta),f(z(\theta)))$, where $z_j(\theta)=r_j e^{i\theta_j}$,
$0 \le \theta_j \le 2\pi$, in increasing coordinate order. Its orientation is transported
by projection. The pulled-back integrand is integrable, and
$[z^n]f=(2\pi i)^{-d}\int_C y\prod_j z_j^{-n_j-1}\,dz_1\wedge\cdots\wedge dz_d$.
Here `branchCoefficient` is the mixed complex partial derivative at $0$ divided by
$\prod_j n_j!$, with coordinate $d-1$ differentiated first and coordinate $0$ last;
`torusIntegral` expresses the lifted integral by projection and already includes all
the oriented $dz_j$ factors.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer,
*Analytic Combinatorics in Several Variables*, expanded second edition,
Cambridge University Press, 2024, §13.5, printed p. 448, simple-root projection and
the passage from (13.2) to (13.3).
[Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
The prerequisites are the Weierstrass preparation theorem and the one-variable
Cauchy power-series theorem `DifferentiableOn.hasFPowerSeriesOnBall`. -/
public theorem_wanted coefficient_integrals_on_local_algebraic_branch
    (d : ℕ) (hd : 1 ≤ d) (P : MvPolynomial (Option (Fin d)) ℂ) (c : ℂ)
    (hroot : MvPolynomial.eval (fun i => i.elim c (0 : Fin d → ℂ)) P = 0)
    (hsimple : MvPolynomial.eval (fun i => i.elim c (0 : Fin d → ℂ))
      (MvPolynomial.pderiv none P) ≠ 0) :
    ∃ (U : Set (Fin d → ℂ)) (V : Set ((Fin d → ℂ) × ℂ))
      (f : (Fin d → ℂ) → ℂ),
      IsOpen U ∧ (0 : Fin d → ℂ) ∈ U ∧
      IsOpen V ∧ ((0 : Fin d → ℂ), c) ∈ V ∧
      AnalyticOnNhd ℂ f U ∧ f 0 = c ∧
      ∃ e : ↥(V ∩ branchHypersurface d P) ≃ₜ ↥U,
        (∀ p, (e p : Fin d → ℂ) = (p : (Fin d → ℂ) × ℂ).1) ∧
        (∀ z, (e.symm z : (Fin d → ℂ) × ℂ) = ((z : Fin d → ℂ), f z)) ∧
        ∀ (r : Fin d → ℝ) (hr : ∀ j, 0 < r j)
          (hpolydisk : ∀ z : Fin d → ℂ, (∀ j, ‖z j‖ ≤ r j) → z ∈ U)
          (n : Fin d → ℕ),
          TorusIntegrable (fun z => f z * ∏ j, (z j) ^ (-((n j : ℤ) + 1))) 0 r ∧
          branchCoefficient d f n = ((2 * Real.pi * Complex.I) ^ d)⁻¹ *
            torusIntegral (fun z => f z * ∏ j, (z j) ^ (-((n j : ℤ) + 1))) 0 r

end MathlibExt.Combinatorics.CoefficientIntegralsWanted
